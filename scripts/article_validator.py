#!/usr/bin/env python3
"""Shared strict full-text readability & completeness validator for NEWSFOX.

Validates actual readable DOM body prose (never trusting JSON-LD articleBody
alone) using trafilatura as the primary high-precision HTML extractor with a
cleaned BeautifulSoup DOM <p> fallback. Rejects paywalled, bot-blocked,
login-walled, truncated, stub, media-only, too-short, or transcript-length
pages, and returns structured backfill metadata (word_count, reading_minutes,
og:image/twitter:image, meta description, and clean lead summary).
"""

from __future__ import annotations

import html
import json
import logging
import re
import threading
import time
import warnings
from typing import Any
from urllib.parse import urljoin, urlsplit

import requests
from bs4 import BeautifulSoup, NavigableString

try:
    from urllib3.exceptions import DependencyWarning

    warnings.filterwarnings("ignore", category=DependencyWarning)
except Exception:
    pass

import trafilatura

logger = logging.getLogger("newsfox.article_validator")

# Suppress noisy trafilatura internal logs during batch runs
logging.getLogger("trafilatura").setLevel(logging.ERROR)
logging.getLogger("courlan").setLevel(logging.ERROR)
logging.getLogger("htmldate").setLevel(logging.ERROR)

# ---------------------------------------------------------------------------
# Easy-to-tune strict validation thresholds
# ---------------------------------------------------------------------------
MIN_WORD_COUNT = 220
MAX_WORD_COUNT = 4500
MIN_PARAGRAPHS = 4
MIN_PARAGRAPH_CHARS = 60
MIN_SENTENCES = 8
MAX_SUMMARY_LENGTH = 340
WORDS_PER_MINUTE = 200

# Network / pacing parameters
FETCH_TIMEOUT = 20
FETCH_MAX_RETRIES = 1
FETCH_BACKOFF_BASE = 2.0
DOMAIN_MIN_DELAY = 0.6
DOMAIN_MAX_CONCURRENT = 2
MAX_HTML_BYTES = 2_500_000

try:
    import lxml  # noqa: F401

    BS4_PARSER = "lxml"
except ImportError:
    BS4_PARSER = "html.parser"

REPO_URL = "https://github.com/hoangvu-bit/newsfox-feed"

RSS_USER_AGENT = (
    f"Mozilla/5.0 (compatible; NEWSFOX-FeedBot/1.0; +{REPO_URL})"
)

BROWSER_USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/131.0.0.0 Safari/537.36"
)

BROWSER_HEADERS = {
    "User-Agent": BROWSER_USER_AGENT,
    "Accept": (
        "text/html,application/xhtml+xml,application/xml;q=0.9,"
        "image/avif,image/webp,*/*;q=0.8"
    ),
    "Accept-Language": "en-US,en;q=0.9",
    "Cache-Control": "no-cache",
    "From": REPO_URL,
}

RSS_HEADERS = {
    "User-Agent": RSS_USER_AGENT,
    "Accept": (
        "application/rss+xml, application/atom+xml, "
        "application/xml, text/xml;q=0.9, */*;q=0.8"
    ),
    "Accept-Language": "en-US,en;q=0.9",
}

REJECT_REASON_CATEGORIES = (
    "paywall",
    "too_short",
    "too_long",
    "too_few_paragraphs",
    "truncated",
    "blocked",
    "fetch_error",
)

# ---------------------------------------------------------------------------
# Image & text cleaning rules (shared across fetch_feed & verify_sources)
# ---------------------------------------------------------------------------
JUNK_IMAGE_PATTERNS = (
    ".svg",
    ".ico",
    "logo",
    "avatar",
    "1x1",
    "pixel",
    "spacer",
    "blank.gif",
    "beacon",
    "gravatar",
    "doubleclick",
    "tracking",
    "tracker",
    "adsystem",
    "feedburner",
    "feedsportal",
    "statcounter",
    "scorecardresearch",
    "smilies",
    "emoji",
    "sprite",
    "icon-",
    "/icons/",
    "data:image/",
)

IMAGE_EXT_RE = re.compile(r"\.(jpe?g|png|webp|avif|gif)(\?|$)", re.IGNORECASE)

# ---------------------------------------------------------------------------
# Strict Paywall / Bot-Block / Truncation / Boilerplate rules
# ---------------------------------------------------------------------------
HARD_BOT_WALL_MARKERS = (
    "just a moment...",
    "cf-browser-verification",
    "attention required! | cloudflare",
    "enable javascript and cookies to continue",
    "please verify you are a human",
    "verify you are human",
    "are you a robot",
    "checking your browser before accessing",
    "ddos-guard",
    "pardon our interruption",
)

SOFT_BOT_WALL_MARKERS = (
    "enable javascript",
    "access denied",
    "verify you are human",
)

PAYWALL_PHRASES = (
    "subscribe to continue",
    "subscribe to read",
    "already a subscriber",
    "sign in to read",
    "create a free account",
    "members only",
    "this content is for subscribers",
    "unlock this article",
    "log in to continue reading",
    "register to continue reading",
    "subscriber-only",
    "subscription required to read",
)

TRUNCATED_END_RE = re.compile(
    r"(?:"
    r"\.{3}|…|\[\.{3}\]|\[…\]"
    r"|read more\.{0,3}"
    r"|continue reading\.{0,3}"
    r"|read the full story\.{0,3}"
    r"|read the full article\.{0,3}"
    r"|read full story\.{0,3}"
    r")\s*[\"'”’)\]]*$",
    re.IGNORECASE,
)

MEDIA_STUB_JSONLD_TYPES = {
    "videoobject",
    "audioobject",
    "podcastepisode",
    "imagegallery",
}

BOILERPLATE_LINE_RE = re.compile(
    r"^(?:"
    r"image\s+(?:caption|credit|source)|photo\s*(?:credit|by|:)|"
    r"credit\s*:|caption\s*:|getty\s+images|reuters|associated\s+press|"
    r"afp\s*/|epa\s*/|shutterstock|alamy|"
    r"copyright\s*©|©\s*\d{4}|all\s+rights\s+reserved|"
    r"published\s*:|updated\s*:|last\s+updated|"
    r"share\s+this|follow\s+us|related\s+(?:topics|stories|articles)|"
    r"more\s+on\s+this\s+story|read\s+more\s*:|sign\s+up\s+for|"
    r"subscribe\s+to\s+our|newsletter|advertisement|sponsored\s+content|"
    r"watch\s*:|listen\s*:|audio\s+will\s+be\s+available"
    r")\b",
    re.IGNORECASE,
)

NOISE_CONTAINER_RE = re.compile(
    r"(?:caption|credit|byline|related|promo|newsletter|share|social|"
    r"breadcrumb|cookie|advert|ad-slot|sidebar|comment|author-bio|"
    r"recommended|recirculation|outbrain|taboola|footer|header|nav|"
    r"paywall|subscribe-box|podcast-player|video-player)",
    re.IGNORECASE,
)

PAYWALL_CONTAINER_RE = re.compile(
    r"(?:paywall|regwall|metered|piano-offer|subscribe-wall|subscriber-wall)",
    re.IGNORECASE,
)

WORD_RE = re.compile(r"[A-Za-z0-9]+(?:['’-][A-Za-z0-9]+)*")
SENTENCE_END_RE = re.compile(
    r"(?<!\bMr)(?<!\bMrs)(?<!\bMs)(?<!\bDr)(?<!\bProf)(?<!\bSt)(?<!\bJr)(?<!\bSr)"
    r"(?<!\bU\.S)(?<!\bU\.K)(?<!\bU\.N)(?<!\bE\.U)"
    r"[.!?]+[\"'”’)\]]*(?=\s|$)"
)
TRANSCRIPT_SOUNDBITE_RE = re.compile(r"\(SOUNDBITE OF\b|\(LAUGHTER\)", re.IGNORECASE)
SPEAKER_CUE_RE = re.compile(r"^[A-Z][A-Z\s\.'-]{2,28}:\s+")


def _parse_int(val: Any) -> int:
    try:
        return int(str(val).strip().removesuffix("px"))
    except (ValueError, TypeError):
        return 0


def clean_image_url(url: str, base_url: str = "") -> str:
    cleaned = html.unescape((url or "").strip())
    if not cleaned:
        return ""
    if cleaned.startswith("//"):
        cleaned = f"https:{cleaned}"
    elif base_url and not cleaned.startswith(("http://", "https://", "data:")):
        cleaned = urljoin(base_url, cleaned)
    return cleaned


def is_valid_image_url(url: str, width: Any = None, height: Any = None) -> bool:
    """Validate cover image URL and reject junk/tracker/icon images."""
    if not url:
        return False
    cleaned = html.unescape(url.strip())
    if cleaned.startswith("//"):
        cleaned = f"https:{cleaned}"
    if not cleaned.startswith(("http://", "https://")):
        return False

    lowered = cleaned.lower()
    for pattern in JUNK_IMAGE_PATTERNS:
        if pattern in lowered:
            return False

    w = _parse_int(width)
    h = _parse_int(height)
    if (0 < w <= 32) or (0 < h <= 32):
        return False

    return True


def truncate_summary(text: str, max_len: int = MAX_SUMMARY_LENGTH) -> str:
    cleaned = re.sub(r"\s+", " ", html.unescape(text or "")).strip()
    if not cleaned:
        return ""
    if len(cleaned) <= max_len:
        return cleaned
    cut = cleaned[:max_len].rsplit(" ", 1)[0].rstrip(" ,;:-")
    return f"{cut}..." if cut else f"{cleaned[:max_len].rstrip()}..."


def categorize_reject_reason(reason: str | None) -> str:
    """Map a detailed reject_reason string to one of the 7 diagnostic buckets."""
    if not reason:
        return "fetch_error"
    prefix = reason.split(":", 1)[0].strip().lower()
    if prefix in REJECT_REASON_CATEGORIES:
        return prefix
    lowered = reason.lower()
    if "paywall" in lowered or "subscriber" in lowered or "402" in lowered:
        return "paywall"
    if "block" in lowered or "403" in lowered or "401" in lowered or "429" in lowered or "cloudflare" in lowered:
        return "blocked"
    if "long" in lowered:
        return "too_long"
    if "paragraph" in lowered:
        return "too_few_paragraphs"
    if "truncat" in lowered or "stub" in lowered or "transcript" in lowered:
        return "truncated"
    if "short" in lowered or "sentence" in lowered or "word" in lowered:
        return "too_short"
    return "fetch_error"


class DomainPacer:
    """Thread-safe polite per-domain rate limiter & concurrency cap for HTML fetching."""

    def __init__(
        self,
        min_delay: float = DOMAIN_MIN_DELAY,
        max_concurrent: int = DOMAIN_MAX_CONCURRENT,
    ) -> None:
        self._min_delay = max(0.0, min_delay)
        self._max_concurrent = max(1, max_concurrent)
        self._lock = threading.Lock()
        self._domain_locks: dict[str, threading.Lock] = {}
        self._domain_sems: dict[str, threading.Semaphore] = {}
        self._last_request: dict[str, float] = {}

    def _host(self, url: str) -> str:
        host = urlsplit(url).netloc.lower().split(":", 1)[0]
        if host.startswith("www."):
            host = host[4:]
        return host

    def acquire(self, url: str) -> str:
        host = self._host(url)
        with self._lock:
            sem = self._domain_sems.setdefault(host, threading.Semaphore(self._max_concurrent))
            dom_lock = self._domain_locks.setdefault(host, threading.Lock())
        sem.acquire()
        if self._min_delay > 0:
            with dom_lock:
                now = time.monotonic()
                prev = self._last_request.get(host, 0.0)
                elapsed = now - prev
                if elapsed < self._min_delay:
                    time.sleep(self._min_delay - elapsed)
                self._last_request[host] = time.monotonic()
        return host

    def release(self, host: str) -> None:
        with self._lock:
            sem = self._domain_sems.get(host)
        if sem is not None:
            sem.release()

    def wait(self, url: str) -> None:
        host = self.acquire(url)
        self.release(host)


def _extract_jsonld_signals(soup: BeautifulSoup) -> tuple[bool, bool]:
    """Inspect JSON-LD blocks for:
      - is_paywalled: isAccessibleForFree == false on an article/page node
      - is_media_only: primary @type is VideoObject/AudioObject/PodcastEpisode/ImageGallery
    Does NOT use JSON-LD articleBody as readable text.
    """
    is_paywalled = False
    has_article_type = False
    has_media_type = False

    def _norm_types(raw_type: Any) -> set[str]:
        if isinstance(raw_type, str):
            return {raw_type.lower()}
        if isinstance(raw_type, list):
            return {str(t).lower() for t in raw_type if isinstance(t, str)}
        return set()

    def walk(node: Any) -> None:
        nonlocal is_paywalled, has_article_type, has_media_type
        if isinstance(node, list):
            for item in node:
                walk(item)
            return
        if not isinstance(node, dict):
            return

        types = _norm_types(node.get("@type"))
        is_article_node = any(
            t in types
            for t in (
                "article",
                "newsarticle",
                "reportagenewsarticle",
                "analysisnewsarticle",
                "opinionnewsarticle",
                "blogposting",
                "webpage",
            )
        )
        if is_article_node:
            has_article_type = True
        if types & MEDIA_STUB_JSONLD_TYPES:
            has_media_type = True

        iaf = node.get("isAccessibleForFree")
        if iaf is False or (isinstance(iaf, str) and iaf.strip().lower() == "false"):
            if is_article_node or not types or "webpageelement" in types:
                is_paywalled = True

        for key in ("@graph", "mainEntity", "mainEntityOfPage", "hasPart"):
            if key in node:
                walk(node[key])

    for script in soup.find_all("script", attrs={"type": re.compile(r"ld\+json", re.I)}):
        raw = script.string or script.get_text()
        if not raw or not raw.strip():
            continue
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            continue
        walk(data)

    return is_paywalled, (has_media_type and not has_article_type)


def _extract_html_metadata(soup: BeautifulSoup, page_url: str) -> tuple[str, str, str]:
    """Extract (og_image, meta_description, og_type) from HTML <meta> tags."""
    og_image = ""
    image_selectors = (
        ("property", "og:image"),
        ("property", "og:image:secure_url"),
        ("name", "twitter:image"),
        ("name", "twitter:image:src"),
        ("property", "twitter:image"),
    )
    for attr, key in image_selectors:
        tag = soup.find("meta", attrs={attr: re.compile(rf"^{re.escape(key)}$", re.I)})
        if tag and tag.get("content"):
            candidate = clean_image_url(str(tag["content"]), page_url)
            if is_valid_image_url(candidate):
                og_image = candidate
                break

    meta_desc = ""
    desc_selectors = (
        ("name", "description"),
        ("property", "og:description"),
        ("name", "twitter:description"),
    )
    for attr, key in desc_selectors:
        tag = soup.find("meta", attrs={attr: re.compile(rf"^{re.escape(key)}$", re.I)})
        if tag and tag.get("content"):
            candidate = truncate_summary(str(tag["content"]), MAX_SUMMARY_LENGTH)
            if len(candidate) >= 25:
                meta_desc = candidate
                break

    og_type = ""
    og_type_tag = soup.find("meta", attrs={"property": re.compile(r"^og:type$", re.I)})
    if og_type_tag and og_type_tag.get("content"):
        og_type = str(og_type_tag["content"]).strip().lower()

    return og_image, meta_desc, og_type


def _is_noisy_element(tag: Any) -> bool:
    if not getattr(tag, "attrs", None):
        return False
    classes = tag.get("class") or []
    class_str = " ".join(classes) if isinstance(classes, list) else str(classes)
    el_id = str(tag.get("id") or "")
    combined = f"{class_str} {el_id}".strip()
    if not combined:
        return False
    return bool(NOISE_CONTAINER_RE.search(combined))


EXCLUDED_DOM_TAGS = {
    "script",
    "style",
    "noscript",
    "nav",
    "header",
    "footer",
    "aside",
    "form",
    "figcaption",
    "figure",
    "button",
    "iframe",
    "svg",
    "template",
}


def _has_noisy_ancestor_inside(tag: Any, container: Any, check_excluded_tags: bool = True) -> bool:
    cur = tag.parent
    while cur is not None and cur is not container:
        if check_excluded_tags and getattr(cur, "name", None) in EXCLUDED_DOM_TAGS:
            return True
        if _is_noisy_element(cur):
            return True
        cur = cur.parent
    return False


def _extract_dom_paragraphs_bs4(soup: BeautifulSoup) -> list[str]:
    """Fallback DOM extractor: gather clean body <p> paragraphs from
    <article>, <main>, [role=main], or <body>, skipping boilerplate containers
    without re-parsing the entire HTML document.
    """
    containers = (
        soup.find_all("article")
        or soup.find_all("main")
        or soup.find_all(attrs={"role": "main"})
        or [soup.body]
    )

    best_paras: list[str] = []
    best_words = 0
    for container in containers:
        if container is None:
            continue
        paras: list[str] = []
        seen: set[str] = set()
        for p in container.find_all("p"):
            if _is_noisy_element(p) or _has_noisy_ancestor_inside(p, container, check_excluded_tags=True):
                continue
            txt = re.sub(r"\s+", " ", html.unescape(p.get_text(" ", strip=True))).strip()
            if not txt or txt in seen:
                continue
            seen.add(txt)
            paras.append(txt)
        words = sum(len(WORD_RE.findall(x)) for x in paras)
        if words > best_words:
            best_words = words
            best_paras = paras

    return best_paras


def _extract_trafilatura_paragraphs(html_text: str, url: str) -> list[str]:
    """Primary high-precision DOM prose extraction using trafilatura."""
    try:
        extracted = trafilatura.extract(
            html_text,
            url=url,
            include_comments=False,
            include_tables=False,
            include_images=False,
            include_links=False,
            favor_precision=True,
            deduplicate=True,
            output_format="txt",
        )
    except Exception as exc:
        logger.debug("trafilatura error on %s: %s", url, exc)
        return []

    if not extracted:
        return []

    paras: list[str] = []
    for raw_line in extracted.splitlines():
        line = re.sub(r"\s+", " ", html.unescape(raw_line)).strip()
        if line:
            paras.append(line)
    return paras


def _filter_genuine_paragraphs(raw_paragraphs: list[str], title: str = "") -> list[str]:
    """Filter out headlines, photo captions, credits, and boilerplate lines,
    returning genuine body paragraphs (>= MIN_PARAGRAPH_CHARS and >= 8 words).
    """
    norm_title = re.sub(r"[^a-z0-9]+", " ", (title or "").lower()).strip()
    genuine: list[str] = []
    seen: set[str] = set()

    for para in raw_paragraphs:
        text = re.sub(r"\s+", " ", para).strip()
        if not text:
            continue
        if BOILERPLATE_LINE_RE.match(text):
            continue
        # Skip duplicate headline echoes
        if norm_title:
            norm_p = re.sub(r"[^a-z0-9]+", " ", text.lower()).strip()
            if norm_p == norm_title:
                continue
        # Skip short ALL-CAPS section headers or bylines
        if text.isupper() and len(text) < 100:
            continue
        words = WORD_RE.findall(text)
        if len(text) < MIN_PARAGRAPH_CHARS or len(words) < 8:
            continue
        # Skip URL-heavy or non-prose lines
        alpha_chars = sum(1 for c in text if c.isalpha())
        if alpha_chars / max(len(text), 1) < 0.55:
            continue
        key = text.lower()
        if key in seen:
            continue
        seen.add(key)
        genuine.append(text)

    return genuine


def _count_sentences(paragraphs: list[str]) -> int:
    count = 0
    for para in paragraphs:
        matches = list(SENTENCE_END_RE.finditer(para))
        if not matches:
            continue
        start = 0
        for m in matches:
            segment = para[start : m.end()].strip()
            start = m.end()
            if len(WORD_RE.findall(segment)) >= 3:
                count += 1
    return count


def _build_lead_summary(paragraphs: list[str]) -> str:
    """Build clean 1-2 sentence lead summary from extracted body prose."""
    if not paragraphs:
        return ""
    combined = " ".join(paragraphs[:2])
    sentences: list[str] = []
    start = 0
    for m in SENTENCE_END_RE.finditer(combined):
        seg = combined[start : m.end()].strip()
        start = m.end()
        if len(WORD_RE.findall(seg)) >= 4:
            sentences.append(seg)
        if len(sentences) >= 2:
            break
    lead = " ".join(sentences) if sentences else paragraphs[0]
    return truncate_summary(lead, MAX_SUMMARY_LENGTH)


def _find_paywall_phrase(text_lower: str) -> str | None:
    for phrase in PAYWALL_PHRASES:
        if phrase in text_lower:
            return phrase
    return None


_INVISIBLE_TAGS = {"script", "style", "noscript", "template", "svg"}


def _visible_text(node: Any, extra_skip_tags: set[str] | None = None) -> str:
    """Extract only visible text under node, skipping <script>/<style>/<noscript>
    so inline JS UI strings never trigger false-positive paywall matches.
    """
    skip = _INVISIBLE_TAGS | (extra_skip_tags or set())
    parts: list[str] = []
    for desc in node.descendants:
        if not isinstance(desc, NavigableString):
            continue
        parent = desc.parent
        skipped = False
        while parent is not None and parent is not node:
            if getattr(parent, "name", None) in skip:
                skipped = True
                break
            parent = parent.parent
        if not skipped:
            s = str(desc).strip()
            if s:
                parts.append(s)
    return re.sub(r"\s+", " ", " ".join(parts)).lower()


def _scan_main_area_paywall(soup: BeautifulSoup) -> str | None:
    """Check cleaned visible text in <article>/<main> and explicit paywall containers
    for paywall/login wall phrases without matching inline JS bundles or site chrome.
    """
    # Explicit paywall DOM containers (visible text only, no <script> text)
    for el in soup.find_all(attrs={"class": PAYWALL_CONTAINER_RE}):
        if getattr(el, "name", None) in _INVISIBLE_TAGS:
            continue
        txt = _visible_text(el)
        hit = _find_paywall_phrase(txt)
        if hit:
            return hit
    for el in soup.find_all(attrs={"id": PAYWALL_CONTAINER_RE}):
        if getattr(el, "name", None) in _INVISIBLE_TAGS:
            continue
        txt = _visible_text(el)
        hit = _find_paywall_phrase(txt)
        if hit:
            return hit

    # Visible text inside <article>/<main>, skipping nav/header/footer/aside/form/script
    chrome_skip = {"nav", "header", "footer", "aside", "form"}
    main_nodes = soup.find_all("article") or soup.find_all("main")
    for node in main_nodes:
        txt = _visible_text(node, extra_skip_tags=chrome_skip)
        hit = _find_paywall_phrase(txt)
        if hit:
            return hit
    return None


def validate_article_html(
    html_text: str,
    url: str,
    title: str = "",
) -> tuple[bool, str | None, dict[str, Any]]:
    """Validate fetched HTML for readable DOM body completeness.

    Returns (accepted, reject_reason, metadata) where metadata contains:
      - word_count (int)
      - reading_minutes (int)
      - paragraph_count (int)
      - sentence_count (int)
      - og_image (str)
      - meta_description (str)
      - lead_summary (str)
      - extractor (str)
    """
    empty_meta: dict[str, Any] = {
        "word_count": 0,
        "reading_minutes": 0,
        "paragraph_count": 0,
        "sentence_count": 0,
        "og_image": "",
        "meta_description": "",
        "lead_summary": "",
        "extractor": "",
    }

    if not html_text or len(html_text.strip()) < 200:
        return False, "fetch_error: empty HTML response", empty_meta

    head_lower = html_text[:8000].lower()
    for marker in HARD_BOT_WALL_MARKERS:
        if marker in head_lower:
            return False, f"blocked: bot-wall ({marker})", empty_meta

    soup = BeautifulSoup(html_text, BS4_PARSER)

    page_title_lower = (soup.title.get_text(" ", strip=True) if soup.title else "").lower()
    for marker in HARD_BOT_WALL_MARKERS + SOFT_BOT_WALL_MARKERS:
        if marker in page_title_lower:
            return False, f"blocked: title ({marker})", empty_meta

    og_image, meta_description, og_type = _extract_html_metadata(soup, url)
    empty_meta["og_image"] = og_image
    empty_meta["meta_description"] = meta_description

    # JSON-LD paywall & media-only checks (never using articleBody for text)
    jsonld_paywalled, jsonld_media_only = _extract_jsonld_signals(soup)
    if jsonld_paywalled:
        return False, "paywall: jsonld isAccessibleForFree=false", empty_meta

    # Scan main article area / paywall overlays before trusting body
    dom_paywall_hit = _scan_main_area_paywall(soup)
    if dom_paywall_hit:
        return False, f"paywall: {dom_paywall_hit}", empty_meta

    # Primary extraction: trafilatura (DOM-based)
    traf_raw = _extract_trafilatura_paragraphs(html_text, url)
    traf_genuine = _filter_genuine_paragraphs(traf_raw, title)
    traf_words = sum(len(WORD_RE.findall(p)) for p in traf_genuine)

    # Reject immediately if trafilatura itself already reveals a massive transcript/liveblog
    if traf_words > MAX_WORD_COUNT:
        meta = dict(empty_meta)
        meta["word_count"] = traf_words
        meta["paragraph_count"] = len(traf_genuine)
        meta["extractor"] = "trafilatura"
        return False, f"too_long: {traf_words} words > {MAX_WORD_COUNT}", meta

    raw_paras = traf_raw
    genuine_paras = traf_genuine
    word_count = traf_words
    extractor_used = "trafilatura"

    # Fallback to cleaned BeautifulSoup DOM <p> if trafilatura under-extracted
    if word_count < MIN_WORD_COUNT or len(genuine_paras) < MIN_PARAGRAPHS:
        bs4_raw = _extract_dom_paragraphs_bs4(soup)
        bs4_genuine = _filter_genuine_paragraphs(bs4_raw, title)
        bs4_words = sum(len(WORD_RE.findall(p)) for p in bs4_genuine)
        if (
            len(bs4_genuine) > len(genuine_paras)
            or (len(bs4_genuine) == len(genuine_paras) and bs4_words > word_count)
        ):
            raw_paras = bs4_raw
            genuine_paras = bs4_genuine
            word_count = bs4_words
            extractor_used = "bs4"

    full_raw_text = "\n".join(raw_paras)
    full_body_text = "\n".join(genuine_paras)
    full_body_lower = full_body_text.lower()
    raw_lower = full_raw_text.lower()

    sentence_count = _count_sentences(genuine_paras)
    reading_minutes = max(1, round(word_count / WORDS_PER_MINUTE)) if word_count > 0 else 0
    lead_summary = _build_lead_summary(genuine_paras)

    metadata: dict[str, Any] = {
        "word_count": word_count,
        "reading_minutes": reading_minutes,
        "paragraph_count": len(genuine_paras),
        "sentence_count": sentence_count,
        "og_image": og_image,
        "meta_description": meta_description,
        "lead_summary": lead_summary,
        "extractor": extractor_used,
    }

    # Check paywall / bot markers inside extracted prose
    body_paywall_hit = _find_paywall_phrase(raw_lower)
    if body_paywall_hit:
        return False, f"paywall: {body_paywall_hit}", metadata

    for marker in SOFT_BOT_WALL_MARKERS:
        if marker in raw_lower and word_count < MIN_WORD_COUNT:
            return False, f"blocked: {marker}", metadata

    # Reject giant transcripts / liveblogs
    if word_count > MAX_WORD_COUNT:
        return False, f"too_long: {word_count} words > {MAX_WORD_COUNT}", metadata

    # Reject NPR/radio audio transcripts even if below MAX_WORD_COUNT
    if TRANSCRIPT_SOUNDBITE_RE.search(full_raw_text):
        return False, "truncated: audio/radio transcript", metadata
    speaker_cues = sum(1 for line in raw_paras if SPEAKER_CUE_RE.match(line))
    if speaker_cues >= 8:
        return False, f"truncated: transcript ({speaker_cues} speaker cues)", metadata

    # Reject media-only / video / podcast / photo-gallery stubs with minimal prose
    is_media_og = og_type.startswith(("video", "music", "audio"))
    if (jsonld_media_only or is_media_og) and word_count < 300:
        return False, f"truncated: media-only stub ({word_count} words)", metadata

    # Reject truncated endings on the last paragraph / trailing extracted line
    tail_candidates = []
    if genuine_paras:
        tail_candidates.append(genuine_paras[-1])
    if raw_paras and (not genuine_paras or raw_paras[-1] != genuine_paras[-1]):
        tail_candidates.append(raw_paras[-1])
    for tail in tail_candidates:
        if TRUNCATED_END_RE.search(tail):
            snippet = tail[-40:].strip()
            return False, f"truncated: abrupt ending ({snippet!r})", metadata

    # Minimum prose thresholds
    if word_count < MIN_WORD_COUNT:
        return False, f"too_short: {word_count} words < {MIN_WORD_COUNT}", metadata

    if len(genuine_paras) < MIN_PARAGRAPHS:
        return (
            False,
            f"too_few_paragraphs: {len(genuine_paras)} paragraphs < {MIN_PARAGRAPHS}",
            metadata,
        )

    if sentence_count < MIN_SENTENCES:
        return (
            False,
            f"too_short: {sentence_count} sentences < {MIN_SENTENCES}",
            metadata,
        )

    return True, None, metadata


def fetch_and_validate_article(
    url: str,
    title: str = "",
    session: requests.Session | None = None,
    domain_pacer: DomainPacer | None = None,
    timeout: int = FETCH_TIMEOUT,
    max_retries: int = FETCH_MAX_RETRIES,
) -> tuple[bool, str | None, dict[str, Any]]:
    """Fetch article HTML with polite browser headers, retry/backoff on transient
    timeout or 5xx, and run strict readability/completeness validation.
    """
    empty_meta: dict[str, Any] = {
        "word_count": 0,
        "reading_minutes": 0,
        "paragraph_count": 0,
        "sentence_count": 0,
        "og_image": "",
        "meta_description": "",
        "lead_summary": "",
        "extractor": "",
    }

    own_session = session is None
    sess = session or requests.Session()
    try:
        html_text: str | None = None
        final_url = url
        last_error = ""

        for attempt in range(max_retries + 1):
            paced_host: str | None = None
            resp: requests.Response | None = None
            try:
                if domain_pacer is not None:
                    paced_host = domain_pacer.acquire(url)
                resp = sess.get(
                    url,
                    headers=BROWSER_HEADERS,
                    timeout=(min(10, timeout), timeout),
                    allow_redirects=True,
                    stream=True,
                )
                if resp.status_code == 402:
                    return False, "paywall: HTTP 402", empty_meta
                if resp.status_code in (401, 403, 429):
                    return False, f"blocked: HTTP {resp.status_code}", empty_meta
                if 400 <= resp.status_code < 500:
                    return False, f"fetch_error: HTTP {resp.status_code}", empty_meta
                if resp.status_code >= 500:
                    last_error = f"HTTP {resp.status_code}"
                else:
                    content_type = (resp.headers.get("Content-Type") or "").lower()
                    if content_type and not any(
                        ct in content_type for ct in ("text/html", "application/xhtml", "text/plain")
                    ):
                        return False, f"blocked: non-html ({content_type.split(';', 1)[0]})", empty_meta

                    chunks: list[bytes] = []
                    total_bytes = 0
                    deadline = time.monotonic() + timeout + 5
                    for chunk in resp.iter_content(chunk_size=65536):
                        if chunk:
                            chunks.append(chunk)
                            total_bytes += len(chunk)
                            if total_bytes >= MAX_HTML_BYTES:
                                break
                        if time.monotonic() > deadline:
                            raise requests.Timeout("total read deadline exceeded")

                    raw_bytes = b"".join(chunks)
                    enc = resp.encoding
                    if not enc or enc.lower() == "iso-8859-1":
                        enc = "utf-8"
                    html_text = raw_bytes.decode(enc, errors="replace")
                    final_url = resp.url or url
                    break
            except requests.Timeout:
                last_error = "timeout"
            except requests.RequestException as exc:
                last_error = type(exc).__name__
            finally:
                if resp is not None:
                    resp.close()
                if domain_pacer is not None and paced_host is not None:
                    domain_pacer.release(paced_host)

            if attempt < max_retries:
                time.sleep(FETCH_BACKOFF_BASE * (2**attempt))

        if html_text is None:
            return False, f"fetch_error: {last_error or 'request failed'}", empty_meta

        return validate_article_html(html_text, final_url, title=title)
    finally:
        if own_session:
            sess.close()
