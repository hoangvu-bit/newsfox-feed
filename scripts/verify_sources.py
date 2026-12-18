#!/usr/bin/env python3
"""Automated official RSS source verifier for NEWSFOX.

Evaluates ~35 official English news RSS/Atom candidates across 5 categories
(Technology, Science, World, Business, Lifestyle) and CEFR levels (A2-C1)
against 4 live criteria:
  1. RSS returns HTTP 200 and >= 5 valid articles with parseable timestamps.
  2. Downloads HTML of the 2 newest articles (10s timeout, browser User-Agent)
     and extracts full text (preferring JSON-LD articleBody, fallback <article>/<main> <p>).
  3. Full-text quality: at least 1/2 sample articles yields >= 900 chars of real
     article text (not blocked by 403/Cloudflare or truncated by a paywall).
  4. Healthy clean cover image ratio (no logos/svg/ico/1x1/tracking pixels).

Outputs passing sources to scripts/approved_sources.json and prints a detailed
PASS/REJECT report.
"""

from __future__ import annotations

import calendar
import concurrent.futures
import email.utils
import html
import json
import logging
import re
import sys
from collections import Counter
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any
from urllib.parse import urljoin, urlsplit

import feedparser
import requests
from bs4 import BeautifulSoup

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%H:%M:%S",
)
logger = logging.getLogger("newsfox.verify_sources")

ROOT_DIR = Path(__file__).resolve().parent.parent
APPROVED_SOURCES_PATH = ROOT_DIR / "scripts" / "approved_sources.json"

REQUEST_TIMEOUT = 10
MIN_VALID_RSS_ITEMS = 5
SAMPLE_ARTICLE_COUNT = 2
MIN_FULLTEXT_CHARS = 900
MIN_IMAGE_RATIO = 0.50
MAX_STALE_DAYS = 14

CATEGORIES = [
    "Technology",
    "Science",
    "World",
    "Business",
    "Lifestyle",
]

BROWSER_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": (
        "text/html,application/xhtml+xml,application/xml;q=0.9,"
        "image/avif,image/webp,*/*;q=0.8"
    ),
    "Accept-Language": "en-US,en;q=0.9",
    "Cache-Control": "no-cache",
}

RSS_HEADERS = {
    "User-Agent": "Mozilla/5.0 (compatible; NEWSFOX-FeedBot/1.0; +https://github.com/newsfox-feed)",
    "Accept": (
        "application/rss+xml, application/atom+xml, "
        "application/xml, text/xml;q=0.9, */*;q=0.8"
    ),
    "Accept-Language": "en-US,en;q=0.9",
}


@dataclass(frozen=True)
class CandidateFeed:
    source: str
    url: str
    category: str
    cefr: str


CANDIDATE_FEEDS: list[CandidateFeed] = [
    # --- Technology (10) ---
    CandidateFeed("NPR Technology", "https://feeds.npr.org/1019/rss.xml", "Technology", "B1"),
    CandidateFeed("Global News Tech", "https://globalnews.ca/tech/feed/", "Technology", "B1"),
    CandidateFeed("BBC Technology", "https://feeds.bbci.co.uk/news/technology/rss.xml", "Technology", "B2"),
    CandidateFeed("CBC Technology", "https://www.cbc.ca/webfeed/rss/rss-technology", "Technology", "B2"),
    CandidateFeed("ZDNet", "https://www.zdnet.com/news/rss.xml", "Technology", "B2"),
    CandidateFeed("TechRadar", "https://www.techradar.com/rss", "Technology", "B2"),
    CandidateFeed("The Guardian Tech", "https://www.theguardian.com/uk/technology/rss", "Technology", "B2"),
    CandidateFeed("TechCrunch", "https://techcrunch.com/feed/", "Technology", "B2"),
    CandidateFeed("Ars Technica", "https://feeds.arstechnica.com/arstechnica/technology-lab", "Technology", "C1"),
    CandidateFeed("MIT News AI & Tech", "https://news.mit.edu/topic/mitartificial-intelligence2-rss.xml", "Technology", "C1"),
    CandidateFeed("IEEE Spectrum", "https://spectrum.ieee.org/feeds/feed.rss", "Technology", "C1"),
    # --- Science (9) ---
    CandidateFeed("NPR Science", "https://feeds.npr.org/1007/rss.xml", "Science", "B1"),
    CandidateFeed("BBC Science", "https://feeds.bbci.co.uk/news/science_and_environment/rss.xml", "Science", "B2"),
    CandidateFeed("Space.com", "https://www.space.com/feeds/all", "Science", "B2"),
    CandidateFeed("Live Science", "https://www.livescience.com/feeds/all", "Science", "B2"),
    CandidateFeed("The Guardian Science", "https://www.theguardian.com/science/rss", "Science", "B2"),
    CandidateFeed("The Conversation", "https://theconversation.com/global/articles.atom", "Science", "C1"),
    CandidateFeed("NASA News", "https://www.nasa.gov/news-release/feed/", "Science", "C1"),
    CandidateFeed("ScienceDaily", "https://www.sciencedaily.com/rss/top/science.xml", "Science", "C1"),
    CandidateFeed("Phys.org", "https://phys.org/rss-feed/", "Science", "C1"),
    # --- World (13) ---
    CandidateFeed("VOA Learning English", "https://learningenglish.voanews.com/api/zkm-ql-vomx-tpej-rqi", "World", "A2"),
    CandidateFeed("VnExpress International", "https://e.vnexpress.net/rss/news.rss", "World", "B1"),
    CandidateFeed("CNA World", "https://www.channelnewsasia.com/api/v1/rss-outbound-feed?_format=xml&category=6311", "World", "B1"),
    CandidateFeed("NHK World-Japan", "https://www3.nhk.or.jp/nhkworld/en/news/rss/", "World", "B1"),
    CandidateFeed("NPR World", "https://feeds.npr.org/1004/rss.xml", "World", "B1"),
    CandidateFeed("BBC World", "https://feeds.bbci.co.uk/news/world/rss.xml", "World", "B2"),
    CandidateFeed("ABC News Australia", "https://www.abc.net.au/news/feed/2942460/rss.xml", "World", "B2"),
    CandidateFeed("CBC World", "https://www.cbc.ca/webfeed/rss/rss-world", "World", "B2"),
    CandidateFeed("The Guardian World", "https://www.theguardian.com/world/rss", "World", "B2"),
    CandidateFeed("DW (Deutsche Welle)", "https://rss.dw.com/xml/rss-en-world", "World", "B2"),
    CandidateFeed("France 24", "https://www.france24.com/en/rss", "World", "B2"),
    CandidateFeed("Al Jazeera English", "https://www.aljazeera.com/xml/rss/all.xml", "World", "B2"),
    CandidateFeed("PBS NewsHour World", "https://www.pbs.org/newshour/feeds/rss/world", "World", "B2"),
    # --- Business (8) ---
    CandidateFeed("VnExpress Business", "https://e.vnexpress.net/rss/business.rss", "Business", "B1"),
    CandidateFeed("CNA Business", "https://www.channelnewsasia.com/api/v1/rss-outbound-feed?_format=xml&category=6936", "Business", "B1"),
    CandidateFeed("NPR Business", "https://feeds.npr.org/1006/rss.xml", "Business", "B1"),
    CandidateFeed("BBC Business", "https://feeds.bbci.co.uk/news/business/rss.xml", "Business", "B2"),
    CandidateFeed("ABC News Australia Business", "https://www.abc.net.au/news/feed/51892/rss.xml", "Business", "B2"),
    CandidateFeed("CBC Business", "https://www.cbc.ca/webfeed/rss/rss-business", "Business", "B2"),
    CandidateFeed("The Guardian Business", "https://www.theguardian.com/uk/business/rss", "Business", "B2"),
    CandidateFeed("PBS NewsHour Economy", "https://www.pbs.org/newshour/feeds/rss/economy", "Business", "B2"),
    # --- Lifestyle (8) ---
    CandidateFeed("VnExpress Life", "https://e.vnexpress.net/rss/life.rss", "Lifestyle", "A2"),
    CandidateFeed("VnExpress Travel", "https://e.vnexpress.net/rss/travel.rss", "Lifestyle", "A2"),
    CandidateFeed("Global News Lifestyle", "https://globalnews.ca/lifestyle/feed/", "Lifestyle", "A2"),
    CandidateFeed("NPR Health & Life", "https://feeds.npr.org/1128/rss.xml", "Lifestyle", "B1"),
    CandidateFeed("Global News Health", "https://globalnews.ca/health/feed/", "Lifestyle", "B1"),
    CandidateFeed("CBC Health", "https://www.cbc.ca/webfeed/rss/rss-health", "Lifestyle", "B2"),
    CandidateFeed("BBC Health", "https://feeds.bbci.co.uk/news/health/rss.xml", "Lifestyle", "B2"),
    CandidateFeed("The Guardian Life & Style", "https://www.theguardian.com/lifeandstyle/rss", "Lifestyle", "B2"),
]

BLOCKED_HOSTS = {
    "youtube.com",
    "youtu.be",
    "vimeo.com",
    "dailymotion.com",
    "tiktok.com",
    "podcasts.apple.com",
    "open.spotify.com",
    "soundcloud.com",
}

BLOCKED_PATH_RE = re.compile(
    r"/(video|videos|av|podcast|podcasts|audio|live|liveblog|sounds|iplayer|watch|watch_[^/]*|player|tv|radio)(/|$)"
    r"|\.(mp3|mp4|m3u8|wav|mov|webm)(\?|$)",
    re.IGNORECASE,
)

BLOCKED_TITLE_PREFIX_RE = re.compile(
    r"^(watch|listen|video|podcast|live|audio)(\s*[:|\-–—]|\s+newsround\b)",
    re.IGNORECASE,
)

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

BOT_CHALLENGE_MARKERS = (
    "just a moment...",
    "cf-browser-verification",
    "attention required! | cloudflare",
    "enable javascript and cookies to continue",
    "access denied",
    "please verify you are a human",
    "are you a robot",
)


@dataclass
class VerificationResult:
    candidate: CandidateFeed
    passed: bool
    reason: str
    domain: str = ""
    valid_rss_items: int = 0
    image_ratio: float = 0.0
    sample_lengths: tuple[int, ...] = ()
    avg_text_length: int = 0
    latest_published: str = ""


def _parse_int(val: Any) -> int:
    try:
        return int(str(val).strip().removesuffix("px"))
    except (ValueError, TypeError):
        return 0


def is_blocked_media_link(url: str, title: str) -> bool:
    parts = urlsplit(url)
    host = parts.netloc.lower().removeprefix("www.").removeprefix("m.")
    if host in BLOCKED_HOSTS or any(host.endswith(f".{h}") for h in BLOCKED_HOSTS):
        return True
    if BLOCKED_PATH_RE.search(parts.path or ""):
        return True
    if BLOCKED_TITLE_PREFIX_RE.search(title or ""):
        return True
    return False


def is_valid_image_url(url: str, width: Any = None, height: Any = None) -> bool:
    if not url:
        return False
    cleaned = html.unescape(url.strip())
    if cleaned.startswith("//"):
        cleaned = f"https:{cleaned}"
    if not cleaned.startswith(("http://", "https://")):
        return False
    lowered = cleaned.lower()
    if any(pat in lowered for pat in JUNK_IMAGE_PATTERNS):
        return False
    w, h = _parse_int(width), _parse_int(height)
    if (0 < w <= 32) or (0 < h <= 32):
        return False
    return True


def _clean_image_url(url: str, base_url: str = "") -> str:
    cleaned = html.unescape((url or "").strip())
    if not cleaned:
        return ""
    if cleaned.startswith("//"):
        cleaned = f"https:{cleaned}"
    elif base_url and not cleaned.startswith(("http://", "https://", "data:")):
        cleaned = urljoin(base_url, cleaned)
    return cleaned


def extract_rss_image(entry: dict[str, Any], article_url: str) -> str:
    for item in entry.get("media_content") or []:
        if not isinstance(item, dict):
            continue
        url = _clean_image_url(item.get("url", ""), article_url)
        medium = (item.get("medium") or "").lower()
        mime = (item.get("type") or "").lower()
        if medium in ("video", "audio") or mime.startswith(("video/", "audio/")):
            continue
        if medium and medium != "image" and not mime.startswith("image/") and not IMAGE_EXT_RE.search(url):
            continue
        if is_valid_image_url(url, item.get("width"), item.get("height")):
            return url

    for item in entry.get("media_thumbnail") or []:
        if not isinstance(item, dict):
            continue
        url = _clean_image_url(item.get("url", ""), article_url)
        if is_valid_image_url(url, item.get("width"), item.get("height")):
            return url

    enclosures = list(entry.get("enclosures") or [])
    for lnk in entry.get("links") or []:
        if isinstance(lnk, dict) and lnk.get("rel") == "enclosure":
            enclosures.append(lnk)
    for enc in enclosures:
        if not isinstance(enc, dict):
            continue
        url = _clean_image_url(enc.get("href") or enc.get("url") or "", article_url)
        mime = (enc.get("type") or "").lower()
        if mime and not mime.startswith("image/"):
            continue
        if not mime and not IMAGE_EXT_RE.search(url):
            continue
        if is_valid_image_url(url):
            return url

    html_blobs: list[str] = []
    if entry.get("summary"):
        html_blobs.append(str(entry["summary"]))
    if entry.get("description") and entry.get("description") != entry.get("summary"):
        html_blobs.append(str(entry["description"]))
    for c in entry.get("content") or []:
        if isinstance(c, dict) and c.get("value"):
            html_blobs.append(str(c["value"]))
    for blob in html_blobs:
        if "<img" not in blob.lower():
            continue
        soup = BeautifulSoup(blob, "html.parser")
        for img in soup.find_all("img"):
            raw_src = img.get("src") or img.get("data-src") or img.get("data-original") or ""
            url = _clean_image_url(str(raw_src), article_url)
            if is_valid_image_url(url, img.get("width"), img.get("height")):
                return url
    return ""


def parse_strict_timestamp(entry: dict[str, Any]) -> datetime | None:
    """Parse entry timestamp strictly; return None if missing or invalid."""
    for field in ("published_parsed", "updated_parsed", "created_parsed"):
        st = entry.get(field)
        if st:
            try:
                return datetime.fromtimestamp(calendar.timegm(st), tz=timezone.utc)
            except (OverflowError, OSError, ValueError):
                pass
    for field in ("published", "updated", "created"):
        raw = entry.get(field)
        if not raw:
            continue
        raw_str = str(raw).strip()
        try:
            dt = email.utils.parsedate_to_datetime(raw_str)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return dt.astimezone(timezone.utc)
        except (TypeError, ValueError):
            pass
        try:
            dt = datetime.fromisoformat(raw_str.replace("Z", "+00:00"))
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return dt.astimezone(timezone.utc)
        except ValueError:
            pass
    return None


def extract_domain(url: str) -> str:
    host = urlsplit(url).netloc.lower().strip()
    if ":" in host:
        host = host.split(":", 1)[0]
    for prefix in ("www.", "m.", "amp.", "feeds."):
        if host.startswith(prefix):
            host = host[len(prefix) :]
    # Normalize multi-subdomain institutional hosts so all sibling articles match
    if host.endswith(".nasa.gov"):
        return "nasa.gov"
    return host


def _extract_jsonld_article_body(soup: BeautifulSoup) -> str:
    """Extract articleBody from <script type='application/ld+json'> blocks."""
    best = ""

    def walk(node: Any) -> None:
        nonlocal best
        if isinstance(node, list):
            for item in node:
                walk(item)
            return
        if not isinstance(node, dict):
            return

        body = node.get("articleBody")
        if isinstance(body, str):
            cleaned = re.sub(r"\s+", " ", html.unescape(body)).strip()
            if len(cleaned) > len(best):
                best = cleaned
        elif isinstance(body, list):
            joined = " ".join(str(x) for x in body if isinstance(x, str))
            cleaned = re.sub(r"\s+", " ", html.unescape(joined)).strip()
            if len(cleaned) > len(best):
                best = cleaned

        if "@graph" in node:
            walk(node["@graph"])
        if "mainEntity" in node:
            walk(node["mainEntity"])

    for script in soup.find_all("script", attrs={"type": re.compile(r"ld\+json", re.I)}):
        raw = script.string or script.get_text()
        if not raw or not raw.strip():
            continue
        try:
            data = json.loads(raw)
        except json.JSONDecodeError:
            continue
        walk(data)

    return best


def _extract_dom_paragraphs(soup: BeautifulSoup) -> str:
    """Fallback: gather real <p> text inside <article> or <main>."""
    soup_copy = BeautifulSoup(str(soup), "html.parser")
    for tag in soup_copy(["script", "style", "noscript", "nav", "header", "footer", "aside", "form", "figcaption"]):
        tag.decompose()

    containers = (
        soup_copy.find_all("article")
        or soup_copy.find_all("main")
        or soup_copy.find_all(attrs={"role": "main"})
        or [soup_copy.body]
    )

    best_text = ""
    for container in containers:
        if container is None:
            continue
        paragraphs: list[str] = []
        for p in container.find_all("p"):
            txt = re.sub(r"\s+", " ", html.unescape(p.get_text(" ", strip=True))).strip()
            if len(txt) >= 35:
                paragraphs.append(txt)
        candidate_text = " ".join(paragraphs)
        if len(candidate_text) > len(best_text):
            best_text = candidate_text

    return best_text


def probe_article_fulltext(session: requests.Session, url: str) -> tuple[int, str | None]:
    """Fetch article HTML (with 1 retry on timeout) and return (extracted_text_length, error_reason)."""
    resp: requests.Response | None = None
    last_err = ""
    for attempt in range(2):
        try:
            resp = session.get(
                url,
                headers=BROWSER_HEADERS,
                timeout=REQUEST_TIMEOUT,
                allow_redirects=True,
            )
            break
        except requests.Timeout:
            last_err = "timeout"
        except requests.RequestException as exc:
            return 0, f"http_err({type(exc).__name__})"

    if resp is None:
        return 0, last_err or "timeout"

    if resp.status_code in (401, 403):
        return 0, f"HTTP {resp.status_code}"
    if resp.status_code == 429:
        return 0, "HTTP 429"
    if resp.status_code >= 400:
        return 0, f"HTTP {resp.status_code}"

    page_text_lower = resp.text[:4000].lower()
    if any(marker in page_text_lower for marker in BOT_CHALLENGE_MARKERS):
        return 0, "Cloudflare/bot-block"

    soup = BeautifulSoup(resp.text, "html.parser")
    jsonld_body = _extract_jsonld_article_body(soup)
    if len(jsonld_body) >= MIN_FULLTEXT_CHARS:
        return len(jsonld_body), None

    dom_body = _extract_dom_paragraphs(soup)
    best_len = max(len(jsonld_body), len(dom_body))
    if best_len < MIN_FULLTEXT_CHARS:
        return best_len, f"paywall/short({best_len} chars)"
    return best_len, None


def verify_candidate(candidate: CandidateFeed, now_utc: datetime) -> VerificationResult:
    session = requests.Session()
    try:
        try:
            resp = session.get(candidate.url, headers=RSS_HEADERS, timeout=REQUEST_TIMEOUT)
        except requests.Timeout:
            return VerificationResult(candidate, False, "RSS timeout")
        except requests.RequestException as exc:
            return VerificationResult(candidate, False, f"RSS HTTP error ({type(exc).__name__})")

        if resp.status_code != 200:
            return VerificationResult(candidate, False, f"RSS HTTP {resp.status_code}")

        parsed = feedparser.parse(resp.content)
        entries = parsed.get("entries") or []
        if not entries:
            return VerificationResult(candidate, False, "RSS empty/invalid XML")

        valid_entries: list[tuple[datetime, str, str]] = []  # (dt, url, image_url)
        for entry in entries:
            title = str(entry.get("title") or "").strip()
            link = str(entry.get("link") or "").strip()
            if not link and entry.get("links"):
                for lnk in entry["links"]:
                    if isinstance(lnk, dict) and lnk.get("rel") == "alternate" and lnk.get("href"):
                        link = str(lnk["href"]).strip()
                        break
            if not title or not link or not link.startswith(("http://", "https://")):
                continue
            if is_blocked_media_link(link, title):
                continue
            dt = parse_strict_timestamp(entry)
            if dt is None:
                continue
            img = extract_rss_image(entry, link)
            valid_entries.append((dt, link, img))

        if len(valid_entries) < MIN_VALID_RSS_ITEMS:
            return VerificationResult(
                candidate,
                False,
                f"RSS too few valid items ({len(valid_entries)} < {MIN_VALID_RSS_ITEMS})",
                valid_rss_items=len(valid_entries),
            )

        valid_entries.sort(key=lambda x: x[0], reverse=True)
        latest_dt = valid_entries[0][0]
        latest_str = latest_dt.strftime("%Y-%m-%d")

        # Determine canonical publisher domain from actual article URLs
        domain_counts = Counter(extract_domain(u) for _, u, _ in valid_entries if extract_domain(u))
        domain = domain_counts.most_common(1)[0][0] if domain_counts else extract_domain(candidate.url)

        # Reject feeds that have been dead/frozen for weeks (e.g. VOA frozen since 2025)
        if latest_dt < now_utc - timedelta(days=MAX_STALE_DAYS):
            return VerificationResult(
                candidate,
                False,
                f"RSS stale (latest {latest_str})",
                domain=domain,
                valid_rss_items=len(valid_entries),
                latest_published=latest_str,
            )

        # Criterion 4: cover image ratio
        with_img = sum(1 for _, _, img in valid_entries if img)
        image_ratio = with_img / len(valid_entries)
        if image_ratio < MIN_IMAGE_RATIO:
            return VerificationResult(
                candidate,
                False,
                f"low cover image ratio ({with_img}/{len(valid_entries)} = {image_ratio:.0%})",
                domain=domain,
                valid_rss_items=len(valid_entries),
                image_ratio=image_ratio,
                latest_published=latest_str,
            )

        # Criteria 2 & 3: probe 2 newest articles for full-text extraction >= 900 chars
        sample_urls = [u for _, u, _ in valid_entries[:SAMPLE_ARTICLE_COUNT]]
        lengths: list[int] = []
        errors: list[str] = []
        for url in sample_urls:
            text_len, err = probe_article_fulltext(session, url)
            lengths.append(text_len)
            if err:
                errors.append(err)

        passed_samples = sum(1 for length in lengths if length >= MIN_FULLTEXT_CHARS)
        avg_len = int(round(sum(lengths) / len(lengths))) if lengths else 0

        if passed_samples < 1:
            reason_detail = "; ".join(errors) if errors else f"short text ({lengths})"
            return VerificationResult(
                candidate,
                False,
                f"full-text fail: {reason_detail}",
                domain=domain,
                valid_rss_items=len(valid_entries),
                image_ratio=image_ratio,
                sample_lengths=tuple(lengths),
                avg_text_length=avg_len,
                latest_published=latest_str,
            )

        return VerificationResult(
            candidate,
            True,
            "OK",
            domain=domain,
            valid_rss_items=len(valid_entries),
            image_ratio=image_ratio,
            sample_lengths=tuple(lengths),
            avg_text_length=avg_len,
            latest_published=latest_str,
        )
    finally:
        session.close()


def main() -> int:
    now_utc = datetime.now(timezone.utc).replace(microsecond=0)
    verified_at = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    logger.info("Verifying %d official RSS candidate sources...", len(CANDIDATE_FEEDS))

    results: list[VerificationResult] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as executor:
        futures = [executor.submit(verify_candidate, cand, now_utc) for cand in CANDIDATE_FEEDS]
        for future in futures:
            results.append(future.result())

    # Print formatted report table
    print("\n" + "=" * 124)
    print(
        f"{'STATUS':<7} | {'CATEGORY':<10} | {'CEFR':<4} | {'SOURCE':<27} | "
        f"{'DOMAIN':<20} | {'RSS':>3} | {'IMG%':>4} | {'AVG_TXT':>7} | REASON"
    )
    print("-" * 124)
    for res in results:
        status = "PASS" if res.passed else "REJECT"
        img_pct = f"{res.image_ratio * 100:3.0f}%" if res.valid_rss_items else "  -"
        print(
            f"{status:<7} | {res.candidate.category:<10} | {res.candidate.cefr:<4} | "
            f"{res.candidate.source:<27} | {res.domain[:20]:<20} | "
            f"{res.valid_rss_items:>3} | {img_pct:>4} | {res.avg_text_length:>7} | {res.reason}"
        )
    print("=" * 124)

    approved = [
        {
            "url": res.candidate.url,
            "source": res.candidate.source,
            "domain": res.domain,
            "category": res.candidate.category,
            "cefr": res.candidate.cefr,
            "sourceTier": "official",
            "avgTextLength": res.avg_text_length,
            "verifiedAt": verified_at,
        }
        for res in results
        if res.passed
    ]

    APPROVED_SOURCES_PATH.write_text(
        json.dumps(approved, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )

    pass_by_cat = Counter(r.candidate.category for r in results if r.passed)
    fail_by_cat = Counter(r.candidate.category for r in results if not r.passed)
    pass_by_cefr = Counter(r.candidate.cefr for r in results if r.passed)

    print("\n=== VERIFICATION SUMMARY ===")
    print(f"Total tested: {len(results)} | PASS: {len(approved)} | REJECT: {len(results) - len(approved)}")
    for cat in CATEGORIES:
        print(f"  - {cat:<10}: {pass_by_cat.get(cat, 0):2d} PASS, {fail_by_cat.get(cat, 0):2d} REJECT")
    print(
        "By CEFR (PASS): "
        + ", ".join(f"{lvl}={pass_by_cefr.get(lvl, 0)}" for lvl in ("A2", "B1", "B2", "C1"))
    )
    print(f"Saved approved sources to: {APPROVED_SOURCES_PATH}")

    under_min = [c for c in CATEGORIES if pass_by_cat.get(c, 0) < 3]
    if under_min:
        logger.warning("Categories with < 3 PASS sources: %s", ", ".join(under_min))
    return 0


if __name__ == "__main__":
    sys.exit(main())
