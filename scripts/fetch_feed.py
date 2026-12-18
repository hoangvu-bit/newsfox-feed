#!/usr/bin/env python3
"""Static RSS news feed aggregator for NEWSFOX bilingual reading app.

Reads whitelisted official sources from scripts/approved_sources.json,
maintains a 200-article rolling pool (up to 40 per category, 3-day retention
for cached articles) prioritizing articles published today in Vietnam time
(UTC+7), using metadata and short RSS summaries only (hasFullText=false).
Reuses cached Vietnamese titles so only newly discovered articles are sent
to Google Translate GTX (batches of 15 with 0.6s delay).
"""

from __future__ import annotations

import calendar
import concurrent.futures
import email.utils
import hashlib
import html
import json
import logging
import os
import re
import sys
import tempfile
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any
from urllib.parse import parse_qsl, urlencode, urljoin, urlsplit, urlunsplit

import feedparser
import requests
from bs4 import BeautifulSoup

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%H:%M:%S",
)
logger = logging.getLogger("newsfox.fetch_feed")

ROOT_DIR = Path(__file__).resolve().parent.parent
APPROVED_SOURCES_PATH = ROOT_DIR / "scripts" / "approved_sources.json"
OUTPUT_PATH = ROOT_DIR / "docs" / "latest_feed.json"

SCHEMA_VERSION = 1
MAX_PER_CATEGORY = 40
MAX_ARTICLES = 200
MAX_ITEMS_PER_FEED = 15
RETENTION_DAYS = 3
MIN_VALID_ARTICLES = 30
TRANSLATE_BATCH_SIZE = 15
TRANSLATE_BATCH_DELAY = 0.6
REQUEST_TIMEOUT = 15
MAX_SUMMARY_LENGTH = 340

VN_TZ = timezone(timedelta(hours=7))

CATEGORIES = [
    "Technology",
    "Science",
    "World",
    "Business",
    "Lifestyle",
]

USER_AGENT = (
    "Mozilla/5.0 (compatible; NEWSFOX-FeedBot/1.0; "
    "+https://github.com/newsfox-feed)"
)


@dataclass(frozen=True)
class FeedSource:
    name: str
    url: str
    domain: str
    category: str
    cefr_level: str
    source_tier: str = "official"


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

TRACKING_PARAM_PREFIXES = ("utm_", "at_", "ns_", "guce_", "mc_", "fb_", "ga_")
TRACKING_PARAMS = {
    "fbclid",
    "gclid",
    "dclid",
    "msclkid",
    "ocid",
    "ref",
    "source",
    "ncid",
    "cmp",
    "guccounter",
    "taid",
    "s",
    "yclid",
    "igshid",
    "feature",
    "si",
    "share",
    "rss",
    "cid",
    "src",
}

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
TECHCRUNCH_BOILERPLATE_RE = re.compile(
    r"\s*The post .+ appeared first on .+\.?$",
    re.IGNORECASE,
)
READ_MORE_BOILERPLATE_RE = re.compile(
    r"\s*(Continue reading\.{0,3}|Read more\.{0,3}|Read the full story\.{0,3})$",
    re.IGNORECASE,
)


@dataclass
class Article:
    id: str
    title: str
    title_vi: str
    summary: str
    url: str
    canonical_key: str
    image_url: str
    source: str
    source_tier: str
    category: str
    cefr_level: str
    published_at: datetime

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "title": self.title,
            "titleVi": self.title_vi,
            "summary": self.summary,
            "url": self.url,
            "imageUrl": self.image_url,
            "source": self.source,
            "sourceTier": self.source_tier,
            "category": self.category,
            "cefrLevel": self.cefr_level,
            "originalLanguage": "en",
            "publishedAt": self.published_at.astimezone(timezone.utc).strftime(
                "%Y-%m-%dT%H:%M:%SZ"
            ),
            "hasFullText": False,
        }


def load_approved_sources() -> list[FeedSource]:
    """Load verified official RSS feeds from scripts/approved_sources.json."""
    if not APPROVED_SOURCES_PATH.exists():
        raise FileNotFoundError(
            f"Approved sources file not found: {APPROVED_SOURCES_PATH}. "
            "Run scripts/verify_sources.py first."
        )

    raw = json.loads(APPROVED_SOURCES_PATH.read_text(encoding="utf-8"))
    items = raw.get("sources") if isinstance(raw, dict) else raw
    if not isinstance(items, list):
        raise ValueError(f"Invalid JSON format in {APPROVED_SOURCES_PATH}")

    feeds: list[FeedSource] = []
    for item in items:
        if not isinstance(item, dict):
            continue
        url = str(item.get("url") or "").strip()
        source = str(item.get("source") or "").strip()
        domain = str(item.get("domain") or "").strip().lower()
        category = str(item.get("category") or "").strip()
        cefr = str(item.get("cefr") or "B1").strip()
        source_tier = str(item.get("sourceTier") or "official").strip()
        if not (url and source and domain and category in CATEGORIES):
            continue
        feeds.append(
            FeedSource(
                name=source,
                url=url,
                domain=domain,
                category=category,
                cefr_level=cefr,
                source_tier=source_tier,
            )
        )

    if not feeds:
        raise ValueError(f"No valid approved sources found in {APPROVED_SOURCES_PATH}")
    return feeds


def extract_host(url: str) -> str:
    host = urlsplit(url).netloc.lower().strip()
    if ":" in host:
        host = host.split(":", 1)[0]
    for prefix in ("www.", "m.", "amp."):
        if host.startswith(prefix):
            host = host[len(prefix) :]
    return host


def matches_domain(url: str, approved_domain: str) -> bool:
    """Return True if url's host matches approved_domain (or subdomain of it)."""
    host = extract_host(url)
    dom = approved_domain.lower().strip()
    if not host or not dom:
        return False
    if host == dom or host.endswith(f".{dom}"):
        return True
    # BBC feeds occasionally mix bbc.co.uk and bbc.com
    if dom == "bbc.co.uk" and (host == "bbc.com" or host.endswith(".bbc.com")):
        return True
    if dom == "bbc.com" and (host == "bbc.co.uk" or host.endswith(".bbc.co.uk")):
        return True
    return False


def matches_any_approved_domain(url: str, approved_domains: set[str]) -> bool:
    return any(matches_domain(url, dom) for dom in approved_domains)


def make_http_session() -> requests.Session:
    session = requests.Session()
    session.headers.update(
        {
            "User-Agent": USER_AGENT,
            "Accept": (
                "application/rss+xml, application/atom+xml, "
                "application/xml, text/xml;q=0.9, */*;q=0.8"
            ),
            "Accept-Language": "en-US,en;q=0.9",
        }
    )
    return session


def normalize_url(raw_url: str) -> tuple[str, str]:
    """Return (clean_url, canonical_dedup_key) with tracking queries removed."""
    raw_url = html.unescape((raw_url or "").strip())
    if not raw_url:
        return "", ""

    parts = urlsplit(raw_url)
    scheme = parts.scheme.lower()
    if scheme not in ("http", "https") or not parts.netloc:
        return "", ""

    netloc = parts.netloc.lower()
    path = re.sub(r"/{2,}", "/", parts.path or "/")

    filtered_query: list[tuple[str, str]] = []
    for key, val in parse_qsl(parts.query, keep_blank_values=False):
        key_lower = key.lower()
        if key_lower in TRACKING_PARAMS or key_lower.startswith(TRACKING_PARAM_PREFIXES):
            continue
        filtered_query.append((key, val))

    clean_query = urlencode(filtered_query, doseq=True)
    clean_url = urlunsplit((scheme, netloc, path, clean_query, ""))

    dedup_host = netloc.removeprefix("www.")
    dedup_path = path.rstrip("/") or "/"
    dedup_query = urlencode(sorted(filtered_query), doseq=True)
    canonical_key = (
        f"{dedup_host}{dedup_path}?{dedup_query}"
        if dedup_query
        else f"{dedup_host}{dedup_path}"
    )

    return clean_url, canonical_key


def is_blocked_media_link(url: str, title: str) -> bool:
    """Filter out video, podcast, live stream, audio, and YouTube links."""
    parts = urlsplit(url)
    host = parts.netloc.lower().removeprefix("www.").removeprefix("m.")
    if host in BLOCKED_HOSTS or any(host.endswith(f".{h}") for h in BLOCKED_HOSTS):
        return True
    if BLOCKED_PATH_RE.search(parts.path or ""):
        return True
    if BLOCKED_TITLE_PREFIX_RE.search(title or ""):
        return True
    return False


def _parse_int(val: Any) -> int:
    try:
        return int(str(val).strip().removesuffix("px"))
    except (ValueError, TypeError):
        return 0


def is_valid_image_url(url: str, width: Any = None, height: Any = None) -> bool:
    """Validate cover image URL and filter out junk/tracker/icon images."""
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


def _clean_image_url(url: str, base_url: str = "") -> str:
    cleaned = html.unescape((url or "").strip())
    if not cleaned:
        return ""
    if cleaned.startswith("//"):
        cleaned = f"https:{cleaned}"
    elif base_url and not cleaned.startswith(("http://", "https://", "data:")):
        cleaned = urljoin(base_url, cleaned)
    return cleaned


def extract_image_url(entry: dict[str, Any], article_url: str) -> str:
    """Extract clean cover image strictly in order:
    media:content -> media:thumbnail -> enclosure -> <img> in HTML summary/content.
    """
    # 1. media:content
    media_contents = entry.get("media_content") or []
    best_url = ""
    best_width = -1
    for item in media_contents:
        if not isinstance(item, dict):
            continue
        url = _clean_image_url(item.get("url", ""), article_url)
        medium = (item.get("medium") or "").lower()
        mime = (item.get("type") or "").lower()
        if medium in ("video", "audio") or mime.startswith(("video/", "audio/")):
            continue
        if medium and medium != "image" and not mime.startswith("image/") and not IMAGE_EXT_RE.search(url):
            continue
        if not is_valid_image_url(url, item.get("width"), item.get("height")):
            continue
        width = _parse_int(item.get("width"))
        if width > best_width or not best_url:
            best_width = width
            best_url = url
    if best_url:
        return best_url

    # 2. media:thumbnail
    media_thumbs = entry.get("media_thumbnail") or []
    best_url = ""
    best_width = -1
    for item in media_thumbs:
        if not isinstance(item, dict):
            continue
        url = _clean_image_url(item.get("url", ""), article_url)
        if not is_valid_image_url(url, item.get("width"), item.get("height")):
            continue
        width = _parse_int(item.get("width"))
        if width > best_width or not best_url:
            best_width = width
            best_url = url
    if best_url:
        return best_url

    # 3. enclosure
    enclosures = list(entry.get("enclosures") or [])
    for link in entry.get("links") or []:
        if isinstance(link, dict) and link.get("rel") == "enclosure":
            enclosures.append(link)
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

    # 4. <img> in HTML summary / description / content
    html_blobs: list[str] = []
    if entry.get("summary"):
        html_blobs.append(str(entry["summary"]))
    if entry.get("description") and entry.get("description") != entry.get("summary"):
        html_blobs.append(str(entry["description"]))
    for content_item in entry.get("content") or []:
        if isinstance(content_item, dict) and content_item.get("value"):
            html_blobs.append(str(content_item["value"]))

    for blob in html_blobs:
        if "<img" not in blob.lower():
            continue
        soup = BeautifulSoup(blob, "html.parser")
        for img in soup.find_all("img"):
            raw_src = (
                img.get("src")
                or img.get("data-src")
                or img.get("data-original")
                or ""
            )
            url = _clean_image_url(str(raw_src), article_url)
            if is_valid_image_url(url, img.get("width"), img.get("height")):
                return url

    return ""


def clean_text(raw_html: str) -> str:
    if not raw_html:
        return ""
    if "<" in raw_html and ">" in raw_html:
        soup = BeautifulSoup(raw_html, "html.parser")
        for tag in soup(["script", "style", "figcaption"]):
            tag.decompose()
        text = soup.get_text(" ", strip=True)
    else:
        text = raw_html
    text = html.unescape(text)
    text = re.sub(r"\s+", " ", text).strip()
    return text


def extract_summary(entry: dict[str, Any], title: str) -> str:
    """Extract short RSS summary only (never full text)."""
    raw = entry.get("summary") or entry.get("description") or ""
    if not raw and entry.get("content"):
        first_content = entry["content"][0]
        if isinstance(first_content, dict):
            raw = first_content.get("value") or ""

    text = clean_text(str(raw))
    text = TECHCRUNCH_BOILERPLATE_RE.sub("", text).strip()
    text = READ_MORE_BOILERPLATE_RE.sub("", text).strip()

    if not text or text.lower() == title.lower():
        return ""

    if len(text) > MAX_SUMMARY_LENGTH:
        cut = text[:MAX_SUMMARY_LENGTH].rsplit(" ", 1)[0].rstrip(" ,;:-")
        text = f"{cut}..."
    return text


def parse_published_at(entry: dict[str, Any], now_utc: datetime) -> datetime:
    """Normalize entry publication timestamp to UTC datetime."""
    for field in ("published_parsed", "updated_parsed", "created_parsed"):
        struct_time = entry.get(field)
        if struct_time:
            try:
                ts = calendar.timegm(struct_time)
                dt = datetime.fromtimestamp(ts, tz=timezone.utc)
                return min(dt, now_utc + timedelta(minutes=5))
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
            return min(dt.astimezone(timezone.utc), now_utc + timedelta(minutes=5))
        except (TypeError, ValueError):
            pass
        try:
            dt = datetime.fromisoformat(raw_str.replace("Z", "+00:00"))
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return min(dt.astimezone(timezone.utc), now_utc + timedelta(minutes=5))
        except ValueError:
            pass

    return now_utc


def fetch_single_feed(
    feed: FeedSource,
    now_utc: datetime,
) -> tuple[FeedSource, list[Article], str | None]:
    """Download and parse one approved RSS/Atom source, enforcing domain whitelist
    and taking up to MAX_ITEMS_PER_FEED (15) newest valid articles.
    """
    session = make_http_session()
    try:
        resp = session.get(feed.url, timeout=REQUEST_TIMEOUT)
        resp.raise_for_status()
    except requests.RequestException as exc:
        return feed, [], f"HTTP error: {exc}"
    finally:
        session.close()

    parsed = feedparser.parse(resp.content)
    entries = parsed.get("entries") or []
    if not entries:
        bozo_exc = parsed.get("bozo_exception")
        return feed, [], f"No entries returned (bozo={bozo_exc})"

    articles: list[Article] = []
    for entry in entries:
        raw_title = clean_text(str(entry.get("title") or ""))
        if not raw_title or len(raw_title) < 8:
            continue

        raw_link = str(entry.get("link") or "")
        if not raw_link and entry.get("links"):
            for lnk in entry["links"]:
                if isinstance(lnk, dict) and lnk.get("rel") == "alternate" and lnk.get("href"):
                    raw_link = str(lnk["href"])
                    break

        clean_url, canonical_key = normalize_url(raw_link)
        if not clean_url or not canonical_key:
            continue

        # Enforce approved domain whitelist
        if not matches_domain(clean_url, feed.domain):
            continue

        if is_blocked_media_link(clean_url, raw_title):
            continue

        image_url = extract_image_url(entry, clean_url)
        summary = extract_summary(entry, raw_title)
        published_at = parse_published_at(entry, now_utc)
        article_id = hashlib.sha256(canonical_key.encode("utf-8")).hexdigest()[:16]

        articles.append(
            Article(
                id=article_id,
                title=raw_title,
                title_vi="",
                summary=summary,
                url=clean_url,
                canonical_key=canonical_key,
                image_url=image_url,
                source=feed.name,
                source_tier=feed.source_tier,
                category=feed.category,
                cefr_level=feed.cefr_level,
                published_at=published_at,
            )
        )

    articles.sort(key=lambda a: a.published_at, reverse=True)
    return feed, articles[:MAX_ITEMS_PER_FEED], None


def load_existing_articles(
    now_utc: datetime,
    approved_domains: set[str],
) -> tuple[dict[str, Article], dict[str, str]]:
    """Load non-expired whitelisted articles (within RETENTION_DAYS = 3 days)
    from docs/latest_feed.json, keyed by canonical URL to preserve titleVi.
    Also returns a canonical_key -> titleVi map for all cached entries so
    existing translations are reused 100% without redundant GTX calls.
    """
    if not OUTPUT_PATH.exists():
        logger.info("No existing %s found; starting fresh rolling pool.", OUTPUT_PATH)
        return {}, {}

    try:
        payload = json.loads(OUTPUT_PATH.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        logger.warning("Failed to read existing %s (%s); starting fresh.", OUTPUT_PATH, exc)
        return {}, {}

    raw_items = payload.get("articles")
    if not isinstance(raw_items, list):
        return {}, {}

    cutoff = now_utc - timedelta(days=RETENTION_DAYS)
    retained: dict[str, Article] = {}
    cached_vi: dict[str, str] = {}
    expired_count = 0
    unapproved_count = 0

    for item in raw_items:
        if not isinstance(item, dict):
            continue

        title = str(item.get("title") or "").strip()
        category = str(item.get("category") or "").strip()
        if not title or category not in CATEGORIES:
            continue

        clean_url, canonical_key = normalize_url(str(item.get("url") or ""))
        if not clean_url or not canonical_key:
            continue
        if is_blocked_media_link(clean_url, title):
            continue

        title_vi = str(item.get("titleVi") or "").strip()
        if title_vi:
            cached_vi[canonical_key] = title_vi

        if not matches_any_approved_domain(clean_url, approved_domains):
            unapproved_count += 1
            continue

        raw_pub = str(item.get("publishedAt") or "").strip()
        if not raw_pub:
            continue
        try:
            published_at = datetime.fromisoformat(raw_pub.replace("Z", "+00:00"))
            if published_at.tzinfo is None:
                published_at = published_at.replace(tzinfo=timezone.utc)
            published_at = published_at.astimezone(timezone.utc)
        except ValueError:
            continue

        if published_at < cutoff:
            expired_count += 1
            continue

        raw_img = str(item.get("imageUrl") or "").strip()
        image_url = raw_img if is_valid_image_url(raw_img) else ""
        article_id = (
            str(item.get("id") or "").strip()
            or hashlib.sha256(canonical_key.encode("utf-8")).hexdigest()[:16]
        )

        art = Article(
            id=article_id,
            title=title,
            title_vi=title_vi,
            summary=str(item.get("summary") or "").strip(),
            url=clean_url,
            canonical_key=canonical_key,
            image_url=image_url,
            source=str(item.get("source") or "").strip(),
            source_tier=str(item.get("sourceTier") or "official").strip(),
            category=category,
            cefr_level=str(item.get("cefrLevel") or "B1").strip(),
            published_at=published_at,
        )

        existing = retained.get(canonical_key)
        if existing is None:
            retained[canonical_key] = art
        else:
            retained[canonical_key] = _merge_duplicate(existing, art)

    logger.info(
        "Loaded %d valid cached articles from %s (within %d days; %d expired, %d dropped unapproved domain).",
        len(retained),
        OUTPUT_PATH.name,
        RETENTION_DAYS,
        expired_count,
        unapproved_count,
    )
    return retained, cached_vi


def _merge_duplicate(existing: Article, incoming: Article) -> Article:
    """Merge two articles sharing the same canonical URL, preserving any
    already-translated titleVi and preferring the better cover image.
    """
    if existing.title_vi and not incoming.title_vi:
        title, title_vi = existing.title, existing.title_vi
    elif incoming.title_vi and not existing.title_vi:
        title, title_vi = incoming.title, incoming.title_vi
    elif incoming.published_at > existing.published_at:
        title = incoming.title
        title_vi = incoming.title_vi or existing.title_vi
    else:
        title = existing.title
        title_vi = existing.title_vi or incoming.title_vi

    image_url = existing.image_url or incoming.image_url
    summary = existing.summary or incoming.summary
    published_at = max(existing.published_at, incoming.published_at)

    existing_rank = (1 if existing.title_vi else 0, 1 if existing.image_url else 0, existing.published_at)
    incoming_rank = (1 if incoming.title_vi else 0, 1 if incoming.image_url else 0, incoming.published_at)
    base = existing if existing_rank >= incoming_rank else incoming

    return Article(
        id=base.id,
        title=title,
        title_vi=title_vi,
        summary=summary,
        url=base.url,
        canonical_key=base.canonical_key,
        image_url=image_url,
        source=base.source,
        source_tier="official",
        category=base.category,
        cefr_level=base.cefr_level,
        published_at=published_at,
    )


def merge_and_deduplicate(
    existing_by_url: dict[str, Article],
    fresh_articles: list[Article],
    cached_vi: dict[str, str] | None = None,
) -> list[Article]:
    """Merge cached valid articles with freshly fetched RSS articles.
    Deduplicates by canonical URL (preserving titleVi and best imageUrl)
    and then by normalized headline.
    """
    by_url: dict[str, Article] = dict(existing_by_url)
    for art in fresh_articles:
        if cached_vi and not art.title_vi and art.canonical_key in cached_vi:
            art.title_vi = cached_vi[art.canonical_key]
        current = by_url.get(art.canonical_key)
        if current is None:
            by_url[art.canonical_key] = art
        else:
            by_url[art.canonical_key] = _merge_duplicate(current, art)

    seen_titles: set[str] = set()
    unique: list[Article] = []
    candidates = sorted(
        by_url.values(),
        key=lambda a: (1 if a.title_vi else 0, 1 if a.image_url else 0, a.published_at),
        reverse=True,
    )
    for art in candidates:
        title_key = re.sub(r"[^a-z0-9]+", " ", art.title.lower()).strip()
        if title_key in seen_titles:
            continue
        seen_titles.add(title_key)
        unique.append(art)

    return unique


def is_published_today_vn(dt: datetime, now_utc: datetime) -> bool:
    return dt.astimezone(VN_TZ).date() == now_utc.astimezone(VN_TZ).date()


def select_balanced_articles(
    articles: list[Article],
    now_utc: datetime,
) -> list[Article]:
    """Balance across 5 categories: up to MAX_PER_CATEGORY (40) per category,
    total up to MAX_ARTICLES (200).
    Within each category prioritize:
      1) Articles published TODAY in Vietnam time (UTC+7)
      2) Articles with clean cover images
      3) Newest publishedAt descending
    Round-robin across all 5 categories, then sort final pool by publishedAt descending
    (keeping today's UTC+7 articles naturally at the very top).
    """
    today_vn = now_utc.astimezone(VN_TZ).date()

    by_category: dict[str, list[Article]] = defaultdict(list)
    for art in articles:
        if art.category in CATEGORIES:
            by_category[art.category].append(art)

    ordered_queues: dict[str, list[Article]] = {}
    for cat in CATEGORIES:
        cat_items = sorted(
            by_category.get(cat, []),
            key=lambda a: (
                1 if a.published_at.astimezone(VN_TZ).date() == today_vn else 0,
                1 if a.image_url else 0,
                a.published_at,
            ),
            reverse=True,
        )
        ordered_queues[cat] = cat_items[:MAX_PER_CATEGORY]

    selected: list[Article] = []
    indices = {cat: 0 for cat in CATEGORIES}
    while len(selected) < MAX_ARTICLES:
        progressed = False
        for cat in CATEGORIES:
            if len(selected) >= MAX_ARTICLES:
                break
            queue = ordered_queues[cat]
            idx = indices[cat]
            if idx < len(queue):
                selected.append(queue[idx])
                indices[cat] = idx + 1
                progressed = True
        if not progressed:
            break

    selected.sort(
        key=lambda a: (
            1 if a.published_at.astimezone(VN_TZ).date() == today_vn else 0,
            a.published_at,
            1 if a.image_url else 0,
        ),
        reverse=True,
    )
    return selected


def _gtx_translate(session: requests.Session, text: str) -> str:
    resp = session.post(
        "https://translate.googleapis.com/translate_a/single",
        params={"client": "gtx", "sl": "en", "tl": "vi", "dt": "t"},
        data={"q": text},
        timeout=REQUEST_TIMEOUT,
    )
    resp.raise_for_status()
    payload = resp.json()
    if not isinstance(payload, list) or not payload or not isinstance(payload[0], list):
        return ""
    parts = [
        str(segment[0])
        for segment in payload[0]
        if isinstance(segment, list) and segment and segment[0] is not None
    ]
    return "".join(parts)


def translate_titles_batch(articles: list[Article]) -> tuple[int, int]:
    """Batch-translate ONLY untranslated titles (en -> vi) in chunks of 15 via
    Google Translate GTX with 0.6s delay between batches to avoid HTTP 429.
    Articles that already have titleVi are untouched.
    Fault-tolerant: leaves titleVi as '' on error without crashing.
    Returns (cached_reused_count, newly_translated_count).
    """
    pending = [art for art in articles if not art.title_vi.strip()]
    reused_count = len(articles) - len(pending)

    if not pending:
        logger.info(
            "All %d article titles already have cached titleVi; skipping Google GTX calls.",
            len(articles),
        )
        return reused_count, 0

    logger.info(
        "Translating %d new titles in batches of %d (%.1fs delay; %d cached titles reused)...",
        len(pending),
        TRANSLATE_BATCH_SIZE,
        TRANSLATE_BATCH_DELAY,
        reused_count,
    )

    newly_translated = 0
    session = requests.Session()
    session.headers.update({"User-Agent": USER_AGENT})
    try:
        for start in range(0, len(pending), TRANSLATE_BATCH_SIZE):
            batch = pending[start : start + TRANSLATE_BATCH_SIZE]
            sanitized = [re.sub(r"[\r\n]+", " ", art.title).strip() for art in batch]
            joined = "\n".join(sanitized)

            try:
                translated_blob = _gtx_translate(session, joined)
                lines = [line.strip() for line in translated_blob.split("\n")]
                if len(lines) == len(batch):
                    for art, vi in zip(batch, lines):
                        art.title_vi = vi
                        if vi:
                            newly_translated += 1
                else:
                    logger.warning(
                        "Batch %d line-count mismatch (%d != %d); falling back per-item",
                        start // TRANSLATE_BATCH_SIZE + 1,
                        len(lines),
                        len(batch),
                    )
                    for art, src_title in zip(batch, sanitized):
                        try:
                            vi = _gtx_translate(session, src_title).strip()
                            art.title_vi = vi
                            if vi:
                                newly_translated += 1
                        except Exception as item_exc:
                            logger.warning("Single translation failed: %s", item_exc)
                            art.title_vi = ""
                        time.sleep(0.2)
            except Exception as exc:
                logger.warning(
                    "Batch %d translation failed (keeping empty titleVi): %s",
                    start // TRANSLATE_BATCH_SIZE + 1,
                    exc,
                )
                for art in batch:
                    art.title_vi = ""

            if start + TRANSLATE_BATCH_SIZE < len(pending):
                time.sleep(TRANSLATE_BATCH_DELAY)
    finally:
        session.close()

    return reused_count, newly_translated


def write_feed_json(articles: list[Article], now_utc: datetime) -> bool:
    """Atomically write docs/latest_feed.json. Returns True if file changed."""
    OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    serialized_articles = [art.to_dict() for art in articles]

    if OUTPUT_PATH.exists():
        try:
            existing = json.loads(OUTPUT_PATH.read_text(encoding="utf-8"))
            if existing.get("articles") == serialized_articles:
                logger.info(
                    "Article list unchanged from existing %s; keeping file untouched.",
                    OUTPUT_PATH,
                )
                return False
        except (OSError, json.JSONDecodeError):
            pass

    payload = {
        "schemaVersion": SCHEMA_VERSION,
        "generatedAt": now_utc.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "count": len(serialized_articles),
        "articles": serialized_articles,
    }

    content = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    fd, tmp_name = tempfile.mkstemp(
        dir=str(OUTPUT_PATH.parent),
        prefix=".latest_feed_",
        suffix=".tmp",
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(content)
        os.replace(tmp_name, OUTPUT_PATH)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise

    return True


def main() -> int:
    now_utc = datetime.now(timezone.utc).replace(microsecond=0)
    today_vn = now_utc.astimezone(VN_TZ).date()
    yesterday_vn = today_vn - timedelta(days=1)

    # 1. Load whitelisted official sources
    try:
        feeds = load_approved_sources()
    except (OSError, ValueError) as exc:
        logger.error("Cannot load approved sources: %s", exc)
        return 1

    approved_domains = {f.domain for f in feeds}
    logger.info(
        "Loaded %d approved official sources across %d domains from %s.",
        len(feeds),
        len(approved_domains),
        APPROVED_SOURCES_PATH.name,
    )

    # 2. Load & preserve non-expired whitelisted articles (last 3 days)
    existing_by_url, cached_vi = load_existing_articles(now_utc, approved_domains)
    existing_keys = set(existing_by_url.keys())

    # 3. Fetch fresh RSS/Atom feeds (up to 15 newest articles per channel)
    logger.info("Fetching %d approved RSS/Atom feeds (up to %d items/feed)...", len(feeds), MAX_ITEMS_PER_FEED)

    all_fresh: list[Article] = []
    failed_feeds: list[tuple[FeedSource, str]] = []

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as executor:
        futures = [executor.submit(fetch_single_feed, feed, now_utc) for feed in feeds]
        for future in futures:
            feed, items, err = future.result()
            if err:
                failed_feeds.append((feed, err))
                logger.warning("FAIL  %-27s (%-10s) -> %s", feed.name, feed.category, err)
            else:
                img_count = sum(1 for a in items if a.image_url)
                today_cnt = sum(1 for a in items if a.published_at.astimezone(VN_TZ).date() == today_vn)
                logger.info(
                    "OK    %-27s (%-10s) -> %2d items (%2d today VN, %2d img)",
                    feed.name,
                    feed.category,
                    len(items),
                    today_cnt,
                    img_count,
                )
                all_fresh.extend(items)

    # 4. Merge old + new and build balanced 200-article rolling pool (today UTC+7 first)
    merged = merge_and_deduplicate(existing_by_url, all_fresh, cached_vi)
    selected = select_balanced_articles(merged, now_utc)

    if len(selected) < MIN_VALID_ARTICLES:
        logger.error(
            "Only %d valid articles in rolling pool (minimum required: %d). "
            "Aborting without overwriting %s.",
            len(selected),
            MIN_VALID_ARTICLES,
            OUTPUT_PATH,
        )
        return 1

    # 5. Translate ONLY articles missing titleVi (15/batch, 0.6s delay)
    reused_vi, newly_translated_vi = translate_titles_batch(selected)

    changed = write_feed_json(selected, now_utc)
    file_size_kb = OUTPUT_PATH.stat().st_size / 1024 if OUTPUT_PATH.exists() else 0.0

    # Summary stats
    kept_from_old = sum(1 for a in selected if a.canonical_key in existing_keys)
    newly_added = len(selected) - kept_from_old
    today_count = sum(1 for a in selected if a.published_at.astimezone(VN_TZ).date() == today_vn)
    yesterday_count = sum(1 for a in selected if a.published_at.astimezone(VN_TZ).date() == yesterday_vn)
    older_count = len(selected) - today_count - yesterday_count
    cat_counts = Counter(a.category for a in selected)
    cat_today_counts = Counter(
        a.category for a in selected if a.published_at.astimezone(VN_TZ).date() == today_vn
    )
    cefr_counts = Counter(a.cefr_level for a in selected)
    with_images = sum(1 for a in selected if a.image_url)
    with_vi = sum(1 for a in selected if a.title_vi)

    logger.info("=== 200-ARTICLE ROLLING POOL SUMMARY ===")
    logger.info("Total articles: %d (file updated: %s)", len(selected), changed)
    logger.info(
        "Vietnam date (%s UTC+7): today=%d, yesterday=%d, older=%d",
        today_vn.isoformat(),
        today_count,
        yesterday_count,
        older_count,
    )
    logger.info(
        "Pool composition: %d retained from existing file, %d newly added",
        kept_from_old,
        newly_added,
    )
    logger.info(
        "Translation stats: %d reused from cache, %d newly translated via GTX",
        reused_vi,
        newly_translated_vi,
    )
    logger.info(
        "By category: %s",
        ", ".join(
            f"{c}={cat_counts.get(c, 0)} (today:{cat_today_counts.get(c, 0)})"
            for c in CATEGORIES
        ),
    )
    logger.info(
        "By CEFR: %s",
        ", ".join(f"{lvl}={cefr_counts.get(lvl, 0)}" for lvl in ("A2", "B1", "B2", "C1")),
    )
    logger.info(
        "Cover images: %d/%d (%.1f%%)",
        with_images,
        len(selected),
        100.0 * with_images / len(selected),
    )
    logger.info(
        "Vietnamese titles: %d/%d (%.1f%%)",
        with_vi,
        len(selected),
        100.0 * with_vi / len(selected),
    )
    logger.info("Output file size: %.2f KB (%s)", file_size_kb, OUTPUT_PATH)
    if failed_feeds:
        logger.warning(
            "Failed feeds (%d): %s",
            len(failed_feeds),
            ", ".join(f"{f.name} ({f.url})" for f, _ in failed_feeds),
        )

    return 0


if __name__ == "__main__":
    sys.exit(main())
