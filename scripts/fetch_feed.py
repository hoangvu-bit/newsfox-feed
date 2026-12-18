#!/usr/bin/env python3
"""Static RSS news feed aggregator for NEWSFOX bilingual reading app.

Fetches metadata and short RSS summaries only (never full article text,
hasFullText=false), filters low-quality/media-only links, extracts clean
cover images, balances across 5 categories, batch-translates English titles
to Vietnamese via Google Translate GTX, and writes docs/latest_feed.json.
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
OUTPUT_PATH = ROOT_DIR / "docs" / "latest_feed.json"

SCHEMA_VERSION = 1
MAX_ARTICLES = 50
MIN_VALID_ARTICLES = 10
TRANSLATE_BATCH_SIZE = 15
REQUEST_TIMEOUT = 15
MAX_SUMMARY_LENGTH = 340
MAX_PER_SOURCE_IN_CATEGORY = 4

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
    category: str
    cefr_level: str


FEEDS: list[FeedSource] = [
    # Technology
    FeedSource(
        name="TechCrunch",
        url="https://techcrunch.com/feed/",
        category="Technology",
        cefr_level="B2",
    ),
    FeedSource(
        name="BBC Technology",
        url="https://feeds.bbci.co.uk/news/technology/rss.xml",
        category="Technology",
        cefr_level="B1",
    ),
    FeedSource(
        name="NPR Technology",
        url="https://feeds.npr.org/1019/rss.xml",
        category="Technology",
        cefr_level="B2",
    ),
    # Science
    FeedSource(
        name="BBC Science",
        url="https://feeds.bbci.co.uk/news/science_and_environment/rss.xml",
        category="Science",
        cefr_level="B1",
    ),
    FeedSource(
        name="NPR Science",
        url="https://feeds.npr.org/1007/rss.xml",
        category="Science",
        cefr_level="B2",
    ),
    FeedSource(
        name="The Conversation",
        url="https://theconversation.com/global/articles.atom",
        category="Science",
        cefr_level="C1",
    ),
    # World
    FeedSource(
        name="BBC World",
        url="https://feeds.bbci.co.uk/news/world/rss.xml",
        category="World",
        cefr_level="B1",
    ),
    FeedSource(
        name="NPR World",
        url="https://feeds.npr.org/1004/rss.xml",
        category="World",
        cefr_level="B2",
    ),
    FeedSource(
        name="VnExpress International",
        url="https://e.vnexpress.net/rss/news.rss",
        category="World",
        cefr_level="B1",
    ),
    FeedSource(
        name="BBC Newsround",
        url="https://feeds.bbci.co.uk/newsround/rss.xml",
        category="World",
        cefr_level="A2",
    ),
    # Business
    FeedSource(
        name="BBC Business",
        url="https://feeds.bbci.co.uk/news/business/rss.xml",
        category="Business",
        cefr_level="B2",
    ),
    FeedSource(
        name="NPR Business",
        url="https://feeds.npr.org/1006/rss.xml",
        category="Business",
        cefr_level="B2",
    ),
    FeedSource(
        name="The Guardian Business",
        url="https://www.theguardian.com/uk/business/rss",
        category="Business",
        cefr_level="C1",
    ),
    # Lifestyle
    FeedSource(
        name="VnExpress International",
        url="https://e.vnexpress.net/rss/life.rss",
        category="Lifestyle",
        cefr_level="A2",
    ),
    FeedSource(
        name="The Guardian Life & Style",
        url="https://www.theguardian.com/lifeandstyle/rss",
        category="Lifestyle",
        cefr_level="B2",
    ),
    FeedSource(
        name="NPR Health & Life",
        url="https://feeds.npr.org/1128/rss.xml",
        category="Lifestyle",
        cefr_level="B1",
    ),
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
            "category": self.category,
            "cefrLevel": self.cefr_level,
            "originalLanguage": "en",
            "publishedAt": self.published_at.astimezone(timezone.utc).strftime(
                "%Y-%m-%dT%H:%M:%SZ"
            ),
            "hasFullText": False,
        }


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
    canonical_key = f"{dedup_host}{dedup_path}?{dedup_query}" if dedup_query else f"{dedup_host}{dedup_path}"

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
    soup = BeautifulSoup(raw_html, "html.parser")
    for tag in soup(["script", "style", "figcaption"]):
        tag.decompose()
    text = soup.get_text(" ", strip=True)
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
    """Download and parse one RSS/Atom source, returning (feed, articles, error)."""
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
                category=feed.category,
                cefr_level=feed.cefr_level,
                published_at=published_at,
            )
        )

    return feed, articles, None


def deduplicate_articles(raw_articles: list[Article]) -> list[Article]:
    """Deduplicate by canonical URL and normalized title, keeping best record."""
    by_url: dict[str, Article] = {}
    for art in raw_articles:
        existing = by_url.get(art.canonical_key)
        if existing is None:
            by_url[art.canonical_key] = art
        else:
            existing_score = (1 if existing.image_url else 0, existing.published_at)
            new_score = (1 if art.image_url else 0, art.published_at)
            if new_score > existing_score:
                by_url[art.canonical_key] = art

    seen_titles: set[str] = set()
    unique: list[Article] = []
    candidates = sorted(
        by_url.values(),
        key=lambda a: (1 if a.image_url else 0, a.published_at),
        reverse=True,
    )
    for art in candidates:
        title_key = re.sub(r"[^a-z0-9]+", " ", art.title.lower()).strip()
        if title_key in seen_titles:
            continue
        seen_titles.add(title_key)
        unique.append(art)

    return unique


def select_balanced_articles(articles: list[Article]) -> list[Article]:
    """Within each category prioritize cover image + recency (with source variety),
    then round-robin across all 5 categories up to MAX_ARTICLES,
    and finally sort by publishedAt descending.
    """
    by_category: dict[str, list[Article]] = defaultdict(list)
    for art in articles:
        if art.category in CATEGORIES:
            by_category[art.category].append(art)

    ordered_queues: dict[str, list[Article]] = {}
    for cat in CATEGORIES:
        cat_items = sorted(
            by_category.get(cat, []),
            key=lambda a: (1 if a.image_url else 0, a.published_at),
            reverse=True,
        )
        primary_img: list[Article] = []
        overflow_img: list[Article] = []
        primary_no_img: list[Article] = []
        overflow_no_img: list[Article] = []
        source_counts: Counter[str] = Counter()
        for art in cat_items:
            within_cap = source_counts[art.source] < MAX_PER_SOURCE_IN_CATEGORY
            if within_cap:
                source_counts[art.source] += 1
            if art.image_url:
                (primary_img if within_cap else overflow_img).append(art)
            else:
                (primary_no_img if within_cap else overflow_no_img).append(art)
        ordered_queues[cat] = (
            primary_img + overflow_img + primary_no_img + overflow_no_img
        )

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

    selected.sort(key=lambda a: a.published_at, reverse=True)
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


def translate_titles_batch(articles: list[Article]) -> None:
    """Batch-translate titles (en -> vi) in chunks of 15 via Google Translate GTX.
    Fault-tolerant: leaves titleVi as '' on error without crashing.
    """
    session = requests.Session()
    session.headers.update({"User-Agent": USER_AGENT})
    try:
        for start in range(0, len(articles), TRANSLATE_BATCH_SIZE):
            batch = articles[start : start + TRANSLATE_BATCH_SIZE]
            sanitized = [re.sub(r"[\r\n]+", " ", art.title).strip() for art in batch]
            joined = "\n".join(sanitized)

            try:
                translated_blob = _gtx_translate(session, joined)
                lines = [line.strip() for line in translated_blob.split("\n")]
                if len(lines) == len(batch):
                    for art, vi in zip(batch, lines):
                        art.title_vi = vi
                else:
                    logger.warning(
                        "Batch %d line-count mismatch (%d != %d); falling back per-item",
                        start // TRANSLATE_BATCH_SIZE + 1,
                        len(lines),
                        len(batch),
                    )
                    for art, src_title in zip(batch, sanitized):
                        try:
                            art.title_vi = _gtx_translate(session, src_title).strip()
                        except Exception as item_exc:
                            logger.warning("Single translation failed: %s", item_exc)
                            art.title_vi = ""
                        time.sleep(0.15)
            except Exception as exc:
                logger.warning(
                    "Batch %d translation failed (keeping empty titleVi): %s",
                    start // TRANSLATE_BATCH_SIZE + 1,
                    exc,
                )
                for art in batch:
                    art.title_vi = ""

            if start + TRANSLATE_BATCH_SIZE < len(articles):
                time.sleep(0.3)
    finally:
        session.close()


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
    logger.info("Fetching %d RSS/Atom feeds...", len(FEEDS))

    all_raw: list[Article] = []
    failed_feeds: list[tuple[FeedSource, str]] = []

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as executor:
        futures = [executor.submit(fetch_single_feed, feed, now_utc) for feed in FEEDS]
        for future in concurrent.futures.as_completed(futures):
            feed, items, err = future.result()
            if err:
                failed_feeds.append((feed, err))
                logger.warning("FAIL  %-26s (%-10s) -> %s", feed.name, feed.category, err)
            else:
                img_count = sum(1 for a in items if a.image_url)
                logger.info(
                    "OK    %-26s (%-10s) -> %2d valid articles (%2d with image)",
                    feed.name,
                    feed.category,
                    len(items),
                    img_count,
                )
                all_raw.extend(items)

    deduped = deduplicate_articles(all_raw)
    selected = select_balanced_articles(deduped)

    if len(selected) < MIN_VALID_ARTICLES:
        logger.error(
            "Only %d valid articles collected (minimum required: %d). "
            "Aborting without overwriting %s.",
            len(selected),
            MIN_VALID_ARTICLES,
            OUTPUT_PATH,
        )
        return 1

    logger.info(
        "Translating %d article titles in batches of %d...",
        len(selected),
        TRANSLATE_BATCH_SIZE,
    )
    translate_titles_batch(selected)

    changed = write_feed_json(selected, now_utc)

    # Summary stats
    cat_counts = Counter(a.category for a in selected)
    cefr_counts = Counter(a.cefr_level for a in selected)
    with_images = sum(1 for a in selected if a.image_url)
    with_vi = sum(1 for a in selected if a.title_vi)

    logger.info("=== FEED SUMMARY ===")
    logger.info("Total articles: %d (file updated: %s)", len(selected), changed)
    logger.info(
        "By category: %s",
        ", ".join(f"{c}={cat_counts.get(c, 0)}" for c in CATEGORIES),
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
    if failed_feeds:
        logger.warning(
            "Failed feeds (%d): %s",
            len(failed_feeds),
            ", ".join(f"{f.name} ({f.url})" for f, _ in failed_feeds),
        )

    return 0


if __name__ == "__main__":
    sys.exit(main())
