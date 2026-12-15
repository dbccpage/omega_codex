"""
--- yaml
title: rss_parser
file_name: rss_parser.py
file_location: ~/anomalon/anomalon_kernel/application/services/news/rss_parser.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""RSS feed parser for news ingestion.

Parses RSS/Atom feeds and extracts document metadata
for storage in the news.documents table.
"""

import hashlib
import logging
from dataclasses import dataclass
from datetime import datetime
from typing import Optional

import feedparser
from feedparser import FeedParserDict

log = logging.getLogger(__name__)


@dataclass
class ParsedDocument:
    """Parsed document from RSS feed.

    Represents a single article/entry from a feed,
    ready for database insertion.
    """

    title: str
    url: str
    content_hash: str
    content: Optional[str] = None
    summary: Optional[str] = None
    language: str = "en"
    authors: Optional[list[str]] = None
    tags: Optional[list[str]] = None
    published_at: Optional[datetime] = None


def compute_content_hash(url: str, title: str, content: Optional[str] = None) -> str:
    """Compute SHA-256 hash for content deduplication.

    Args:
        url: Article URL
        title: Article title
        content: Optional full content

    Returns:
        Hex-encoded SHA-256 hash
    """
    # Combine URL + title as primary dedup key
    # Content is optional as many RSS feeds only have summaries
    parts = [url, title]
    if content:
        parts.append(content)

    combined = "|".join(parts)
    return hashlib.sha256(combined.encode("utf-8")).hexdigest()


def parse_feed(feed_url: str) -> tuple[dict, list[ParsedDocument]]:
    """Parse an RSS/Atom feed and extract documents.

    Args:
        feed_url: URL of the RSS/Atom feed

    Returns:
        Tuple of (feed_metadata, list of ParsedDocument)

    Raises:
        ValueError: If feed cannot be parsed
    """
    log.info(f"Parsing feed: {feed_url}")

    parsed: FeedParserDict = feedparser.parse(feed_url)

    # Check for errors
    if parsed.bozo:
        error_msg = str(parsed.bozo_exception) if hasattr(parsed, "bozo_exception") else "Unknown parse error"
        log.warning(f"Feed parse warning for {feed_url}: {error_msg}")

    # Extract feed metadata
    feed_meta = {
        "title": parsed.feed.get("title", ""),
        "link": parsed.feed.get("link", ""),
        "description": parsed.feed.get("description", ""),
        "language": parsed.feed.get("language", "en"),
    }

    documents = []
    for entry in parsed.entries:
        doc = _parse_entry(entry, feed_meta.get("language", "en"))
        if doc:
            documents.append(doc)

    log.info(f"Parsed {len(documents)} entries from {feed_url}")
    return feed_meta, documents


def _parse_entry(entry: FeedParserDict, default_language: str) -> Optional[ParsedDocument]:
    """Parse a single feed entry into a ParsedDocument.

    Args:
        entry: Feed entry from feedparser
        default_language: Default language if not specified in entry

    Returns:
        ParsedDocument or None if entry is invalid
    """
    # Required fields
    title = entry.get("title")
    link = entry.get("link")

    if not title or not link:
        log.debug(f"Skipping entry without title or link: {entry}")
        return None

    # Extract content
    content = None
    if "content" in entry and entry.content:
        # feedparser puts content in entry.content[0].value
        content = entry.content[0].get("value") if entry.content else None

    # Extract summary
    summary = entry.get("summary") or entry.get("description")

    # Extract authors
    authors = []
    if "authors" in entry:
        for author in entry.authors:
            if "name" in author:
                authors.append(author["name"])
    elif "author" in entry:
        authors.append(entry.author)

    # Extract tags/categories
    tags = []
    if "tags" in entry:
        for tag in entry.tags:
            if "term" in tag:
                tags.append(tag["term"])

    # Parse published date
    published_at = None
    if "published_parsed" in entry and entry.published_parsed:
        try:
            published_at = datetime(*entry.published_parsed[:6])
        except (TypeError, ValueError) as e:
            log.debug(f"Could not parse date for {link}: {e}")
    elif "updated_parsed" in entry and entry.updated_parsed:
        try:
            published_at = datetime(*entry.updated_parsed[:6])
        except (TypeError, ValueError) as e:
            log.debug(f"Could not parse update date for {link}: {e}")

    # Compute content hash
    content_hash = compute_content_hash(link, title, content or summary)

    return ParsedDocument(
        title=title,
        url=link,
        content_hash=content_hash,
        content=content,
        summary=summary,
        language=default_language,
        authors=authors if authors else None,
        tags=tags if tags else None,
        published_at=published_at,
    )


def parse_multiple_feeds(feed_urls: list[str]) -> dict[str, list[ParsedDocument]]:
    """Parse multiple feeds and return documents by source.

    Args:
        feed_urls: List of RSS/Atom feed URLs

    Returns:
        Dict mapping feed URL to list of ParsedDocument
    """
    results = {}
    for url in feed_urls:
        try:
            _, documents = parse_feed(url)
            results[url] = documents
        except Exception as e:
            log.error(f"Failed to parse feed {url}: {e}")
            results[url] = []

    return results
