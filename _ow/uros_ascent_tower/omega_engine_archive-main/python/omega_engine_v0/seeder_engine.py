"""
--- yaml
title: seeder_engine
file_name: seeder_engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/seeder_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Seeder Engine - Populates site_scrape_urls from URL sources.

Reads URL markdown files and seeds them into the pipeline.
Resolves source codes to source_ids via news.sources.

This is a "push" engine (not polling-based) - it runs on demand
or on schedule to inject new URLs into the pipeline.
"""

import logging
import re
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar

import asyncpg

logger = logging.getLogger(__name__)


@dataclass
class URLEntry:
    """A single URL entry with its source code."""

    code: str
    url: str


class SeederEngine:
    """
    Seeder engine for populating news.site_scrape_urls.

    Unlike other engines, this is not a polling loop.
    It runs on demand to seed URLs from markdown files.
    """

    # Default URL file location
    default_url_file: ClassVar[str] = "anomalon_news/urls/urls.md"

    def __init__(
        self,
        pool: asyncpg.Pool,
        worker_id: int = 0,
    ):
        """
        Initialize seeder engine.

        Args:
            pool: asyncpg connection pool
            worker_id: Worker instance ID
        """
        self.pool = pool
        self.worker_id = worker_id
        self._source_cache: dict[str, int] = {}  # code -> source_id

    async def seed_from_file(self, file_path: str | Path | None = None) -> int:
        """
        Parse URL file and seed into site_scrape_urls.

        Args:
            file_path: Path to URL markdown file (uses default if None)

        Returns:
            Number of URLs seeded (new entries only)
        """
        path = Path(file_path) if file_path else Path(self.default_url_file)

        if not path.exists():
            logger.warning(f"URL file not found: {path}")
            return 0

        content = path.read_text(encoding="utf-8")
        entries = self._parse_url_file(content)

        if not entries:
            logger.info(f"No URLs found in {path}")
            return 0

        logger.info(f"Found {len(entries)} URLs in {path}")

        # Seed URLs
        seeded = 0
        async with self.pool.acquire() as conn:
            for entry in entries:
                try:
                    source_id = await self._resolve_source_id(conn, entry.code)
                    if source_id is None:
                        logger.warning(f"Unknown source code '{entry.code}', skipping URL")
                        continue

                    # UPSERT - insert or skip if exists
                    result = await conn.execute(
                        """
                        INSERT INTO news.site_scrape_urls (
                            source_id, code, url, status, created_at
                        ) VALUES ($1, $2, $3, 'pending', NOW())
                        ON CONFLICT (source_id, url) DO NOTHING
                        """,
                        source_id,
                        entry.code,
                        entry.url,
                    )
                    # Check if row was inserted
                    if result == "INSERT 0 1":
                        seeded += 1
                except Exception as e:
                    logger.error(f"Error seeding URL {entry.url}: {e}")
                    continue

        logger.info(f"Seeded {seeded} new URLs (skipped {len(entries) - seeded} existing)")
        return seeded

    async def seed_urls(self, urls: list[tuple[str, str]]) -> int:
        """
        Seed URLs directly (without file).

        Args:
            urls: List of (code, url) tuples

        Returns:
            Number of URLs seeded
        """
        seeded = 0
        async with self.pool.acquire() as conn:
            for code, url in urls:
                try:
                    source_id = await self._resolve_source_id(conn, code)
                    if source_id is None:
                        logger.warning(f"Unknown source code '{code}'")
                        continue

                    result = await conn.execute(
                        """
                        INSERT INTO news.site_scrape_urls (
                            source_id, code, url, status, created_at
                        ) VALUES ($1, $2, $3, 'pending', NOW())
                        ON CONFLICT (source_id, url) DO NOTHING
                        """,
                        source_id,
                        code,
                        url,
                    )
                    if result == "INSERT 0 1":
                        seeded += 1
                except Exception as e:
                    logger.error(f"Error seeding URL {url}: {e}")

        return seeded

    async def _resolve_source_id(self, conn: asyncpg.Connection, code: str) -> int | None:
        """
        Resolve source code to source_id via news.sources.

        Args:
            conn: Database connection
            code: Source code (e.g., "CNN", "BBC")

        Returns:
            source_id or None if not found
        """
        # Check cache first
        if code in self._source_cache:
            return self._source_cache[code]

        # Query news.sources for source_id lookup
        source_id = await conn.fetchval(
            """
            SELECT source_id FROM news.sources
            WHERE code = $1
            """,
            code,
        )

        if source_id is not None:
            self._source_cache[code] = source_id

        return source_id

    def _parse_url_file(self, content: str) -> list[URLEntry]:
        """
        Parse URL markdown file.

        Expected format:
        ```
        ## CNN
        - https://cnn.com/article1
        - https://cnn.com/article2

        ## BBC
        - https://bbc.com/news/story1
        ```

        Args:
            content: Markdown file content

        Returns:
            List of URLEntry objects
        """
        entries = []
        current_code = None

        # Pattern for headers (## CODE or # CODE)
        header_pattern = re.compile(r"^#{1,3}\s+(\w+)\s*$", re.MULTILINE)

        # Pattern for URLs (bullet points or bare URLs)
        url_pattern = re.compile(r"^\s*[-*]?\s*(https?://[^\s<>\"]+)", re.MULTILINE)

        lines = content.split("\n")

        for line in lines:
            line = line.strip()

            # Check for header
            header_match = header_pattern.match(line)
            if header_match:
                current_code = header_match.group(1).upper()
                continue

            # Check for URL
            url_match = url_pattern.match(line)
            if url_match and current_code:
                url = url_match.group(1).rstrip(".,;:)")
                entries.append(URLEntry(code=current_code, url=url))

        return entries

    async def get_source_stats(self) -> dict[str, dict[str, int]]:
        """
        Get URL counts by source and status.

        Returns:
            Dict of {code: {status: count}}
        """
        async with self.pool.acquire() as conn:
            rows = await conn.fetch(
                """
                SELECT code, status, COUNT(*) as count
                FROM news.site_scrape_urls
                GROUP BY code, status
                ORDER BY code, status
                """
            )

        stats: dict[str, dict[str, int]] = {}
        for row in rows:
            code = row["code"]
            if code not in stats:
                stats[code] = {}
            stats[code][row["status"]] = row["count"]

        return stats

    async def clear_source(self, code: str) -> int:
        """
        Clear all URLs for a source (for reseeding).

        Args:
            code: Source code

        Returns:
            Number of rows deleted
        """
        async with self.pool.acquire() as conn:
            result = await conn.execute(
                """
                DELETE FROM news.site_scrape_urls
                WHERE code = $1
                """,
                code,
            )
            # Parse "DELETE N" result
            match = re.search(r"DELETE (\d+)", result)
            return int(match.group(1)) if match else 0
