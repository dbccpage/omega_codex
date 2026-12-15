"""
--- yaml
title: text_extractor_engine
file_name: text_extractor_engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/text_extractor_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Text Extractor Engine - Extracts TEXT1/2/3, TAGS, KVP from raw HTML.

Uses trafilatura (primary) + newspaper4k (fallback) for extraction.
These are mature libraries with F1 scores > 0.94.

Status transitions:
    pending → processing → done | error
"""

import json
import logging
from typing import Any, ClassVar

import asyncpg

from anomalon_kernel.application.services.service_lib.service_base.engine import Engine

logger = logging.getLogger(__name__)

# These are imported lazily to avoid startup cost
_trafilatura = None
_newspaper = None


def get_trafilatura():
    """Lazy import trafilatura."""
    global _trafilatura
    if _trafilatura is None:
        import trafilatura

        _trafilatura = trafilatura
    return _trafilatura


def get_newspaper():
    """Lazy import newspaper4k."""
    global _newspaper
    if _newspaper is None:
        from newspaper import Article

        _newspaper = Article
    return _newspaper


class TextExtractorEngine(Engine):
    """
    Uses trafilatura (primary) + newspaper4k (fallback) for extraction.

    Input: news.raw_scrapes WHERE status='pending'
    Output: news.text_blobs with TEXT1/2/3, TAGS, KVP
    """

    table_name: ClassVar[str] = "news.raw_scrapes"
    id_column: ClassVar[str] = "id"
    status_column: ClassVar[str] = "status"
    pending_status: ClassVar[str] = "pending"
    processing_status: ClassVar[str] = "processing"
    done_status: ClassVar[str] = "done"
    error_status: ClassVar[str] = "error"

    # Extraction settings
    extraction_method: str = "trafilatura+newspaper4k"
    extraction_version: str = "v1"

    def __init__(
        self,
        pool: asyncpg.Pool,
        worker_id: int = 0,
        poll_interval: float = 1.0,
    ):
        """Initialize text extractor engine."""
        super().__init__(pool, worker_id, poll_interval)
        self._text1: str = ""
        self._text2: str = ""
        self._text3: str = ""
        self._tags: dict[str, Any] = {}
        self._kvp: dict[str, Any] = {}
        self._site_scrape_url_id: int | None = None

    async def acquire_query(self) -> str:
        """
        Acquire one pending raw_scrape with FOR UPDATE SKIP LOCKED.

        Returns:
            SQL query string
        """
        return """
            WITH job AS (
                SELECT id, site_scrape_url_id, scraped
                FROM news.raw_scrapes
                WHERE status = 'pending'
                ORDER BY scraped_at
                FOR UPDATE SKIP LOCKED
                LIMIT 1
            )
            UPDATE news.raw_scrapes AS r
            SET status = 'processing'
            FROM job
            WHERE r.id = job.id
            RETURNING job.id, job.site_scrape_url_id, job.scraped
        """

    async def process_job(self, conn: asyncpg.Connection, row: asyncpg.Record) -> None:
        """
        Extract text from raw HTML using trafilatura + newspaper4k.

        Args:
            conn: Database connection
            row: Job row with id, site_scrape_url_id, scraped (HTML)
        """
        html = row["scraped"]
        self._site_scrape_url_id = row["site_scrape_url_id"]

        # Primary: trafilatura (F1: 0.958)
        trafilatura = get_trafilatura()
        text_trafilatura = trafilatura.extract(
            html,
            include_comments=False,
            include_tables=True,
            no_fallback=False,
        )

        # Fallback: newspaper4k for metadata and alternative extraction
        Article = get_newspaper()
        article = Article(url="http://scraped.local/article")
        article.html = html
        article.download_state = 2  # Mark as downloaded
        article.parse()

        # TEXT1: newspaper raw text (includes more noise)
        self._text1 = article.text or ""

        # TEXT2: trafilatura clean text (preferred)
        self._text2 = text_trafilatura or ""

        # TEXT3: deduped/cleaned (trafilatura handles this)
        self._text3 = text_trafilatura or ""

        # TAGS: metadata from newspaper
        self._tags = {
            "title": article.title or "",
            "authors": article.authors or [],
            "top_image": article.top_image or "",
            "movies": article.movies or [],
            "keywords": article.keywords or [],
        }

        # KVP: key-value pairs
        self._kvp = {
            "publish_date": (article.publish_date.isoformat() if article.publish_date else None),
            "meta_description": article.meta_description or "",
            "meta_lang": article.meta_lang or "",
            "source_url": article.source_url or "",
        }

        # Validate we got something
        if not self._text2 and not self._text1:
            raise ValueError("No text extracted from HTML")

    async def mark_success(self, conn: asyncpg.Connection, row: asyncpg.Record) -> None:
        """
        Write text_blob and update raw_scrapes status.

        Args:
            conn: Database connection
            row: Job row
        """
        job_id = row["id"]

        # Insert into text_blobs
        await conn.execute(
            """
            INSERT INTO news.text_blobs (
                site_scrape_url_id,
                text1_raw,
                text2_html,
                text3_dedup,
                tags,
                kvp,
                status,
                extraction_method,
                extraction_version,
                created_at
            ) VALUES ($1, $2, $3, $4, $5::jsonb, $6::jsonb, 'pending', $7, $8, NOW())
            """,
            self._site_scrape_url_id,
            self._text1,
            self._text2,
            self._text3,
            json.dumps(self._tags),
            json.dumps(self._kvp),
            self.extraction_method,
            self.extraction_version,
        )

        # Update raw_scrapes status
        await conn.execute(
            """
            UPDATE news.raw_scrapes
            SET status = 'done'
            WHERE id = $1
            """,
            job_id,
        )
