"""
--- yaml
title: text_processor
file_name: text_processor.py
file_location: ~/anomalon/anomalon_kernel/application/services/text_processor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

TextProcessor — Extracts Canonical Internal Representation (CIR) from raw HTML.

Reads: news.raw_scrapes WHERE status='pending' (FOR UPDATE SKIP LOCKED)
Writes: news.text_blobs (semantic_body, tags, kvp, efficiency_score)
Updates: news.raw_scrapes.status -> 'done' | 'error'

Pivoted to "Topological Truth Engine" (Sprint 203).
"""

from __future__ import annotations

import argparse
import asyncio
import hashlib
import json
import logging
import sys
from typing import Any

from sqlalchemy import text

from anomalon_kernel.domain.primitives.proposition import CanonicalInternalRepresentation
from anomalon_kernel.infrastructure.connections.db_connections import get_database_registry
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput
from anomalon_kernel.infrastructure.settings import get_settings

logger = logging.getLogger(__name__)

EXTRACTION_METHOD = "trafilatura+newspaper4k"
EXTRACTION_VERSION = "v2-CIR"

_trafilatura: Any = None
_newspaper_article: Any = None


def _get_trafilatura() -> Any:
    global _trafilatura
    if _trafilatura is None:
        import trafilatura

        _trafilatura = trafilatura
    return _trafilatura


def _get_newspaper() -> Any:
    global _newspaper_article
    if _newspaper_article is None:
        from newspaper import Article

        _newspaper_article = Article
    return _newspaper_article


def _extract(html: str, url: str) -> CanonicalInternalRepresentation:
    """Lift HTML Fiber (Tier 0) to Canonical Internal Representation (CIR)."""

    # 1. Trafilatura Extraction (Signal)
    traf_text = ""
    try:
        trafilatura = _get_trafilatura()
        traf_text = trafilatura.extract(
            html,
            include_comments=False,
            include_tables=True,
            no_fallback=False,
        ) or ""
    except Exception as e:
        logger.debug("trafilatura extract failed: %s", e)

    # 2. Newspaper Extraction (Metadata + Fallback Signal)
    news_text = ""
    title = ""
    authors = []
    publish_date = None
    tags = {}

    try:
        Article = _get_newspaper()
        article = Article(url=url or "http://scraped.local/article")
        article.download_state = 2
        article.html = html
        article.parse()

        news_text = article.text or ""
        title = article.title or ""
        authors = list(article.authors) if article.authors else []
        if article.publish_date:
            publish_date = article.publish_date

        tags = {
            "keywords": list(article.keywords) if article.keywords else [],
            "top_image": article.top_image or "",
            "meta_description": getattr(article, "meta_description", "") or "",
            "meta_lang": getattr(article, "meta_lang", "") or "",
        }
    except Exception as e:
        logger.debug("newspaper extract failed: %s", e)

    # 3. Consolidate Signal (Prefer Trafilatura for body, Newspaper for metadata)
    semantic_body = traf_text if len(traf_text) > len(news_text) else news_text
    if not semantic_body:
         semantic_body = "(no text extracted)"

    # 4. Calculate Lambda 126 (Representation Index / HTML Efficiency)
    html_len = len(html)
    text_len = len(semantic_body)
    efficiency = round(text_len / html_len, 4) if html_len > 0 else 0.0

    # 5. Construct CIR
    cir = CanonicalInternalRepresentation(
        semantic_body=semantic_body,
        title=title,
        authors=authors,
        publish_date=publish_date,
        source_url=url,
        extraction_method=EXTRACTION_METHOD,
        extraction_version=EXTRACTION_VERSION,
        html_efficiency_score=efficiency,
        original_html_len=html_len,
        extracted_text_len=text_len,
        raw_tags=tags,
        raw_kvp={
            "trafilatura_len": len(traf_text),
            "newspaper_len": len(news_text),
            "original_html_hash": hashlib.md5(html.encode('utf-8')).hexdigest()
        }
    )

    return cir



class TextProcessor(Engine):
    """Extracts CIR from raw HTML fibers.
    
    Reads: news.raw_scrapes WHERE status='pending'
    Writes: news.text_blobs (via CIR serialization)
    """

    name = "text_processor"

    def __init__(
        self,
        worker_id: int = 0,
        poll_interval: float = 1.0,
    ) -> None:
        # Pass None as pool since we use registry
        super().__init__(pool=None, worker_id=worker_id, poll_interval=poll_interval)  # type: ignore
        self.registry = get_database_registry()

    async def _process_job(self) -> bool:
        """Asynchronously process one job using SQLAlchemy."""
        try:
            # We use a single session, but multiple transactions might be needed if we want to release locks.
            # However, AsyncSession with 'async with' auto-closes.
            # To emulate the split transaction behavior:
            
            job_data = None
            
            # Transaction 1: Fetch and Lock
            async with self.registry.get_session("news") as session:
                 async with session.begin():
                    # 1. Fetch Job
                    job_query = text("""
                        WITH job AS (
                            SELECT id, site_scrape_url_id, scraped, url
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
                        RETURNING job.id, job.site_scrape_url_id, job.scraped, job.url
                    """)
                    result = await session.execute(job_query)
                    row = result.mappings().fetchone()
                    
                    if row:
                        job_data = {
                            "id": row.id,
                            "site_scrape_url_id": row.site_scrape_url_id,
                            "scraped": row.scraped,
                            "url": row.url
                        }
            
            if not job_data:
                return False

            job_id = job_data["id"]
            site_scrape_url_id = job_data["site_scrape_url_id"]
            html = job_data["scraped"] or ""
            url = job_data["url"] or ""

            try:
                # LIFT: HTML -> CIR (CPU Bound)
                # Run in thread to avoid blocking event loop
                cir = await asyncio.to_thread(_extract, html, url)

                # CRYSTALLIZE: Store CIR in text_blobs
                # Transaction 2: Insert Result
                async with self.registry.get_session("news") as session:
                     async with session.begin():
                        cir_dump = cir.dict(exclude={'semantic_body'}) 
                        
                        insert_query = text("""
                            INSERT INTO news.text_blobs (
                                site_scrape_url_id, 
                                text1_raw,      
                                text2_html,     
                                text3_dedup,    
                                tags, 
                                kvp, 
                                status, 
                                extraction_method, 
                                extraction_version
                            ) VALUES (:url_id, :t1, :t2, :t3, :tags, :kvp, 'pending', :method, :ver)
                        """)
                        
                        await session.execute(insert_query, {
                            "url_id": site_scrape_url_id,
                            "t1": cir.semantic_body,
                            "t2": "", 
                            "t3": cir.semantic_body,
                            "tags": json.dumps(cir.raw_tags, default=str),
                            "kvp": json.dumps(cir_dump, default=str),
                            "method": EXTRACTION_METHOD,
                            "ver": EXTRACTION_VERSION
                        })

                        # Update raw_scrapes to done
                        await session.execute(
                            text("UPDATE news.raw_scrapes SET status = 'done' WHERE id = :id"),
                            {"id": job_id}
                        )
                return True

            except Exception as e:
                err_msg = str(e)[:1000]
                logger.warning("CIR extraction failed for raw_scrape %s: %s", job_id, e)
                
                # Transaction 3: Error
                async with self.registry.get_session("news") as session:
                    async with session.begin():
                        await session.execute(
                            text("""
                                UPDATE news.raw_scrapes
                                SET status = 'error', error_message = :msg, last_error_at = NOW(), retry_count = retry_count + 1
                                WHERE id = :id
                            """),
                            {"id": job_id, "msg": err_msg}
                        )
                return True

        except Exception as e:
            logger.error(f"Critical DB error in text_processor: {e}")
            return False

    async def run_once(self) -> bool:
        return await self._process_job()

    async def process(self, input: EngineInput) -> EngineOutput:
        had = await self.run_once()
        return EngineOutput(
            request_id=input.request_id,
            result={"processed": had},
            success=True,
        )


def _main() -> None:
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    )
    parser = argparse.ArgumentParser(description="TextProcessor: extract CIR from raw HTML")
    parser.add_argument("--once", action="store_true", help="Run once and exit")
    parser.add_argument("--workers", type=int, default=1, help="Worker ID")
    parser.add_argument("--interval", type=float, default=1.0, help="Poll interval in seconds")
    args = parser.parse_args()

    async def run() -> None:
        engine = TextProcessor(worker_id=args.workers, poll_interval=args.interval)
        try:
            if args.once:
                await engine.run_once()
            else:
                await engine.run_forever()
        except KeyboardInterrupt:
            pass

    asyncio.run(run())
    sys.exit(0)


if __name__ == "__main__":
    _main()
