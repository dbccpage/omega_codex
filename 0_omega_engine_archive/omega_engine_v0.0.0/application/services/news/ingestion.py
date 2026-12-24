"""
--- yaml
title: ingestion
file_name: ingestion.py
file_location: ~/anomalon/anomalon_kernel/application/services/news/ingestion.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""News ingestion orchestrator.

Coordinates RSS feed parsing and database storage for news documents.
Handles deduplication via content_hash.

Usage:
    python -m backend.news.ingestion [--dry-run] [--source CODE]
"""

import argparse
import logging
import sys
from typing import Optional
from uuid import UUID, uuid4

import psycopg

from anomalon_kernel.application.services.news.rss_parser import ParsedDocument, parse_feed
from anomalon_kernel.infrastructure.settings import get_settings

log = logging.getLogger(__name__)

# Configure logging for CLI use
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
)


class NewsIngestionResult:
    """Result of an ingestion run."""

    def __init__(self, source_code: str):
        self.source_code = source_code
        self.fetched = 0
        self.inserted = 0
        self.duplicates = 0
        self.errors = 0
        self.error_messages: list[str] = []

    def __str__(self) -> str:
        return (
            f"{self.source_code}: {self.inserted} inserted, "
            f"{self.duplicates} duplicates, {self.errors} errors "
            f"(fetched {self.fetched})"
        )


def get_active_sources(conn: psycopg.Connection) -> list[dict]:
    """Get list of active sources with feed URLs.

    Args:
        conn: Database connection

    Returns:
        List of source dicts with source_id, code, name, feed_url
    """
    with conn.cursor() as cur:
        cur.execute(
            """
            SELECT source_id, code, name, feed_url, language
            FROM news.sources
            WHERE is_active = true AND feed_url IS NOT NULL
            ORDER BY tier, name
            """
        )
        rows = cur.fetchall()

    return [
        {
            "source_id": row[0],
            "code": row[1],
            "name": row[2],
            "feed_url": row[3],
            "language": row[4],
        }
        for row in rows
    ]


def check_duplicate(conn: psycopg.Connection, content_hash: str) -> bool:
    """Check if document with given hash already exists.

    Args:
        conn: Database connection
        content_hash: SHA-256 hash of document content

    Returns:
        True if duplicate exists
    """
    with conn.cursor() as cur:
        cur.execute(
            "SELECT 1 FROM news.documents WHERE content_hash = %s LIMIT 1",
            (content_hash,),
        )
        return cur.fetchone() is not None


def insert_document(
    conn: psycopg.Connection,
    source_id: UUID,
    doc: ParsedDocument,
) -> bool:
    """Insert document into database.

    Args:
        conn: Database connection
        source_id: Source UUID
        doc: Parsed document

    Returns:
        True if inserted, False if duplicate
    """
    if check_duplicate(conn, doc.content_hash):
        return False

    with conn.cursor() as cur:
        cur.execute(
            """
            INSERT INTO news.documents (
                document_id, source_id, title, content, summary, url,
                content_hash, language, authors, tags, published_at
            ) VALUES (
                %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s
            )
            """,
            (
                uuid4(),
                source_id,
                doc.title,
                doc.content,
                doc.summary,
                doc.url,
                doc.content_hash,
                doc.language,
                doc.authors,
                doc.tags,
                doc.published_at,
            ),
        )

    return True


def update_source_stats(
    conn: psycopg.Connection,
    source_id: UUID,
    inserted_count: int,
) -> None:
    """Update source statistics after ingestion.

    Args:
        conn: Database connection
        source_id: Source UUID
        inserted_count: Number of documents inserted
    """
    with conn.cursor() as cur:
        cur.execute(
            """
            UPDATE news.sources
            SET total_documents = total_documents + %s,
                last_ingested_at = NOW(),
                updated_at = NOW()
            WHERE source_id = %s
            """,
            (inserted_count, source_id),
        )


def ingest_source(
    conn: psycopg.Connection,
    source: dict,
    dry_run: bool = False,
) -> NewsIngestionResult:
    """Ingest documents from a single source.

    Args:
        conn: Database connection
        source: Source dict with source_id, code, name, feed_url
        dry_run: If True, don't actually insert

    Returns:
        NewsIngestionResult
    """
    result = NewsIngestionResult(source["code"])
    source_id = source["source_id"]
    feed_url = source["feed_url"]

    log.info(f"Ingesting {source['name']} ({source['code']}) from {feed_url}")

    try:
        _, documents = parse_feed(feed_url)
        result.fetched = len(documents)

        for doc in documents:
            # Override language with source's configured language
            doc.language = source.get("language", "en")

            if dry_run:
                if check_duplicate(conn, doc.content_hash):
                    result.duplicates += 1
                    log.debug(f"[DRY RUN] Duplicate: {doc.title[:50]}...")
                else:
                    result.inserted += 1
                    log.debug(f"[DRY RUN] Would insert: {doc.title[:50]}...")
            else:
                try:
                    if insert_document(conn, source_id, doc):
                        result.inserted += 1
                        log.debug(f"Inserted: {doc.title[:50]}...")
                    else:
                        result.duplicates += 1
                        log.debug(f"Duplicate: {doc.title[:50]}...")
                except Exception as e:
                    result.errors += 1
                    result.error_messages.append(f"{doc.url}: {e}")
                    log.error(f"Error inserting {doc.url}: {e}")

        if not dry_run and result.inserted > 0:
            update_source_stats(conn, source_id, result.inserted)

    except Exception as e:
        result.errors += 1
        result.error_messages.append(str(e))
        log.error(f"Error parsing feed {feed_url}: {e}")

    return result


def run_ingestion(
    source_code: Optional[str] = None,
    dry_run: bool = False,
) -> list[NewsIngestionResult]:
    """Run ingestion for all active sources or a specific source.

    Args:
        source_code: Optional source code to filter (e.g., 'reuters')
        dry_run: If True, don't actually insert

    Returns:
        List of NewsIngestionResult
    """
    settings = get_settings()
    conn = psycopg.connect(settings.news_database_url.replace("+psycopg", ""))

    try:
        sources = get_active_sources(conn)

        if source_code:
            sources = [s for s in sources if s["code"] == source_code]
            if not sources:
                log.warning(f"Source '{source_code}' not found or inactive")
                return []

        log.info(f"Starting ingestion for {len(sources)} sources (dry_run={dry_run})")

        results = []
        for source in sources:
            result = ingest_source(conn, source, dry_run=dry_run)
            results.append(result)
            log.info(str(result))

        if not dry_run:
            conn.commit()

        return results

    finally:
        conn.close()


def main():
    """CLI entry point."""
    parser = argparse.ArgumentParser(description="News ingestion CLI")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Show what would be done without inserting",
    )
    parser.add_argument(
        "--source",
        type=str,
        help="Source code to ingest (e.g., 'reuters', 'bbc')",
    )
    parser.add_argument(
        "--verbose",
        "-v",
        action="store_true",
        help="Enable debug logging",
    )

    args = parser.parse_args()

    if args.verbose:
        logging.getLogger().setLevel(logging.DEBUG)

    if args.dry_run:
        print("DRY RUN - No changes will be made\n")

    results = run_ingestion(source_code=args.source, dry_run=args.dry_run)

    # Summary
    print("\n" + "=" * 50)
    print("INGESTION SUMMARY")
    print("=" * 50)

    total_fetched = sum(r.fetched for r in results)
    total_inserted = sum(r.inserted for r in results)
    total_duplicates = sum(r.duplicates for r in results)
    total_errors = sum(r.errors for r in results)

    for result in results:
        print(f"  {result}")

    print("-" * 50)
    print(f"Total: {total_inserted} inserted, {total_duplicates} duplicates, {total_errors} errors")
    print(f"Fetched {total_fetched} entries from {len(results)} sources")

    if total_errors > 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
