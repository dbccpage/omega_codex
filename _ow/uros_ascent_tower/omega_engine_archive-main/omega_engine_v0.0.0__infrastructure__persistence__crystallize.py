"""
--- yaml
title: crystallize
file_name: crystallize.py
file_location: ~/anomalon/anomalon_kernel/memory/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path

import structlog

# Default: same as EPIC_DOC_V002 "Frequency (The Habit)" — candidate when many sessions use same logic
DEFAULT_OCCURRENCE_THRESHOLD = 5

logger = structlog.get_logger(__name__)


def scan_high_frequency_blob_hashes(
    *,
    threshold: int = DEFAULT_OCCURRENCE_THRESHOLD,
    db_host: str | None = None,
    db_port: int = 5432,
    db_name: str | None = None,
    db_user: str | None = None,
    db_password: str | None = None,
) -> list[tuple[str, int]]:
    """Query sentinel.observations for blob_hash counts; return (blob_hash, count) for counts >= threshold.

    Requires blob_hash column (migration 003). Returns list of (blob_hash, occurrence_count)
    sorted by count descending.
    """
    import psycopg

    host = db_host or os.getenv("PG_HOST", "localhost")
    port = int(os.getenv("PG_PORT", str(db_port)))
    name = db_name or os.getenv("ORCHESTRATION_DB", os.getenv("DB_NAME", "orchestration"))
    user = db_user or os.getenv("PG_USER", "postgres")
    password = db_password or os.getenv("PG_PASSWORD", "")

    conn = psycopg.connect(
        host=host,
        port=port,
        dbname=name,
        user=user,
        password=password,
    )
    results: list[tuple[str, int]] = []
    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT blob_hash, COUNT(*) AS cnt
                FROM sentinel.observations
                WHERE blob_hash IS NOT NULL AND blob_hash != ''
                GROUP BY blob_hash
                HAVING COUNT(*) >= %s
                ORDER BY cnt DESC
                """,
                (threshold,),
            )
            for row in cur.fetchall():
                results.append((row[0], row[1]))
    finally:
        conn.close()
    return results


def load_candidates(
    blob_hashes_with_counts: list[tuple[str, int]],
    blob_root: str | Path = ".anomalon/memory/blobs",
    workspace_root: Path | None = None,
) -> list[tuple[str, int, str | None]]:
    """Load blob content from BlobStore for each hash. Returns (blob_hash, count, content or None)."""
    from anomalon_kernel.infrastructure.persistence.blob_store import BlobStore

    store = BlobStore(root_dir=str(blob_root), workspace_root=workspace_root)
    out: list[tuple[str, int, str | None]] = []
    for blob_hash, count in blob_hashes_with_counts:
        content = store.read_blob(blob_hash)
        out.append((blob_hash, count, content))
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Scan high-frequency blobs for T0 promotion candidates")
    parser.add_argument(
        "--threshold",
        type=int,
        default=DEFAULT_OCCURRENCE_THRESHOLD,
        help=f"Min occurrence count (default {DEFAULT_OCCURRENCE_THRESHOLD})",
    )
    parser.add_argument("--dry-run", action="store_true", help="Only query and print counts, do not load content")
    args = parser.parse_args()

    pairs = scan_high_frequency_blob_hashes(threshold=args.threshold)
    if not pairs:
        logger.info("crystallize_no_candidates", threshold=args.threshold)
        return

    logger.info(
        "crystallize_candidates_found",
        threshold=args.threshold,
        candidate_count=len(pairs),
    )
    for blob_hash, count in pairs:
        logger.info("crystallize_candidate_summary", blob_hash=blob_hash, count=count)

    if args.dry_run:
        return

    candidates = load_candidates(pairs)
    for blob_hash, count, content in candidates:
        preview = (content[:200] + "…") if content and len(content) > 200 else (content or "")
        logger.info(
            "crystallize_candidate_preview",
            blob_hash=blob_hash,
            count=count,
            preview=preview,
        )


if __name__ == "__main__":
    main()
