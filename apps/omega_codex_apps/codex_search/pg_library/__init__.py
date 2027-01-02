"""PostgreSQL 19 + pgvector 0.8.7 Pattern-2 literature search & ingestion package."""

from __future__ import annotations

from .ingest import (
    apply_library_schema,
    backfill_embeddings,
    build_binary_hnsw_index,
    chunk_text_words,
    classify_source_bytes,
    extract_clean_text,
    get_library_stats,
    ingest_directory,
    normalize_pg_uri,
    search_chunks,
)

__all__ = [
    "apply_library_schema",
    "backfill_embeddings",
    "build_binary_hnsw_index",
    "chunk_text_words",
    "classify_source_bytes",
    "extract_clean_text",
    "get_library_stats",
    "ingest_directory",
    "normalize_pg_uri",
    "search_chunks",
]
