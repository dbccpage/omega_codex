"""
--- yaml
title: crystallizer
file_name: crystallizer.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import hashlib
import logging
from dataclasses import dataclass
from datetime import datetime
from typing import Any

logger = logging.getLogger(__name__)

CRYSTALLIZE_THRESHOLD = 5  # Occurrences before a pattern crystallizes


@dataclass
class PatternMatch:
    """A detected resolution pattern."""

    pattern_hash: str
    resolution_text: str
    occurrence_count: int = 1
    first_seen: datetime | None = None
    last_seen: datetime | None = None
    crystallized_at: datetime | None = None

    @property
    def is_crystallized(self) -> bool:
        return self.crystallized_at is not None


class Crystallizer:
    """Scans execution logs for repeated resolution patterns."""

    def __init__(self, threshold: int = CRYSTALLIZE_THRESHOLD) -> None:
        self.threshold = threshold

    @staticmethod
    def hash_resolution(text: str) -> str:
        """SHA-256 hash of normalized resolution text."""
        normalized = " ".join(text.strip().lower().split())
        return hashlib.sha256(normalized.encode("utf-8")).hexdigest()

    def detect_patterns(self, log_entries: list[dict[str, Any]]) -> list[PatternMatch]:
        """Scan log entries for resolution patterns.

        Each log entry should have at minimum a 'resolution_text' key.
        Returns list of PatternMatch with occurrence counts from this batch.
        """
        counts: dict[str, PatternMatch] = {}
        for entry in log_entries:
            resolution = entry.get("resolution_text", "")
            if not resolution or not resolution.strip():
                continue
            h = self.hash_resolution(resolution)
            if h in counts:
                counts[h].occurrence_count += 1
            else:
                counts[h] = PatternMatch(
                    pattern_hash=h,
                    resolution_text=resolution.strip(),
                )
        return list(counts.values())

    def upsert_patterns_sql(self, patterns: list[PatternMatch]) -> list[tuple[str, list[Any]]]:
        """Generate SQL upsert statements for patterns.

        Returns list of (sql, params) tuples.
        Uses ON CONFLICT (pattern_hash) DO UPDATE for idempotent upserts.
        """
        statements: list[tuple[str, list[Any]]] = []
        for p in patterns:
            sql = """
                INSERT INTO sentinel.crystallizer_memory
                    (pattern_hash, resolution_text, occurrence_count, first_seen, last_seen, created_at)
                VALUES (%s, %s, %s, NOW(), NOW(), NOW())
                ON CONFLICT (pattern_hash) DO UPDATE SET
                    occurrence_count = sentinel.crystallizer_memory.occurrence_count + EXCLUDED.occurrence_count,
                    last_seen = NOW()
                RETURNING id, pattern_hash, occurrence_count, crystallized_at
            """
            statements.append((sql, [p.pattern_hash, p.resolution_text, p.occurrence_count]))
        return statements

    def crystallize_sql(self) -> tuple[str, list[Any]]:
        """SQL to mark patterns exceeding threshold as crystallized.

        Returns (sql, params) tuple.
        """
        sql = """
            UPDATE sentinel.crystallizer_memory
            SET crystallized_at = NOW()
            WHERE occurrence_count >= %s
              AND crystallized_at IS NULL
            RETURNING id, pattern_hash, resolution_text, occurrence_count
        """
        return sql, [self.threshold]

    def get_crystallized_sql(self) -> tuple[str, list[Any]]:
        """SQL to fetch all crystallized patterns.

        Returns (sql, params) tuple.
        """
        sql = """
            SELECT id, pattern_hash, resolution_text, occurrence_count,
                   first_seen, last_seen, crystallized_at
            FROM sentinel.crystallizer_memory
            WHERE crystallized_at IS NOT NULL
            ORDER BY occurrence_count DESC
        """
        return sql, []
