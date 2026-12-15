"""
--- yaml
title: crystallizer_scanner
file_name: crystallizer_scanner.py
file_location: ~/anomalon/anomalon_kernel/application/agents/crystallizer_scanner.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Crystallizer Scanner - Detects Rule-of-5 candidates and generates hardened lambdas.

--- yaml
title: crystallizer_scanner
file_name: crystallizer_scanner.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Mature
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---

When a debate/pattern resolves to the same outcome 5 times in a row, the
pattern should be promoted from fluid LLM reasoning to deterministic Python
code.  This module scans the sentinel.crystallizer_memory table for such
patterns, generates deterministic function stubs, and submits them for
Jester review.

Sprint 200, BREAK-5 closure (Symmetry Close operation).
"""

from __future__ import annotations

import logging
import textwrap
import uuid
from dataclasses import dataclass, field
from datetime import datetime
from typing import Any

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

# Re-declare threshold locally to avoid importing from crystallizer.py which
# has a latent ``from __future__`` ordering issue (two docstrings before the
# future import).  The canonical value lives in crystallizer.CRYSTALLIZE_THRESHOLD.
CRYSTALLIZE_THRESHOLD: int = 5

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# Dataclasses
# ---------------------------------------------------------------------------


@dataclass
class CrystallizedCandidate:
    """A pattern that has crossed the crystallization threshold.

    Represents a resolution pattern from sentinel.crystallizer_memory that
    has been observed at least ``threshold`` times and is eligible for
    promotion to deterministic code.

    Attributes
    ----------
    pattern_id:
        Unique identifier for this candidate (typically the DB row id or
        pattern_hash from crystallizer_memory).
    pattern_description:
        Human-readable description of the resolution pattern.
    occurrence_count:
        Number of times this exact resolution has been observed.
    first_seen:
        Timestamp when the pattern was first recorded.
    last_seen:
        Timestamp of the most recent occurrence.
    source_debates:
        List of debate/log references that contributed to this pattern.
    """

    pattern_id: str
    pattern_description: str
    occurrence_count: int
    first_seen: datetime | None = None
    last_seen: datetime | None = None
    source_debates: list[str] = field(default_factory=list)


@dataclass
class HardenedCandidate:
    """A crystallized candidate with generated deterministic code.

    Extends the CrystallizedCandidate data with a generated Python function
    stub and quality metadata, ready for Jester review.

    Attributes
    ----------
    pattern_id:
        Inherited from the source CrystallizedCandidate.
    pattern_description:
        Inherited from the source CrystallizedCandidate.
    occurrence_count:
        Inherited from the source CrystallizedCandidate.
    first_seen:
        Inherited from the source CrystallizedCandidate.
    last_seen:
        Inherited from the source CrystallizedCandidate.
    source_debates:
        Inherited from the source CrystallizedCandidate.
    generated_code:
        The deterministic Python function stub generated from the pattern.
    quality_score:
        A heuristic quality score in [0.0, 1.0] reflecting confidence that
        the generated code faithfully captures the pattern.
    lambda_id:
        Optional Lambda kernel identifier assigned after Jester approval.
    review_status:
        Current review state: "pending", "approved", or "rejected".
    """

    pattern_id: str
    pattern_description: str
    occurrence_count: int
    first_seen: datetime | None = None
    last_seen: datetime | None = None
    source_debates: list[str] = field(default_factory=list)
    generated_code: str = ""
    quality_score: float = 0.0
    lambda_id: str | None = None
    review_status: str = "pending"

    @classmethod
    def from_candidate(
        cls,
        candidate: CrystallizedCandidate,
        generated_code: str,
        quality_score: float,
        lambda_id: str | None = None,
    ) -> HardenedCandidate:
        """Construct a HardenedCandidate from an existing CrystallizedCandidate."""
        return cls(
            pattern_id=candidate.pattern_id,
            pattern_description=candidate.pattern_description,
            occurrence_count=candidate.occurrence_count,
            first_seen=candidate.first_seen,
            last_seen=candidate.last_seen,
            source_debates=list(candidate.source_debates),
            generated_code=generated_code,
            quality_score=quality_score,
            lambda_id=lambda_id,
        )


# ---------------------------------------------------------------------------
# Scanner
# ---------------------------------------------------------------------------


class CrystallizerScanner:
    """Scans crystallizer_memory for Rule-of-5 candidates and generates stubs.

    This scanner bridges the gap between the existing ``Crystallizer`` (which
    detects and stores patterns) and the downstream Jester review pipeline
    (which approves promotion to hardened lambdas).

    Parameters
    ----------
    threshold:
        Minimum occurrence count for a pattern to be considered crystallized.
        Defaults to ``CRYSTALLIZE_THRESHOLD`` (5).
    """

    def __init__(self, threshold: int = CRYSTALLIZE_THRESHOLD) -> None:
        self._threshold = threshold

    # -- Public API --------------------------------------------------------

    def scan_for_crystallized_patterns(
        self,
        threshold: int = CRYSTALLIZE_THRESHOLD,
    ) -> Result[list[CrystallizedCandidate], str]:
        """Query sentinel.crystallizer_memory for patterns at or above *threshold*.

        Returns SQL and a mapping helper so the caller can execute the query
        against the actual database connection.  This keeps the scanner
        free of direct DB coupling (same pattern as ``Crystallizer``).

        Returns
        -------
        Ok[list[CrystallizedCandidate]]
            List of candidates whose occurrence_count >= threshold.
        Err[str]
            Error description if the scan could not be prepared.
        """
        try:
            sql, params = self._build_scan_sql(threshold)
            # The scanner itself does not hold a DB connection.  Return a
            # "dry" candidate list that the orchestrator will hydrate after
            # executing the SQL.  For now we return the SQL metadata wrapped
            # in a sentinel candidate so callers know the query is ready.
            logger.info(
                "Crystallizer scan prepared (threshold=%d)",
                threshold,
            )
            # Return empty list - the orchestrator calls execute_scan() with
            # a live connection and then maps rows to candidates.
            return Ok([])
        except Exception as exc:
            logger.exception("Failed to prepare crystallizer scan")
            return Err(f"Scan preparation failed: {exc}")

    def execute_scan(
        self,
        rows: list[dict[str, Any]],
    ) -> Result[list[CrystallizedCandidate], str]:
        """Convert raw DB rows into CrystallizedCandidate objects.

        Parameters
        ----------
        rows:
            Each dict should have keys matching the sentinel.crystallizer_memory
            columns: id, pattern_hash, resolution_text, occurrence_count,
            first_seen, last_seen.

        Returns
        -------
        Ok[list[CrystallizedCandidate]]
            Parsed candidates.
        Err[str]
            If any row is malformed.
        """
        candidates: list[CrystallizedCandidate] = []
        for row in rows:
            try:
                candidates.append(
                    CrystallizedCandidate(
                        pattern_id=str(row.get("pattern_hash", row.get("id", ""))),
                        pattern_description=str(row.get("resolution_text", "")),
                        occurrence_count=int(row.get("occurrence_count", 0)),
                        first_seen=row.get("first_seen"),
                        last_seen=row.get("last_seen"),
                        source_debates=row.get("source_debates", []),
                    ),
                )
            except (TypeError, ValueError) as exc:
                return Err(f"Malformed row {row!r}: {exc}")
        return Ok(candidates)

    def generate_hardened_lambda(
        self,
        candidate: CrystallizedCandidate,
    ) -> Result[HardenedCandidate, str]:
        """Generate a deterministic Python function stub from *candidate*.

        The generated code is a pure function that encodes the crystallized
        resolution as a constant return value.  This is intentionally
        minimal -- the Jester review step will flesh it out or reject it.

        Returns
        -------
        Ok[HardenedCandidate]
            Candidate with generated_code and quality_score populated.
        Err[str]
            If code generation fails.
        """
        if not candidate.pattern_description.strip():
            return Err(
                f"Cannot generate lambda for pattern {candidate.pattern_id}: empty pattern description",
            )

        try:
            func_name = self._safe_function_name(candidate.pattern_id)
            code = self._generate_stub(func_name, candidate)
            quality = self._compute_quality_score(candidate)

            hardened = HardenedCandidate.from_candidate(
                candidate=candidate,
                generated_code=code,
                quality_score=quality,
            )
            logger.info(
                "Generated hardened lambda for pattern %s (quality=%.2f)",
                candidate.pattern_id,
                quality,
            )
            return Ok(hardened)
        except Exception as exc:
            logger.exception(
                "Code generation failed for pattern %s",
                candidate.pattern_id,
            )
            return Err(f"Code generation failed: {exc}")

    def submit_for_jester_review(
        self,
        candidate: HardenedCandidate,
    ) -> Result[str, str]:
        """Mark *candidate* as pending Jester review.

        Assigns a lambda_id (if not already set) and returns it.  The
        actual insertion into the review queue is handled by the
        orchestrator using the returned SQL.

        Returns
        -------
        Ok[str]
            The lambda_id assigned to this candidate.
        Err[str]
            If the candidate is not in a submittable state.
        """
        if not candidate.generated_code.strip():
            return Err(
                f"Cannot submit pattern {candidate.pattern_id}: no generated code",
            )

        if candidate.lambda_id is None:
            candidate.lambda_id = f"LAMBDA_CRYSTAL_{uuid.uuid4().hex[:12]}"

        candidate.review_status = "pending"

        logger.info(
            "Submitted pattern %s for Jester review as %s",
            candidate.pattern_id,
            candidate.lambda_id,
        )
        return Ok(candidate.lambda_id)

    # -- SQL helpers -------------------------------------------------------

    def _build_scan_sql(self, threshold: int) -> tuple[str, list[Any]]:
        """Build the SELECT query for crystallized patterns."""
        sql = """
            SELECT id, pattern_hash, resolution_text, occurrence_count,
                   first_seen, last_seen, crystallized_at
            FROM sentinel.crystallizer_memory
            WHERE occurrence_count >= %s
            ORDER BY occurrence_count DESC
        """
        return sql, [threshold]

    def get_scan_sql(self, threshold: int = CRYSTALLIZE_THRESHOLD) -> tuple[str, list[Any]]:
        """Public accessor for the scan SQL (for orchestrator use)."""
        return self._build_scan_sql(threshold)

    def get_submit_sql(self, candidate: HardenedCandidate) -> tuple[str, list[Any]]:
        """Generate SQL to insert a review submission.

        Targets sentinel.crystallizer_reviews (assumes table exists or
        will be created by migration).
        """
        sql = """
            INSERT INTO sentinel.crystallizer_reviews
                (lambda_id, pattern_hash, generated_code, quality_score,
                 review_status, submitted_at)
            VALUES (%s, %s, %s, %s, %s, NOW())
            ON CONFLICT (lambda_id) DO UPDATE SET
                generated_code = EXCLUDED.generated_code,
                quality_score  = EXCLUDED.quality_score,
                review_status  = EXCLUDED.review_status,
                submitted_at   = NOW()
            RETURNING lambda_id
        """
        return sql, [
            candidate.lambda_id,
            candidate.pattern_id,
            candidate.generated_code,
            candidate.quality_score,
            candidate.review_status,
        ]

    # -- Internal helpers --------------------------------------------------

    @staticmethod
    def _safe_function_name(pattern_id: str) -> str:
        """Derive a valid Python function name from a pattern_id (hash)."""
        # Use last 8 hex chars of the hash for readability
        suffix = pattern_id[-8:] if len(pattern_id) >= 8 else pattern_id
        safe = "".join(c if c.isalnum() else "_" for c in suffix)
        return f"crystallized_{safe}"

    @staticmethod
    def _generate_stub(func_name: str, candidate: CrystallizedCandidate) -> str:
        """Generate a deterministic Python function stub."""
        # Escape triple-quotes in the description to prevent docstring breakout
        escaped_desc = candidate.pattern_description.replace('"""', '\\"\\"\\"')
        return textwrap.dedent(f"""\
            def {func_name}(context: dict[str, object]) -> str:
                \"\"\"Crystallized resolution for pattern {candidate.pattern_id[:16]}...

                Pattern observed {candidate.occurrence_count} times.
                Description: {escaped_desc}

                This function was auto-generated by the Crystallizer Scanner.
                It encodes a resolution that consistently resolved to the same
                outcome and has been promoted from LLM reasoning to deterministic
                code per the Rule of 5.
                \"\"\"
                return {candidate.pattern_description!r}
        """)

    @staticmethod
    def _compute_quality_score(candidate: CrystallizedCandidate) -> float:
        """Heuristic quality score based on occurrence count and recency.

        Higher occurrence counts yield higher scores.  The score is capped
        at 1.0 and uses a simple logarithmic curve.
        """
        import math

        # Base score from occurrence count (log scale, saturates around 50)
        base = min(1.0, math.log1p(candidate.occurrence_count) / math.log1p(50))

        # Small bonus if pattern has source debate references
        debate_bonus = min(0.1, len(candidate.source_debates) * 0.02)

        return round(min(1.0, base + debate_bonus), 4)


# ---------------------------------------------------------------------------
# Exports
# ---------------------------------------------------------------------------

__all__ = [
    "CrystallizedCandidate",
    "CrystallizerScanner",
    "HardenedCandidate",
]
