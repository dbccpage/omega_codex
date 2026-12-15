"""
--- yaml
title: pipeline
file_name: pipeline.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/learning/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Graduation Pipeline Processor.

Scans graduation candidates and processes eligible patterns for codification.

Sprint 029 - STORY-029-002: Graduation pipeline processor
"""

import hashlib
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any

import structlog

from anomalon_kernel.application.agents.workflow.learning.config import (
    GraduationThresholds,
    get_config,
)

logger = structlog.get_logger()


@dataclass(frozen=True)
class GraduationCandidate:
    """A pattern candidate for graduation to deterministic execution."""

    pattern_signature: str
    task_type: str
    occurrences: int
    success_rate: float
    avg_tokens_in: int
    avg_tokens_out: int
    avg_duration_ms: int
    estimated_cost_per_exec: float
    last_occurrence: datetime
    sample_inputs: list[dict[str, Any]]
    sample_outputs: list[dict[str, Any]]
    complexity_score: int = 1  # 1-5 scale


@dataclass
class GraduationResult:
    """Result of attempting to graduate a pattern."""

    candidate: GraduationCandidate
    graduated: bool
    reason: str
    handler_code: str | None = None
    test_code: str | None = None
    handler_path: str | None = None


def compute_pattern_signature(
    task_type: str,
    input_schema: dict[str, Any],
    output_schema: dict[str, Any],
) -> str:
    """Compute a stable signature for a task pattern.

    The signature is based on:
    - Task type (e.g., "file_read", "sql_query")
    - Input parameter names and types
    - Output structure

    Args:
        task_type: Type of task
        input_schema: Schema of input parameters
        output_schema: Schema of expected output

    Returns:
        SHA256 hash signature
    """
    # Normalize schemas for consistent hashing
    normalized = {
        "task_type": task_type,
        "inputs": sorted(input_schema.keys()) if input_schema else [],
        "outputs": sorted(output_schema.keys()) if output_schema else [],
    }

    signature_str = f"{task_type}:{normalized['inputs']}:{normalized['outputs']}"
    return hashlib.sha256(signature_str.encode()).hexdigest()[:16]


class GraduationPipeline:
    """Pipeline for processing graduation candidates.

    The pipeline:
    1. Queries candidates from graduation_candidates view
    2. Filters by threshold criteria
    3. Generates handler code for eligible candidates
    4. Optionally commits to registry

    Example:
        pipeline = GraduationPipeline()
        results = await pipeline.process_candidates(candidates)
        for result in results:
            if result.graduated:
                print(f"Graduated: {result.candidate.task_type}")
    """

    def __init__(
        self,
        thresholds: GraduationThresholds | None = None,
        dry_run: bool = True,
    ):
        """Initialize the graduation pipeline.

        Args:
            thresholds: Custom thresholds, or use config defaults
            dry_run: If True, don't actually write handlers
        """
        config = get_config()
        self.thresholds = thresholds or config.graduation
        self.dry_run = dry_run
        self.config = config

    def check_eligibility(self, candidate: GraduationCandidate) -> tuple[bool, str]:
        """Check if a candidate meets graduation thresholds.

        Args:
            candidate: The graduation candidate

        Returns:
            Tuple of (eligible, reason)
        """
        # Check occurrence threshold
        if candidate.occurrences < self.thresholds.min_occurrences:
            return False, (f"Insufficient occurrences: {candidate.occurrences} < {self.thresholds.min_occurrences}")

        # Check success rate
        if candidate.success_rate < self.thresholds.min_success_rate:
            return False, (
                f"Success rate too low: {candidate.success_rate:.2%} < {self.thresholds.min_success_rate:.2%}"
            )

        # Check complexity
        if candidate.complexity_score > self.thresholds.max_complexity_score:
            return False, (
                f"Complexity too high: {candidate.complexity_score} > {self.thresholds.max_complexity_score}"
            )

        # Check cost savings
        if candidate.estimated_cost_per_exec < self.thresholds.min_cost_savings:
            return False, (
                f"Cost savings too low: ${candidate.estimated_cost_per_exec:.4f} < "
                f"${self.thresholds.min_cost_savings:.4f}"
            )

        # Check cooldown period
        hours_since_last = (datetime.now(timezone.utc) - candidate.last_occurrence).total_seconds() / 3600
        if hours_since_last < self.thresholds.cooldown_hours:
            return False, (f"In cooldown: {hours_since_last:.1f}h < {self.thresholds.cooldown_hours}h")

        return True, "All thresholds met"

    async def process_candidates(
        self,
        candidates: list[GraduationCandidate],
    ) -> list[GraduationResult]:
        """Process a list of graduation candidates.

        Args:
            candidates: List of candidates to evaluate

        Returns:
            List of graduation results
        """
        results: list[GraduationResult] = []

        for candidate in candidates:
            eligible, reason = self.check_eligibility(candidate)

            if not eligible:
                results.append(
                    GraduationResult(
                        candidate=candidate,
                        graduated=False,
                        reason=reason,
                    )
                )
                logger.debug(
                    "graduation_candidate_ineligible",
                    pattern=candidate.pattern_signature,
                    task_type=candidate.task_type,
                    reason=reason,
                )
                continue

            # Generate handler code
            try:
                handler_code, test_code = await self._generate_handler(candidate)
                handler_path = None

                if not self.dry_run:
                    handler_path = await self._write_handler(candidate, handler_code)

                results.append(
                    GraduationResult(
                        candidate=candidate,
                        graduated=True,
                        reason="Successfully graduated",
                        handler_code=handler_code,
                        test_code=test_code,
                        handler_path=handler_path,
                    )
                )
                logger.info(
                    "graduation_candidate_graduated",
                    pattern=candidate.pattern_signature,
                    task_type=candidate.task_type,
                    occurrences=candidate.occurrences,
                    cost_savings=candidate.estimated_cost_per_exec,
                )
            except Exception as e:
                results.append(
                    GraduationResult(
                        candidate=candidate,
                        graduated=False,
                        reason=f"Generation failed: {e}",
                    )
                )
                logger.error(
                    "graduation_generation_failed",
                    pattern=candidate.pattern_signature,
                    error=str(e),
                )

        return results

    async def _generate_handler(
        self,
        candidate: GraduationCandidate,
    ) -> tuple[str, str]:
        """Generate handler code for a candidate.

        This is a placeholder that will be implemented in STORY-029-003.

        Args:
            candidate: The graduation candidate

        Returns:
            Tuple of (handler_code, test_code)
        """
        # Import here to avoid circular dependency
        from anomalon_kernel.application.agents.workflow.learning.generator import (
            generate_handler_code,
        )

        return await generate_handler_code(candidate, self.config.code_generation)

    async def _write_handler(
        self,
        candidate: GraduationCandidate,
        handler_code: str,
    ) -> str:
        """Write handler to file system.

        Args:
            candidate: The candidate being graduated
            handler_code: Generated handler code

        Returns:
            Path to written handler
        """
        from pathlib import Path

        output_dir = Path(self.config.code_generation.output_dir)
        output_dir.mkdir(parents=True, exist_ok=True)

        prefix = self.config.code_generation.handler_prefix
        filename = f"{prefix}{candidate.task_type}_{candidate.pattern_signature[:8]}.py"
        handler_path = output_dir / filename

        handler_path.write_text(handler_code, encoding="utf-8")

        logger.info(
            "graduation_handler_written",
            path=str(handler_path),
            pattern=candidate.pattern_signature,
        )

        return str(handler_path)


async def scan_graduation_candidates(
    pool: Any,  # asyncpg.Pool
    limit: int = 100,
) -> list[GraduationCandidate]:
    """Scan database for graduation candidates.

    Queries the graduation_candidates view created in Sprint 028.

    Args:
        pool: Database connection pool
        limit: Maximum candidates to return

    Returns:
        List of graduation candidates
    """
    query = """
        SELECT
            pattern_signature,
            task_type,
            occurrences,
            success_rate,
            avg_tokens_in,
            avg_tokens_out,
            avg_duration_ms,
            estimated_cost_per_exec,
            last_occurrence,
            complexity_score
        FROM agents.graduation_candidates
        WHERE occurrences >= $1
        ORDER BY occurrences DESC, estimated_cost_per_exec DESC
        LIMIT $2
    """

    config = get_config()
    min_occurrences = config.graduation.min_occurrences

    async with pool.acquire() as conn:
        rows = await conn.fetch(query, min_occurrences, limit)

    candidates = []
    for row in rows:
        candidates.append(
            GraduationCandidate(
                pattern_signature=row["pattern_signature"],
                task_type=row["task_type"],
                occurrences=row["occurrences"],
                success_rate=row["success_rate"],
                avg_tokens_in=row["avg_tokens_in"],
                avg_tokens_out=row["avg_tokens_out"],
                avg_duration_ms=row["avg_duration_ms"],
                estimated_cost_per_exec=row["estimated_cost_per_exec"],
                last_occurrence=row["last_occurrence"],
                complexity_score=row.get("complexity_score", 1),
                sample_inputs=[],  # Would need separate query
                sample_outputs=[],
            )
        )

    return candidates
