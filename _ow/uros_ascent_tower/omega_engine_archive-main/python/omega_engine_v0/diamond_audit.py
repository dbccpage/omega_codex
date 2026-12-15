"""
--- yaml
title: diamond_audit
file_name: diamond_audit.py
file_location: ~/anomalon/anomalon_kernel/application/services/diamond_audit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Diamond Auditor -- post-Sentinel audit using Symmetry Hunter / ARE agent.

Verifies invariant conservation before commit. Produces a recommendation:
- "commit": quality >= threshold
- "iterate": quality below threshold but iterations remain
- "abort": quality < 0.3

STORY-119-004: Sprint 119 (Layer 11).
"""

from __future__ import annotations

import logging
from typing import Any

from anomalon_kernel.application.services.schemas.symmetry_hunter_schemas import (
    InvariantCheck,
    SymmetryAuditInput,
    SymmetryAuditResult,
)
from anomalon_kernel.application.services.sdlc.shared.phase_executor import PhaseConfig

logger = logging.getLogger(__name__)


class DiamondAuditor:
    """Audits compressed code for invariant conservation via ARE agent."""

    def __init__(
        self,
        invoker: Any,
        quality_threshold: float = 0.8,
    ) -> None:
        self.invoker = invoker
        self.quality_threshold = quality_threshold

    def _build_phase_config(self) -> PhaseConfig:
        """Build PhaseConfig for the ARE agent invocation."""
        return PhaseConfig(
            phase_id="diamond_audit",
            phase_name="audit",
            agent_code="are",
            model_tier=2,
            output_file="",
            description="Symmetry Hunter audit for Diamond Press",
        )

    def _determine_recommendation(
        self,
        quality_score: float,
        iteration: int,
        max_iterations: int,
    ) -> str:
        """Determine recommendation based on quality score and iteration state."""
        if quality_score >= self.quality_threshold:
            return "commit"
        if quality_score < 0.3:
            return "abort"
        if iteration >= max_iterations:
            return "commit"  # Best effort at max iterations
        return "iterate"

    def audit(
        self,
        audit_input: SymmetryAuditInput,
        max_iterations: int = 3,
    ) -> SymmetryAuditResult:
        """Run the symmetry audit on compressed code.

        Args:
            audit_input: The audit input with spec and compressed code.
            max_iterations: Total max iterations for recommendation logic.

        Returns:
            SymmetryAuditResult with quality score and recommendation.
        """
        config = self._build_phase_config()

        previous_output = {
            "original_spec": audit_input.original_spec,
            "compressed_code": audit_input.compressed_code,
            "claims": audit_input.claims,
            "iteration": audit_input.iteration,
        }

        raw_result = self.invoker.invoke_phase(config, previous_output)

        # Parse agent output into typed result
        quality_score = float(raw_result.get("quality_score", 0.0))
        quality_score = max(0.0, min(1.0, quality_score))

        invariants = [
            InvariantCheck(
                invariant_name=inv.get("invariant_name", "unknown"),
                conserved=bool(inv.get("conserved", False)),
                evidence=str(inv.get("evidence", "")),
            )
            for inv in raw_result.get("invariants", [])
        ]

        magic_gaps = [str(g) for g in raw_result.get("magic_gaps", [])]
        anomalies = [str(a) for a in raw_result.get("anomalies", [])]

        recommendation = self._determine_recommendation(quality_score, audit_input.iteration, max_iterations)

        passed = quality_score >= self.quality_threshold

        result = SymmetryAuditResult(
            quality_score=quality_score,
            invariants=invariants,
            magic_gaps=magic_gaps,
            anomalies=anomalies,
            passed=passed,
            recommendation=recommendation,
        )

        logger.info(
            "Diamond audit: score=%.2f passed=%s recommendation=%s",
            quality_score,
            passed,
            recommendation,
        )

        return result
