"""
--- yaml
id: Λ45
title: job_hunt_engine
file_name: job_hunt.py
file_location: ~/anomalon/anomalon_kernel/application/engines/
status: Kinetic
invariance_level: Tier 2
logic_system: Forensic Audit
substrate: Python
---
"""

from __future__ import annotations

import re
from dataclasses import replace

from anomalon_kernel.domain.job import EpistemicMetrics, JobPosting
from anomalon_kernel.domain.primitives.result import Result, Success


class JobHuntEngine:
    """
    The Bullshit Detector (Lambda 45).
    Orchestrates the Monkey's Triple-Variant Audit on Job Postings.
    """

    async def audit_posting(self, posting: JobPosting) -> Result[JobPosting, str]:
        """
        Run the Hamiltonian Squeeze on a job posting.
        Updates metrics based on Forensic, Metabolic, and Ghost analysis.
        """

        # 1. Variant A (L-Forensic): Adjective vs Constraint Ratio
        forensic_score, constraints, adjectives = self._analyze_forensic(posting.cleaned_text)

        # 2. Variant B (L-Metabolic): Yield / Work (Pseudo-heuristic for now)
        # In a real impl, this would query a Salary Oracle.
        metabolic_score = 1.0 # Default stable

        # 3. Variant C (L-Ghost): Synchronous Masquerade
        # Requires history context, mocking for single-pass
        is_ghost = self._analyze_ghost(posting)

        # Synthesize Metrics
        # Bullshit Score is heavily weighted by the Forensic Adjective Ratio
        bullshit_score = min(1.0, forensic_score * 0.5)

        # Magic Gap: The distance between "What is claimed" and "What is required"
        magic_gap = forensic_score

        updated_metrics = EpistemicMetrics(
            bullshit_score=bullshit_score,
            magic_gap=magic_gap,
            is_stable=(bullshit_score < 0.5 and not is_ghost),
            ai_generated_prob=0.0 # Placeholder for discrimination model
        )

        # Return new Immutable JobPosting with updated metrics
        final_posting = replace(posting,
                                metrics=updated_metrics,
                                is_ghost=is_ghost,
                                constraints=constraints,
                                signifiers=adjectives)

        return Success(final_posting)

    def _analyze_forensic(self, text: str) -> tuple[float, list[str], list[str]]:
        """
        Variant A: The Linguistic Forensic.
        Metric: |Adjectives| / |Executable_Requirements|
        """
        # Simple heuristics for "Vibe" vs "Constraint"
        # In production, use NLP/LLM for accurate tagging.

        # "Vibe" words
        vibe_pattern = r"\b(rockstar|ninja|disruptive|passionate|fast-paced|family|visionary|guru|wizard)\b"
        adjectives = re.findall(vibe_pattern, text, re.IGNORECASE)

        # "Constraint" words (Technologies, Years, Hard Skills)
        constraint_pattern = r"\b(rust|python|c\+\+|aws|k8s|sql|postgres|years?|experience|degree|bs|ms|phd)\b"
        constraints = re.findall(constraint_pattern, text, re.IGNORECASE)

        count_adj = len(adjectives)
        count_const = len(constraints)

        # Avoid division by zero
        if count_const == 0:
            return 1.0, constraints, adjectives # Total Bullshit (Pure Vibe)

        ratio = count_adj / count_const
        return ratio, constraints, adjectives

    def _analyze_ghost(self, posting: JobPosting) -> bool:
        """
        Variant C: The Provenance Ghost.
        Checks for "Unmarked State" persistence.
        """
        # Placeholder: If last verified is None, assume it's fresh (not ghost)
        # Real logic would check DB for "Same posting ID active for > 60 days"
        return False

