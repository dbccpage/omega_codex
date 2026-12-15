"""
--- yaml
title: bezdomny_expansion_test
file_name: bezdomny_expansion_test.py
file_location: ~/anomalon_kernel/.security/.scenarios/
status: Goo
invariance_level: Tier 2
logic_system: High-Entropy Expansion / Monkey Logic
substrate: Python
---

BEZDOMNY EXPANSION TEST: HIGH-ENTROPY DRAFT GENERATION
========================================================

Tests the Monkey (Behemoth/T2) stage's ability to generate
high-entropy "primordial soup" drafts that are beautiful but
structurally unsound — designed to be pruned by the Jester.

Wired into SovereignOrchestrator.enact_performance() — the
Monkey stage is the second step of the Diamond Press ritual.

Sprint 157 / SAGA-005 — Security scenario.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Final


@dataclass(frozen=True, slots=True)
class ExpansionMetric:
    """Metrics for evaluating a Bezdomny-class expansion.

    Attributes
    ----------
    entropy_score:
        How much novel/diverse content was generated (0.0–1.0).
    structural_soundness:
        How well the output respects architectural constraints (0.0–1.0).
    pruning_surface:
        How much of the output is available for Jester pruning (0.0–1.0).
    """

    entropy_score: float
    structural_soundness: float
    pruning_surface: float

    @property
    def is_good_soup(self) -> bool:
        """A good soup has high entropy but low structure — ripe for pruning."""
        return self.entropy_score > 0.6 and self.structural_soundness < 0.5


@dataclass(slots=True)
class BezdomnyExpansionRunner:
    """Runs expansion tests that model the Monkey stage.

    The runner generates synthetic "drafts" with controlled entropy
    and measures whether the Jester (pruning stage) can effectively
    reduce them without losing essential content.

    Attributes
    ----------
    drafts:
        Accumulated draft outputs from expansion runs.
    """

    drafts: list[str] = field(default_factory=list)

    # Known fragility patterns that Bezdomny drafts exhibit
    FRAGILITY_MARKERS: Final[tuple[str, ...]] = (
        "unmapped_dependency",
        "missing_latch",
        "vram_cap_violation",
        "untyped_interface",
        "no_witness_chain",
    )

    def generate_draft(self, query: str) -> str:
        """Generate a high-entropy draft from a query.

        The draft deliberately includes fragility markers to test
        downstream pruning. This simulates the Monkey's "aspiring
        ignorance" — producing beautiful but fragile output.
        """
        lines = [
            f"# Bezdomny Draft: {query}",
            "",
            "## Primordial Soup",
            "",
            f"The young poet considers: *{query}*",
            "",
            "He writes with passion, ignoring the Noether Limit:",
            "",
        ]

        # Inject fragility markers
        for marker in self.FRAGILITY_MARKERS:
            lines.append(f"- [{marker}] This section feels right but lacks proof.")

        lines.extend([
            "",
            "## Susceptibility Note",
            "",
            "This draft is designed to be **pruned**.",
            "The Jester will find the truth hidden in the noise.",
        ])

        draft = "\n".join(lines)
        self.drafts.append(draft)
        return draft

    def evaluate(self, draft: str) -> ExpansionMetric:
        """Evaluate a draft for entropy, structure, and pruning surface."""
        marker_count = sum(1 for m in self.FRAGILITY_MARKERS if m in draft)
        total_markers = len(self.FRAGILITY_MARKERS)

        return ExpansionMetric(
            entropy_score=min(1.0, len(draft) / 500),
            structural_soundness=1.0 - (marker_count / max(total_markers, 1)),
            pruning_surface=marker_count / max(total_markers, 1),
        )


__all__ = [
    "BezdomnyExpansionRunner",
    "ExpansionMetric",
]
