"""
--- yaml
title: unified_inversion_latch
file_name: unified_inversion_latch.py
file_location: ~/anomalon/anomalon_kernel/gates/
status: Mature
invariance_level: Tier 1
logic_system: Category Theory (Ends) / Profunctor
substrate: Python
references:
  - Loregian, "Coend Calculus" (2021), Chapters 1-3
  - Anomalon Kernel, SAGA-005 Phase 4 (Sprint 153) — Unified Inversion Latch
---

UNIFIED INVERSION LATCH: END COMPOSITION OF ALL LATCH CHECKS
=============================================================

Composes all latch checks (Jester, Monkey, Cartographer, Header) into
a single End computation over the latch category.

The latch category has four objects:
  - JESTER      (anti-mockery)
  - MONKEY      (chaos invariant / homotopy perturbation)
  - CARTOGRAPHER (map-territory parity)
  - HEADER      (RULE 002 sovereign header compliance)

The profunctor P(latch, latch) maps each latch to its Score (1.0 = pass,
0.0 = violation).  The End is the meet (min) — the unified gate score.

If End < 1.0, at least one latch has violations.  The End value equals
the weakest latch, and the projections identify which latch(es) failed.

INTEGRATION:
  - Used by the Sovereign Inversion CI gate as the single pass/fail signal.
  - TransitionZone files have their scores overridden to 1.0 (suspended).
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Sequence

from anomalon_kernel.domain.invariants.coend_calculus import (
    End,
    FiniteCategory,
    Morphism,
)
from anomalon_kernel.domain.invariants.latch import Score


class LatchKind(Enum):
    """The four latch types in the Sovereign Inversion stack."""

    JESTER = "jester"
    MONKEY = "monkey"
    CARTOGRAPHER = "cartographer"
    HEADER = "header"

@dataclass(frozen=True, slots=True)
class LatchResult:
    """Result of a single latch check on a single file.

    Attributes:
        kind:        Which latch produced this result.
        file_path:   File that was checked.
        passed:      True if no violations.
        violations:  Count of violations (0 if passed).
    """

    kind: LatchKind
    file_path: str
    passed: bool
    violations: int = 0

    @property
    def score(self) -> Score:
        """1.0 if passed, 0.0 if any violations."""
        return Score(1.0) if self.passed else Score(0.0)

@dataclass(frozen=True, slots=True)
class UnifiedLatchReport:
    """Output of the Unified Inversion Latch computation.

    Attributes:
        end_score:       The End (min) over all latch scores. 1.0 = all pass.
        latch_scores:    Per-latch aggregate scores.
        passed:          True if end_score == 1.0 (all latches green).
        failing_latches: Latches with score < 1.0.
    """

    end_score: float
    latch_scores: dict[str, float]
    passed: bool
    failing_latches: tuple[str, ...]

def _build_latch_category() -> FiniteCategory[str]:
    """Build a discrete category over the four latch kinds."""
    objects = frozenset(k.value for k in LatchKind)
    identities = {name: Morphism(source=name, target=name, name=f"id_{name}") for name in objects}
    morphisms = frozenset(identities.values())

    def compose(g: Morphism[str], f: Morphism[str]) -> Morphism[str]:
        if f.target != g.source:
            raise ValueError(f"Cannot compose: {f.target} != {g.source}")
        return identities[f.source]

    return FiniteCategory(
        objects=objects,
        morphisms=morphisms,
        identity=identities,
        compose=compose,
    )

def compute_unified_latch(
    results: Sequence[LatchResult],
    transition_files: frozenset[str] = frozenset(),
) -> UnifiedLatchReport:
    """Compute the Unified Inversion Latch as an End over latch scores.

    Parameters
    ----------
    results:
        Sequence of individual latch results across files.
    transition_files:
        File paths currently in a TransitionZone.  Their violations
        are suspended (score forced to 1.0).

    Returns
    -------
    UnifiedLatchReport with the End score and per-latch breakdown.
    """
    # Aggregate per-latch: score = min over all files for that latch
    latch_scores: dict[str, Score] = {k.value: Score(1.0) for k in LatchKind}

    for r in results:
        effective_score = r.score
        if r.file_path in transition_files:
            effective_score = Score(1.0)  # Suspended during transition

        current = latch_scores[r.kind.value]
        latch_scores[r.kind.value] = current & effective_score  # min

    cat = _build_latch_category()

    end = End(
        category=cat,
        profunctor_values=latch_scores,
        combine=lambda s1, s2: s1 & s2,
    )

    end_value = end.compute()
    scores_dict = {k: v.v for k, v in latch_scores.items()}
    failing = tuple(k for k, v in latch_scores.items() if v.v < 1.0)

    return UnifiedLatchReport(
        end_score=end_value.v,
        latch_scores=scores_dict,
        passed=end_value.v >= 1.0,
        failing_latches=failing,
    )

__all__ = [
    "LatchKind",
    "LatchResult",
    "UnifiedLatchReport",
    "compute_unified_latch",
]
