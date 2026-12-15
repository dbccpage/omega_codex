"""
--- yaml
title: lambda_051_scaffold
file_name: lambda_051_scaffold.py
file_location: anomalon_kernel/domain/pedagogy/
status: Mature
invariance_level: Tier 7
logic_system: Master Pedagogy Kernel (Lambda_scaffold, ZPD)
substrate: Python
---

LAMBDA-51: MASTER PEDAGOGY KERNEL (SCAFFOLD)
=============================================

Four-phase scaffolding (Intuition -> Mechanism -> Operation -> Verification).
Orchestrates Lambda-53 (metaphor), Lambda-61 (concept), Lambda-69 (representation),
Lambda-55 (assessment) via Protocols. Provides core scaffolding logic used by Lambda-137.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import List, Protocol, Sequence

from anomalon_kernel.domain.rules.meta9_rules import Issue

__all__ = [
    "ConceptType",
    "FadingSchedule",
    "ScaffoldObject",
    "ScaffoldPhase",
    "ScaffoldStep",
    "ScaffoldType",
    "ZpdGap",
    "build_scaffold",
    "validate_intuition_has_metaphor",
    "validate_phase_ordering",
    "validate_verification_has_boundaries",
    "validate_zpd_in_range",
]

# ZPD frustration threshold: gap above this is out of range
ZPD_FRUSTRATION_THRESHOLD: float = 1.0


# ---------- Dependency Protocols (Lambda-53, Lambda-61, Lambda-69, Lambda-55) ----------


class MetaphorGenerator(Protocol):
    """Lambda-53: generates physical/geometric analogies for Intuition phase."""

    def generate(self, concept: str, audience: str) -> str: ...


class ConceptClassifier(Protocol):
    """Lambda-61: identifies concept type."""

    def classify(self, concept: str) -> "ConceptType": ...


class RepresentationRenderer(Protocol):
    """Lambda-69: produces notation/diagrams for Operation phase."""

    def render(self, concept: str, concept_type: "ConceptType") -> str: ...


class AssessmentVerifier(Protocol):
    """Lambda-55: defines boundary conditions for Verification phase."""

    def verify_boundaries(self, concept: str) -> tuple[str, ...]: ...


# ---------- Enums and value objects ----------


class ScaffoldPhase(str, Enum):
    """Four-step Bridge algorithm."""

    INTUITION = "intuition"
    MECHANISM = "mechanism"
    OPERATION = "operation"
    VERIFICATION = "verification"


class ScaffoldType(str, Enum):
    """From codex scaffolding taxonomy."""

    PROCEDURAL = "procedural"
    CONCEPTUAL = "conceptual"
    METACOGNITIVE = "metacognitive"
    STRATEGIC = "strategic"


class ConceptType(str, Enum):
    """Lambda-61 classification."""

    COMPOSITIONAL = "compositional"
    ABSTRACT = "abstract"
    PROCEDURAL = "procedural"
    PROTOTYPE = "prototype"


@dataclass(frozen=True)
class ZpdGap:
    """Zone of Proximal Development gap."""

    current_level: float
    target_level: float
    gap_distance: float


@dataclass(frozen=True)
class ScaffoldStep:
    """Single step in the four-phase scaffold."""

    phase: ScaffoldPhase
    content: str
    scaffold_type: ScaffoldType
    dependency_kernel: str


@dataclass(frozen=True)
class FadingSchedule:
    """Gradual release; from codex fading equation."""

    initial_support: float
    mastery_threshold: float
    decay_rate: float


@dataclass(frozen=True)
class ScaffoldObject:
    """Complete scaffold for a target concept."""

    target_concept: str
    steps: tuple[ScaffoldStep, ...]
    zpd_gap: ZpdGap
    fading: FadingSchedule


# ---------- Validators ----------


def validate_phase_ordering(steps: Sequence[ScaffoldStep]) -> List[Issue]:
    """INTUITION must precede MECHANISM must precede OPERATION must precede VERIFICATION."""
    issues: List[Issue] = []
    order = (
        ScaffoldPhase.INTUITION,
        ScaffoldPhase.MECHANISM,
        ScaffoldPhase.OPERATION,
        ScaffoldPhase.VERIFICATION,
    )
    phase_to_index = {phase: idx for idx, phase in enumerate(order)}
    highest_index_seen = -1
    for s in steps:
        idx = phase_to_index.get(s.phase)
        # Skip phases that are not in the canonical order
        if idx is None:
            continue
        if highest_index_seen != -1 and idx < highest_index_seen:
            previous_phase = order[highest_index_seen]
            issues.append(
                Issue(
                    "L051_ORDER",
                    f"Phase {s.phase.value} appears after {previous_phase.value}",
                    subject="scaffold_steps",
                )
            )
        if idx > highest_index_seen:
            highest_index_seen = idx
    return issues


def validate_intuition_has_metaphor(steps: Sequence[ScaffoldStep]) -> List[Issue]:
    """INTUITION phase step must have non-empty content (metaphor present)."""
    issues: List[Issue] = []
    for s in steps:
        if s.phase == ScaffoldPhase.INTUITION and not (s.content or "").strip():
            issues.append(
                Issue(
                    "L051_METAPHOR",
                    "INTUITION phase step must have non-empty content",
                    subject="scaffold_steps",
                )
            )
    return issues


def validate_verification_has_boundaries(steps: Sequence[ScaffoldStep]) -> List[Issue]:
    """VERIFICATION phase must specify at least one boundary condition."""
    issues: List[Issue] = []
    verification_steps = [s for s in steps if s.phase == ScaffoldPhase.VERIFICATION]
    for s in verification_steps:
        if not (s.content or "").strip():
            issues.append(
                Issue(
                    "L051_BOUNDARIES",
                    "VERIFICATION phase must have at least one boundary condition",
                    subject="scaffold_steps",
                )
            )
    if not verification_steps and steps:
        issues.append(
            Issue(
                "L051_BOUNDARIES",
                "Scaffold must include VERIFICATION phase",
                subject="scaffold_steps",
                severity="WARN",
            )
        )
    return issues


def validate_zpd_in_range(gap: ZpdGap) -> List[Issue]:
    """gap_distance must be positive and below frustration threshold."""
    issues: List[Issue] = []
    if gap.gap_distance < 0:
        issues.append(
            Issue(
                "L051_ZPD",
                "ZPD gap_distance must be non-negative",
                subject="zpd_gap",
            )
        )
    if gap.gap_distance > ZPD_FRUSTRATION_THRESHOLD:
        issues.append(
            Issue(
                "L051_ZPD",
                f"ZPD gap {gap.gap_distance} above frustration threshold {ZPD_FRUSTRATION_THRESHOLD}",
                subject="zpd_gap",
                severity="WARN",
            )
        )
    return issues


def validate_scaffold(obj: ScaffoldObject) -> List[Issue]:
    """Run all four Lambda-51 validators."""
    issues: List[Issue] = []
    issues += validate_phase_ordering(obj.steps)
    issues += validate_intuition_has_metaphor(obj.steps)
    issues += validate_verification_has_boundaries(obj.steps)
    issues += validate_zpd_in_range(obj.zpd_gap)
    return issues


# ---------- Builder ----------


def build_scaffold(
    target_concept: str,
    learner_state: float,
    *,
    metaphor_gen: MetaphorGenerator,
    concept_cls: ConceptClassifier,
    repr_renderer: RepresentationRenderer,
    assessment: AssessmentVerifier,
    target_complexity: float = 1.0,
) -> ScaffoldObject:
    """Build ScaffoldObject via four-phase delegation to Lambda-53, 61, 69, 55."""
    gap_distance = max(0.0, target_complexity - learner_state)
    zpd_gap = ZpdGap(
        current_level=learner_state,
        target_level=target_complexity,
        gap_distance=gap_distance,
    )
    concept_type = concept_cls.classify(target_concept)
    intuition_content = metaphor_gen.generate(target_concept, "university")
    mechanism_content = f"Structural components for {target_concept} ({concept_type.value})"
    operation_content = repr_renderer.render(target_concept, concept_type)
    boundaries = assessment.verify_boundaries(target_concept)
    verification_content = "; ".join(boundaries) if boundaries else f"Boundaries for {target_concept}"
    steps = (
        ScaffoldStep(
            phase=ScaffoldPhase.INTUITION,
            content=intuition_content,
            scaffold_type=ScaffoldType.CONCEPTUAL,
            dependency_kernel="Lambda-53",
        ),
        ScaffoldStep(
            phase=ScaffoldPhase.MECHANISM,
            content=mechanism_content,
            scaffold_type=ScaffoldType.CONCEPTUAL,
            dependency_kernel="Lambda-61",
        ),
        ScaffoldStep(
            phase=ScaffoldPhase.OPERATION,
            content=operation_content,
            scaffold_type=ScaffoldType.PROCEDURAL,
            dependency_kernel="Lambda-69",
        ),
        ScaffoldStep(
            phase=ScaffoldPhase.VERIFICATION,
            content=verification_content,
            scaffold_type=ScaffoldType.METACOGNITIVE,
            dependency_kernel="Lambda-55",
        ),
    )
    fading = FadingSchedule(
        initial_support=0.8,
        mastery_threshold=0.7,
        decay_rate=0.2,
    )
    return ScaffoldObject(
        target_concept=target_concept,
        steps=steps,
        zpd_gap=zpd_gap,
        fading=fading,
    )
