"""
--- yaml
title: lambda_137_curriculum
file_name: lambda_137_curriculum.py
file_location: anomalon_kernel/domain/pedagogy/
status: Mature
invariance_level: Tier 11
logic_system: Russian Curriculum Kernel (Lambda_RUPED_curriculum)
substrate: Python
---

LAMBDA-137: RUSSIAN CURRICULUM KERNEL
=====================================

Constructs Russian-language spiral learning sequences. Orchestrates Lambda-116 (style),
Lambda-54 (spiral), Lambda-51 (scaffold) via Protocols. Pure domain; no IO.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import List, Optional, Protocol, Sequence

from anomalon_kernel.domain.rules.meta9_rules import Issue

__all__ = [
    "CurriculumLevel",
    "ExplanatoryMode",
    "HeritageLink",
    "PrerequisiteEdge",
    "RussianCurriculum",
    "SpacingSchedule",
    "SpiralStep",
    "build_curriculum",
    "validate_examples_to_generalization",
    "validate_intuition_first",
    "validate_metaphor_to_structure",
    "validate_russian_heritage",
    "validate_spiral_revisiting",
]


# ---------- Dependency Protocols (Lambda-116, Lambda-54, Lambda-51) ----------


class CurriculumLevel(str, Enum):
    """Five spiral levels from codex 7.2."""

    INTUITIVE = "intuitive"
    REPRESENTATIONAL = "representational"
    FORMAL = "formal"
    APPLIED = "applied"
    META = "meta"


class ExplanatoryMode(str, Enum):
    """Six canonical Russian explanatory modes (Lambda-116 / RU-SCI)."""

    RIGOROUS = "строгий"
    INTUITIVE = "интуитивный"
    FIGURATIVE = "образный"
    STEPWISE = "пошаговый"
    BRIEF = "краткий"
    EXTENDED = "развёрнутый"


class ExplanatoryModeSelector(Protocol):
    """Lambda-116: selects how a concept is explained."""

    def select_mode(
        self,
        concept: str,
        level: CurriculumLevel,
        audience: str,
    ) -> ExplanatoryMode: ...


class SpiralSequencer(Protocol):
    """Lambda-54: provides topological order of concepts."""

    def sequence(self, concepts: Sequence[str], target: str) -> tuple[str, ...]: ...


class ScaffoldCalculator(Protocol):
    """Lambda-51: returns bridge steps for ZPD."""

    def scaffold(
        self,
        current_level: CurriculumLevel,
        target_level: CurriculumLevel,
        concept: str,
    ) -> tuple[str, ...]: ...


# ---------- Value objects ----------


@dataclass(frozen=True)
class SpiralStep:
    """Single step in the spiral curriculum."""

    concept: str
    level: CurriculumLevel
    explanatory_mode: ExplanatoryMode
    approach_template: str
    assessment_criteria: str
    russian_label: str
    scaffolds: tuple[str, ...]


@dataclass(frozen=True)
class PrerequisiteEdge:
    """Prerequisite: from_concept must precede to_concept."""

    from_concept: str
    to_concept: str


@dataclass(frozen=True)
class SpacingSchedule:
    """Review intervals in days (e.g. 1, 3, 7, 14, 30)."""

    intervals: tuple[int, ...]


@dataclass(frozen=True)
class HeritageLink:
    """Link concept to Russian scientific heritage."""

    concept: str
    scientist: str
    contribution: str


@dataclass(frozen=True)
class RussianCurriculum:
    """Complete Russian-language learning sequence."""

    steps: tuple[SpiralStep, ...]
    prerequisites: tuple[PrerequisiteEdge, ...]
    spacing: SpacingSchedule
    heritage: tuple[HeritageLink, ...]
    subject_domain: str


# ---------- Validators ----------


def validate_intuition_first(steps: Sequence[SpiralStep]) -> List[Issue]:
    """First encounter of any concept must be at INTUITIVE level with INTUITIVE or FIGURATIVE mode."""
    issues: List[Issue] = []
    first_encounter: dict[str, tuple[CurriculumLevel, ExplanatoryMode]] = {}
    for s in steps:
        if s.concept not in first_encounter:
            first_encounter[s.concept] = (s.level, s.explanatory_mode)
    for concept, (level, mode) in first_encounter.items():
        if level != CurriculumLevel.INTUITIVE:
            issues.append(
                Issue(
                    "L137_INTUITION_FIRST",
                    f"Concept '{concept}' first encounter at {level.value}, must be INTUITIVE",
                    subject=concept,
                )
            )
        elif mode not in (ExplanatoryMode.INTUITIVE, ExplanatoryMode.FIGURATIVE):
            issues.append(
                Issue(
                    "L137_INTUITION_FIRST",
                    f"Concept '{concept}' at INTUITIVE level should use INTUITIVE or FIGURATIVE mode",
                    subject=concept,
                    severity="WARN",
                )
            )
    return issues


def validate_examples_to_generalization(steps: Sequence[SpiralStep]) -> List[Issue]:
    """FORMAL level never precedes REPRESENTATIONAL for same concept."""
    issues: List[Issue] = []
    level_order = (
        CurriculumLevel.INTUITIVE,
        CurriculumLevel.REPRESENTATIONAL,
        CurriculumLevel.FORMAL,
        CurriculumLevel.APPLIED,
        CurriculumLevel.META,
    )
    by_concept: dict[str, List[CurriculumLevel]] = {}
    for s in steps:
        by_concept.setdefault(s.concept, []).append(s.level)
    for concept, levels in by_concept.items():
        seen: set[CurriculumLevel] = set()
        for lev in levels:
            if lev == CurriculumLevel.FORMAL and CurriculumLevel.REPRESENTATIONAL not in seen:
                issues.append(
                    Issue(
                        "L137_EXAMPLES_FIRST",
                        f"Concept '{concept}' has FORMAL before REPRESENTATIONAL",
                        subject=concept,
                    )
                )
            seen.add(lev)
    return issues


def validate_metaphor_to_structure(steps: Sequence[SpiralStep]) -> List[Issue]:
    """INTUITIVE steps must have non-empty approach_template (metaphor present)."""
    issues: List[Issue] = []
    for s in steps:
        if s.level == CurriculumLevel.INTUITIVE and not (s.approach_template or "").strip():
            issues.append(
                Issue(
                    "L137_METAPHOR",
                    f"Concept '{s.concept}' at INTUITIVE level missing approach_template",
                    subject=s.concept,
                )
            )
    return issues


def validate_spiral_revisiting(steps: Sequence[SpiralStep]) -> List[Issue]:
    """Each concept must appear at >= 2 distinct levels."""
    issues: List[Issue] = []
    by_concept: dict[str, set[CurriculumLevel]] = {}
    for s in steps:
        by_concept.setdefault(s.concept, set()).add(s.level)
    for concept, levels in by_concept.items():
        if len(levels) < 2:
            issues.append(
                Issue(
                    "L137_SPIRAL",
                    f"Concept '{concept}' appears at only {len(levels)} level(s); spiral requires >= 2",
                    subject=concept,
                    severity="WARN",
                )
            )
    return issues


def validate_russian_heritage(curriculum: RussianCurriculum) -> List[Issue]:
    """At least one HeritageLink per subject_domain."""
    issues: List[Issue] = []
    if not curriculum.heritage and curriculum.subject_domain:
        issues.append(
            Issue(
                "L137_HERITAGE",
                f"Subject domain '{curriculum.subject_domain}' has no HeritageLink",
                subject=curriculum.subject_domain,
                severity="WARN",
            )
        )
    return issues


def validate_curriculum(curriculum: RussianCurriculum) -> List[Issue]:
    """Run all five Lambda-137 validators."""
    issues: List[Issue] = []
    issues += validate_intuition_first(curriculum.steps)
    issues += validate_examples_to_generalization(curriculum.steps)
    issues += validate_metaphor_to_structure(curriculum.steps)
    issues += validate_spiral_revisiting(curriculum.steps)
    issues += validate_russian_heritage(curriculum)
    return issues


# ---------- Builder ----------

_DEFAULT_SPACING = SpacingSchedule(intervals=(1, 3, 7, 14, 30))


def build_curriculum(
    concepts: Sequence[str],
    target: str,
    objectives: Sequence[str],
    *,
    sequencer: SpiralSequencer,
    scaffolder: ScaffoldCalculator,
    mode_selector: ExplanatoryModeSelector,
    audience: str = "university",
    subject_domain: str = "general",
    heritage: Optional[Sequence[HeritageLink]] = None,
) -> RussianCurriculum:
    """Build RussianCurriculum by orchestrating Lambda-54, Lambda-51, Lambda-116.

    1. sequencer.sequence(concepts, target) -> order
    2. For each concept at each level, scaffolder.scaffold(...) and mode_selector.select_mode(...)
    3. Assemble SpiralStep objects into a RussianCurriculum. Validation, if needed,
       should be performed separately by calling ``validate_curriculum()`` on the result.
    """
    ordered = sequencer.sequence(concepts, target)
    if not ordered:
        ordered = tuple(concepts) if isinstance(concepts, (list, tuple)) else tuple(list(concepts))
    steps_list: List[SpiralStep] = []
    levels = list(CurriculumLevel)
    for concept in ordered:
        for level in levels:
            mode = mode_selector.select_mode(concept, level, audience)
            scaffolds = scaffolder.scaffold(
                CurriculumLevel.INTUITIVE,
                level,
                concept,
            )
            step = SpiralStep(
                concept=concept,
                level=level,
                explanatory_mode=mode,
                approach_template=f"Template for {concept} at {level.value}",
                assessment_criteria="",
                russian_label=level.value,
                scaffolds=scaffolds,
            )
            steps_list.append(step)
    prerequisites = tuple(
        PrerequisiteEdge(from_concept=ordered[i], to_concept=ordered[i + 1])
        for i in range(len(ordered) - 1)
    )
    heritage_tuple = tuple(heritage) if heritage else ()
    curriculum = RussianCurriculum(
        steps=tuple(steps_list),
        prerequisites=prerequisites,
        spacing=_DEFAULT_SPACING,
        heritage=heritage_tuple,
        subject_domain=subject_domain,
    )
    return curriculum
