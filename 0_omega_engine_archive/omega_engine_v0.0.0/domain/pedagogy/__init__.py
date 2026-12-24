"""
--- yaml
title: pedagogy
file_name: __init__.py
file_location: anomalon_kernel/domain/pedagogy/
status: Mature
invariance_level: Tier 7 / Tier 11
logic_system: Lambda-51 (Scaffold), Lambda-137 (Russian Curriculum)
substrate: Python
---

Pedagogy package: Lambda-51 (Master Scaffold) and Lambda-137 (Russian Curriculum Kernel).

Pure domain logic; no IO. Application layer injects Protocol implementations.
"""

from anomalon_kernel.domain.pedagogy.lambda_051_scaffold import (
    ConceptType as ScaffoldConceptType,
    FadingSchedule,
    ScaffoldObject,
    ScaffoldPhase,
    ScaffoldStep,
    ScaffoldType,
    ZpdGap,
    build_scaffold,
    validate_intuition_has_metaphor,
    validate_phase_ordering,
    validate_verification_has_boundaries,
    validate_zpd_in_range,
)
from anomalon_kernel.domain.pedagogy.lambda_137_curriculum import (
    CurriculumLevel,
    ExplanatoryMode,
    HeritageLink,
    PrerequisiteEdge,
    RussianCurriculum,
    SpacingSchedule,
    SpiralStep,
    build_curriculum,
    validate_curriculum,
    validate_examples_to_generalization,
    validate_intuition_first,
    validate_metaphor_to_structure,
    validate_russian_heritage,
    validate_spiral_revisiting,
)

__all__ = [
    # Lambda-137
    "CurriculumLevel",
    "ExplanatoryMode",
    "HeritageLink",
    "PrerequisiteEdge",
    "RussianCurriculum",
    "SpacingSchedule",
    "SpiralStep",
    "build_curriculum",
    "validate_curriculum",
    "validate_examples_to_generalization",
    "validate_intuition_first",
    "validate_metaphor_to_structure",
    "validate_russian_heritage",
    "validate_spiral_revisiting",
    # Lambda-51
    "FadingSchedule",
    "ScaffoldObject",
    "ScaffoldPhase",
    "ScaffoldStep",
    "ScaffoldType",
    "ScaffoldConceptType",
    "ZpdGap",
    "build_scaffold",
    "validate_intuition_has_metaphor",
    "validate_phase_ordering",
    "validate_verification_has_boundaries",
    "validate_zpd_in_range",
]
