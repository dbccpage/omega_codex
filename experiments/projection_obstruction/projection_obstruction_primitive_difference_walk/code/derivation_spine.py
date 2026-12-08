"""Ordered source stages for the primitive-difference walk skeleton.

Each record is an identifier, a repo-relative source path, and a role.
The list is a reading order only. It is not a checked mathematical claim.
"""

from __future__ import annotations

from typing import NamedTuple


class Stage(NamedTuple):
    """One source stage in the walk skeleton."""

    id: str
    source_path: str
    role: str


_STAGES: tuple[Stage, ...] = (
    Stage(
        "ana000",
        "atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/paper.md",
        "cited_start",
    ),
    Stage(
        "ana001",
        "atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md",
        "next_cited_start",
    ),
    Stage(
        "walk",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk",
        "source_series",
    ),
    Stage(
        "a000",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/A000_proj_math_ideas.md",
        "early_terms",
    ),
    Stage(
        "b001",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/B001_raw_distinction.md",
        "raw_distinction",
    ),
    Stage(
        "b002",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/B002_indexed_presentation_observer.md",
        "presentation",
    ),
    Stage(
        "d014",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/D014_split_projection_obstruction_claims.md",
        "three_predicates_stay_apart",
    ),
    Stage(
        "e003",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/E003_projection_fiber_primitive_difference.md",
        "projection_fiber",
    ),
    Stage(
        "e008",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/E008_projection_escape_residual.md",
        "escape_residual",
    ),
    Stage(
        "e017",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/E017_escape_with_exact_descent.md",
        "escape_with_exact_descent",
    ),
    Stage(
        "e018",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/E018_descent_failure_without_escape.md",
        "descent_failure_without_escape",
    ),
    Stage(
        "e020",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/E020_hidden_state_semigroup_defect.md",
        "semigroup_defect",
    ),
    Stage(
        "e021",
        "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/E021_projection_nonconflation.md",
        "predicates_stay_separate",
    ),
    Stage(
        "po010",
        "atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md",
        "target_document",
    ),
)


def derivation_stages() -> tuple[Stage, ...]:
    """Return the source stages in reading order."""

    return _STAGES
