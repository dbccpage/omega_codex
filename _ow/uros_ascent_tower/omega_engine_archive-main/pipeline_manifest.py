"""
--- yaml
title: pipeline_manifest
file_name: pipeline_manifest.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/pipeline_manifest.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Pipeline manifest for sprint lifecycle phases.

Defines the canonical 5-phase sprint structure as an immutable manifest
that DevelopmentEngine uses to know the phase ordering, workflow files,
and dependency graph.

STORY-117-005
"""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class PipelinePhase:
    """A single phase in a pipeline lifecycle.

    Frozen dataclass -- instances are immutable after creation.

    Attributes:
        phase_name: Short identifier (e.g. "planning").
        workflow_file: Filename of the workflow JSON (e.g. "sprint_planning.json").
        order: Execution order (1-based).
        description: Human-readable description of the phase.
        predecessors: Tuple of phase_name values that must complete before this phase.
    """

    phase_name: str
    workflow_file: str
    order: int
    description: str
    predecessors: tuple[str, ...] = ()


class PipelineManifest:
    """Registry of pipeline phases that form a complete lifecycle.

    Attributes:
        name: Display name for this pipeline (e.g. "Sprint Lifecycle").
        phases: Immutable tuple of ``PipelinePhase`` instances.
    """

    def __init__(self, name: str, phases: tuple[PipelinePhase, ...]) -> None:
        self.name: str = name
        self.phases: tuple[PipelinePhase, ...] = phases

    def get_phase(self, phase_name: str) -> PipelinePhase | None:
        """Return the phase with the given name, or ``None`` if not found.

        Args:
            phase_name: The short identifier of the phase to look up.

        Returns:
            The matching ``PipelinePhase`` or ``None``.
        """
        for phase in self.phases:
            if phase.phase_name == phase_name:
                return phase
        return None

    def get_execution_order(self) -> list[PipelinePhase]:
        """Return phases sorted by their ``order`` field (ascending).

        Returns:
            A new list of ``PipelinePhase`` instances sorted by order.
        """
        return sorted(self.phases, key=lambda p: p.order)

    def validate(self, workflows_dir: Path) -> tuple[bool, list[str]]:
        """Check that every referenced workflow JSON file exists on disk.

        Args:
            workflows_dir: Directory containing workflow JSON files.

        Returns:
            A tuple of (passed, errors) where *passed* is ``True`` when
            all files exist and *errors* is a list of human-readable
            error strings (empty when passed is ``True``).
        """
        errors: list[str] = []
        for phase in self.phases:
            path = workflows_dir / phase.workflow_file
            if not path.exists():
                errors.append(f"Phase '{phase.phase_name}': workflow file not found: {path}")
        return (len(errors) == 0, errors)

    def to_dict(self) -> dict[str, Any]:
        """Return a JSON-serializable dictionary representation.

        Returns:
            Dictionary with ``name`` and ``phases`` keys.  Each phase is
            serialized via :func:`dataclasses.asdict` so nested tuples
            become lists (JSON-compatible).
        """
        result: dict[str, Any] = {
            "name": self.name,
            "phases": [asdict(phase) for phase in self.phases],
        }
        # Ensure the result is actually JSON-serializable (round-trip check).
        json.dumps(result)
        return result


# ---------------------------------------------------------------------------
# Module-level constant: the canonical 5-phase sprint lifecycle
# ---------------------------------------------------------------------------

SPRINT_LIFECYCLE: PipelineManifest = PipelineManifest(
    name="Sprint Lifecycle",
    phases=(
        PipelinePhase(
            phase_name="planning",
            workflow_file="sprint_planning.json",
            order=1,
            description="Sprint planning session orchestrated by Blackrod.",
            predecessors=(),
        ),
        PipelinePhase(
            phase_name="review",
            workflow_file="sprint_planning_review.json",
            order=2,
            description="Peer review of the sprint plan before execution begins.",
            predecessors=("planning",),
        ),
        PipelinePhase(
            phase_name="execution",
            workflow_file="sprint_execution.json",
            order=3,
            description="Story implementation and development work.",
            predecessors=("review",),
        ),
        PipelinePhase(
            phase_name="devops_review",
            workflow_file="sprint_devops_review.json",
            order=4,
            description="DevOps review of deployment artifacts and CI/CD changes.",
            predecessors=("execution",),
        ),
        PipelinePhase(
            phase_name="retrospective",
            workflow_file="sprint_retrospective.json",
            order=5,
            description="Sprint retrospective for continuous improvement.",
            predecessors=("devops_review",),
        ),
    ),
)
