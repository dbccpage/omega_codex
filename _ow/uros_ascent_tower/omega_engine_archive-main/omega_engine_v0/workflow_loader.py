"""
--- yaml
title: workflow_loader
file_name: workflow_loader.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/development/workflow_loader.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Workflow JSON loader and PhaseConfig generator.

Sprint 118 STORY-118-004: Typed loader that parses workflow JSON files
into PhaseConfig objects compatible with PhaseExecutor.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from anomalon_kernel.application.services.sdlc.shared.phase_executor import PhaseConfig

# Default location for workflow definitions
WORKFLOWS_DIR = Path("anomalon_kernel/.workflows")


@dataclass(frozen=True)
class WorkflowStep:
    """A single step in a workflow definition.

    Attributes:
        step_id: Numeric identifier for ordering.
        name: Machine-readable step name.
        title: Human-readable step title.
        description: What this step does.
        agent: Primary agent responsible (if any).
        duration_minutes: Expected duration.
        outputs: List of output artifact names.
        inputs: List of input artifact names.
        transition: Transition rules (next_step, condition).
        metadata: Any additional step-level data.
    """

    step_id: int
    name: str
    title: str
    description: str
    agent: str | None = None
    duration_minutes: int = 0
    outputs: list[str] = field(default_factory=list)
    inputs: list[str] = field(default_factory=list)
    transition: dict[str, Any] = field(default_factory=dict)
    metadata: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class WorkflowDefinition:
    """Parsed workflow definition from a JSON file.

    Attributes:
        workflow_type: Identifier (e.g. "sprint_planning").
        name: Display name.
        version: Schema version.
        description: What this workflow does.
        steps: Ordered list of workflow steps.
        orchestrator: Lead agent code (if any).
        metadata: Additional workflow-level data.
    """

    workflow_type: str
    name: str
    version: str
    description: str
    steps: list[WorkflowStep]
    orchestrator: str | None = None
    metadata: dict[str, Any] = field(default_factory=dict)


def _parse_step(raw: dict[str, Any]) -> WorkflowStep:
    """Parse a raw JSON step dict into a WorkflowStep."""
    return WorkflowStep(
        step_id=raw["step_id"],
        name=raw["name"],
        title=raw.get("title", raw["name"]),
        description=raw.get("description", ""),
        agent=raw.get("agent"),
        duration_minutes=raw.get("duration_minutes", 0),
        outputs=raw.get("outputs", []),
        inputs=raw.get("inputs", []) if isinstance(raw.get("inputs"), list) else [],
        transition=raw.get("transition", {}),
        metadata={
            k: v
            for k, v in raw.items()
            if k
            not in {
                "step_id",
                "name",
                "title",
                "description",
                "agent",
                "duration_minutes",
                "outputs",
                "inputs",
                "transition",
            }
        },
    )


def load_workflow(workflow_type: str, workflows_dir: Path | None = None) -> WorkflowDefinition:
    """Load a workflow definition from its JSON file.

    Args:
        workflow_type: The workflow type identifier (e.g. "sprint_planning").
            Maps to file ``{workflows_dir}/{workflow_type}.json``.
        workflows_dir: Override for the workflows directory.

    Returns:
        Parsed WorkflowDefinition.

    Raises:
        FileNotFoundError: If the workflow JSON file doesn't exist.
        json.JSONDecodeError: If the file contains invalid JSON.
        KeyError: If required fields are missing.
    """
    base = workflows_dir or WORKFLOWS_DIR
    filepath = base / f"{workflow_type}.json"

    with open(filepath, encoding="utf-8") as f:
        raw = json.load(f)

    steps = [_parse_step(s) for s in raw.get("steps", [])]

    return WorkflowDefinition(
        workflow_type=raw["workflow_type"],
        name=raw["name"],
        version=raw.get("version", "1.0"),
        description=raw.get("description", ""),
        steps=steps,
        orchestrator=raw.get("orchestrator"),
        metadata={
            k: v
            for k, v in raw.items()
            if k not in {"workflow_type", "name", "version", "description", "steps", "orchestrator", "$schema"}
        },
    )


def workflow_to_phase_configs(workflow: WorkflowDefinition) -> list[PhaseConfig]:
    """Convert a WorkflowDefinition into a list of PhaseConfig objects.

    Each workflow step becomes a PhaseConfig suitable for PhaseExecutor.

    Args:
        workflow: The parsed workflow definition.

    Returns:
        List of PhaseConfig objects in step order.
    """
    configs: list[PhaseConfig] = []
    for step in workflow.steps:
        config = PhaseConfig(
            phase_id=step.name,
            phase_name=step.title,
            agent_code=step.agent or workflow.orchestrator or "unknown",
            model_tier=2,
            output_file=f"{step.step_id:02d}_{step.name}.json",
            description=step.description,
            inputs=step.inputs,
            timeout_seconds=step.duration_minutes * 60 if step.duration_minutes else 600,
            metadata=step.metadata,
        )
        configs.append(config)
    return configs


def validate_workflow_definition(definition: WorkflowDefinition) -> list[str]:
    """Validate a WorkflowDefinition for structural correctness.

    Args:
        definition: The workflow definition to validate.

    Returns:
        List of validation error strings (empty means valid).
    """
    errors: list[str] = []

    if not definition.workflow_type:
        errors.append("workflow_type is empty")

    if not definition.name:
        errors.append("name is empty")

    if not definition.steps:
        errors.append("workflow has no steps")
        return errors

    # Check step_id ordering
    step_ids = [s.step_id for s in definition.steps]
    if step_ids != sorted(step_ids):
        errors.append(f"step_ids are not in ascending order: {step_ids}")

    # Check for duplicate step_ids
    if len(step_ids) != len(set(step_ids)):
        errors.append("duplicate step_ids found")

    # Check for duplicate step names
    step_names = [s.name for s in definition.steps]
    if len(step_names) != len(set(step_names)):
        errors.append("duplicate step names found")

    # Check each step has a name
    for step in definition.steps:
        if not step.name:
            errors.append(f"step {step.step_id} has no name")

    # Check transition references are valid
    valid_step_ids = set(step_ids)
    for step in definition.steps:
        next_step = step.transition.get("next_step")
        if next_step is not None and next_step not in valid_step_ids:
            errors.append(f"step '{step.name}' references invalid next_step: {next_step}")

    return errors
