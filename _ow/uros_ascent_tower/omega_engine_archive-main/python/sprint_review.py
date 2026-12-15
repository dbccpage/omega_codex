"""
--- yaml
title: sprint_review
file_name: sprint_review.py
file_location: ~/anomalon/anomalon_kernel/application/workflows/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Ω)
substrate: Python / Lambda Kernel
---

Sprint Review workflow — Lambda Kernel operation.

Inverted from procedural script to pure kernel execution.
Product Owner and Blackrod approval gate.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, TypedDict

from anomalon_kernel.application.agents.config import WORKFLOWS_ROOT

# Workflow config: kernel .workflows/ (Phase 2 Migration)
_WORKFLOW_CONFIG_PATH: Path = WORKFLOWS_ROOT / "sprint_planning_review.json"


class WorkflowConfig(TypedDict, total=False):
    """Typed shape for workflow JSON config."""

    workflow_type: str
    steps: list[dict[str, Any]]


def load_workflow_config() -> WorkflowConfig:
    """Load sprint_planning_review workflow JSON config."""
    if not _WORKFLOW_CONFIG_PATH.exists():
        return {}
    raw = _WORKFLOW_CONFIG_PATH.read_text(encoding="utf-8")
    return json.loads(raw)


def run_sprint_review(
    sprint_number: str,
    *,
    plan_path: str | None = None,
) -> dict[str, Any]:
    """Execute sprint review as a Lambda Kernel operation."""
    config = load_workflow_config()
    return {
        "workflow_type": config.get("workflow_type", "sprint_planning_review"),
        "sprint_number": sprint_number,
        "plan_path": plan_path,
        "steps_count": len(config.get("steps", [])),
    }
