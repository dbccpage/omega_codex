"""
--- yaml
title: sprint_planning
file_name: sprint_planning.py
file_location: ~/anomalon/anomalon_kernel/application/workflows/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Ω)
substrate: Python / Lambda Kernel
---

Sprint Planning workflow — Lambda Kernel operation.

Inverted from procedural script to pure kernel execution.
Orchestrator: Blackrod. Delegates to SADC agents.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, TypedDict

from anomalon_kernel.application.agents.config import WORKFLOWS_ROOT

# Workflow config: kernel .workflows/ (Phase 2 Migration)
_WORKFLOW_CONFIG_PATH: Path = WORKFLOWS_ROOT / "sprint_planning.json"


class WorkflowConfig(TypedDict, total=False):
    """Typed shape for workflow JSON config (avoids dict[str, Any])."""

    workflow_type: str
    orchestrator: str
    steps: list[dict[str, Any]]
    handoff: dict[str, str]


def load_workflow_config() -> WorkflowConfig:
    """Load sprint_planning workflow JSON config."""
    if not _WORKFLOW_CONFIG_PATH.exists():
        return {}
    raw = _WORKFLOW_CONFIG_PATH.read_text(encoding="utf-8")
    return json.loads(raw)


def run_sprint_planning(
    sprint_number: str,
    sprint_goal: str,
    sprint_type: str,
    *,
    backlog_items: list[Any] | None = None,
    carryover_items: list[Any] | None = None,
    dependencies: list[Any] | None = None,
) -> dict[str, Any]:
    """Execute sprint planning as a Lambda Kernel operation.

    Returns workflow metadata for downstream orchestration.
    Actual execution is delegated to MCP workflow handlers.
    """
    config = load_workflow_config()
    return {
        "workflow_type": config.get("workflow_type", "sprint_planning"),
        "orchestrator": config.get("orchestrator", "blackrod"),
        "sprint_number": sprint_number,
        "sprint_goal": sprint_goal,
        "sprint_type": sprint_type,
        "inputs": {
            "required": ["sprint_number", "sprint_goal", "sprint_type"],
            "optional": ["backlog_items", "carryover_items", "dependencies"],
        },
        "steps_count": len(config.get("steps", [])),
        "handoff_to": config.get("handoff", {}).get("to", "sprint_planning_review"),
    }
