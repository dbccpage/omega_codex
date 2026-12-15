"""
--- yaml
title: primitives
file_name: primitives.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/domain/
status: Goo
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Prompts as Primitives: sovereign role and tier invariants.

Every operation flows through the same tiered stack (Tier 0–15). Roles are
immutable primitives; the Sovereign Driver and Worker use these instead of
ad-hoc agent strings. CreateUOW/AssignWork payloads may carry tier and
primitive_id for the Prompt Engine.

Evolved CreateUOW work item shape (optional):
  {"item_id": "...", "primitive_id": "LAMBDA_...", "tier": 7, "role": "Analyst", "description": "..."}
"""

from enum import Enum
from typing import Any, Optional


class SovereignRole(Enum):
    """
    Three-role constraint for Role Isolation.

    Every primitive must map to exactly one of these. Used by AssignWork
    and workflow_type_steps so the Sovereign Driver never uses ad-hoc
    agent strings.
    """

    ANALYST = "Analyst"  # CODEX 1–4: Structural, Complexity, Category, Temporal
    CARTOGRAPHER = "Cartographer"  # CODEX 5–9: Creativity, Cognitive, Modality, Meta-structure
    INSPECTOR = "Inspector"  # CODEX 10: Meta-routing, Universal Synthesis


class WorkflowLambdaMapping:
    """
    Hardened mappings for the five core sprint workflows plus ecosystem_hygiene.
    Each workflow is anchored to a specific Tier and Lambda operator (Diamond Press).
    """

    MAPPINGS: dict[str, dict[str, Any]] = {
        "sprint_planning": {
            "role": SovereignRole.ANALYST,
            "tier": 15,
            "lambda_id": 161,
            "operator": "Lambda_structcat",
        },
        "sprint_execution": {
            "role": SovereignRole.ANALYST,
            "tier": 7,
            "lambda_id": 46,
            "operator": "Lambda_pac",
        },
        "sprint_review": {
            "role": SovereignRole.INSPECTOR,
            "tier": 11,
            "lambda_id": 129,
            "operator": "Lambda_UMI_output",
        },
        "sprint_devops_review": {
            "role": SovereignRole.ANALYST,
            "tier": 14,
            "lambda_id": 151,
            "operator": "Lambda_compress",
        },
        "sprint_retrospective": {
            "role": SovereignRole.INSPECTOR,
            "tier": 15,
            "lambda_id": 170,
            "operator": "Lambda_univsynth",
        },
        "ecosystem_hygiene": {
            "role": SovereignRole.INSPECTOR,
            "tier": 15,
            "lambda_id": 171,
            "operator": "Lambda_audit",
        },
    }


def select_lambda_kernel(workflow_type: str, role: str) -> dict[str, Any]:
    """
    Select the hardened lambda kernel for the given workflow and role.
    Used by the AgentExecutor to apply the correct reasoning kernel (Diamond Press).
    """
    mapping = WorkflowLambdaMapping.MAPPINGS.get(workflow_type)
    if mapping and mapping["role"].value == role:
        return {
            "tier": mapping["tier"],
            "lambda_id": mapping["lambda_id"],
            "operator": mapping["operator"],
        }
    return {"role": role, "tier": 0}


def get_workflow_lambda_mapping(workflow_type: str) -> Optional[dict[str, Any]]:
    """
    Look up tier and lambda_id for a workflow type. Used by the Sovereign Driver
    and AgentExecutor so execution adheres to the Lambda Kernel Registry.
    """
    return WorkflowLambdaMapping.MAPPINGS.get(workflow_type)
