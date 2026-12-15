"""
--- yaml
title: workflow_type_steps
file_name: workflow_type_steps.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Built-in UOW definitions for workflow types (Gap 3 bridge).

Maps workflow_type to objective_key + work_items so the server (or scripts)
can enqueue CreateUOW without hardcoding payloads per run.

Roles are immutable primitives (SovereignRole); AssignWork always uses
a role-based primitive instead of an ad-hoc agent string.

CODEX alignment:
- DevOps (Architect) → Analyst (CODEX-1..4) / Inspector (CODEX-10); agent: devops
- Security (Architect) → Cartographer (CODEX-5..9); agent: cartographer
"""

from typing import Any, List, Optional

from anomalon_kernel.application.workflow.primitives import (
    SovereignRole,
    get_workflow_lambda_mapping,
)

# ---------------------------------------------------------------------------
# sprint_devops_review: 7 steps, split into Security (STEP_03) and DevOps (rest)
# ---------------------------------------------------------------------------

DEVOPS_REVIEW_WORK_ITEMS: List[dict[str, Any]] = [
    {
        "item_id": "STEP_01",
        "title": "CI/CD Pipeline Health",
        "description": "Run local_ci.py and assess build metrics.",
    },
    {
        "item_id": "STEP_02",
        "title": "Test Coverage & Quality",
        "description": "Run test_quality_inspector.py and verify thresholds.",
    },
    {
        "item_id": "STEP_03",
        "title": "Security Posture Review",
        "description": "Run pip-audit and bandit scans for vulnerabilities.",
    },
    {
        "item_id": "STEP_04",
        "title": "Infrastructure Health",
        "description": "Verify Alembic migrations and schema parity.",
    },
    {
        "item_id": "STEP_05",
        "title": "Monitoring & Observability",
        "description": "Audit structured logging and error handling patterns.",
    },
    {
        "item_id": "STEP_06",
        "title": "PR Review Feedback Audit",
        "description": "Run ci_review_parser on all sprint PRs.",
    },
    {
        "item_id": "STEP_07",
        "title": "Deployment Readiness",
        "description": "Verify git status and branch merge readiness.",
    },
]

# Step 3 → Cartographer (Security); Steps 1,2,4–7 → DevOps (Analyst)
DEVOPS_REVIEW_SECURITY_ITEM_IDS = frozenset({"STEP_03"})
DEVOPS_REVIEW_DEVOPS_ITEM_IDS = frozenset({"STEP_01", "STEP_02", "STEP_04", "STEP_05", "STEP_06", "STEP_07"})

# Role primitives for AssignWork (SovereignRole; resolve agent_id via agents.agents)
DEVOPS_REVIEW_SECURITY_AGENT_ROLE = SovereignRole.CARTOGRAPHER.value
DEVOPS_REVIEW_DEVOPS_AGENT_ROLE = SovereignRole.ANALYST.value
# Default agent names for DB lookup when role not found
DEVOPS_REVIEW_SECURITY_AGENT_NAME = "cartographer"
DEVOPS_REVIEW_DEVOPS_AGENT_NAME = "devops"


def get_devops_review_uow_payloads(sprint_number: str) -> tuple[dict[str, Any], dict[str, Any]]:
    """
    Return (security_uow_payload, devops_uow_payload) for sprint_devops_review.

    Two UOWs so AssignWork can assign Security (STEP_03) to Cartographer and
    DevOps (rest) to Analyst. Each payload is ready for CreateUOW.
    """
    base_key = f"devops_review_sprint_{sprint_number}"
    security_items = [wi for wi in DEVOPS_REVIEW_WORK_ITEMS if wi["item_id"] in DEVOPS_REVIEW_SECURITY_ITEM_IDS]
    devops_items = [wi for wi in DEVOPS_REVIEW_WORK_ITEMS if wi["item_id"] in DEVOPS_REVIEW_DEVOPS_ITEM_IDS]
    security_payload = {
        "objective_key": f"{base_key}_security",
        "objective_description": "Security posture review (pip-audit, bandit).",
        "work_items": security_items,
    }
    devops_payload = {
        "objective_key": f"{base_key}_devops",
        "objective_description": "DevOps audit: CI/CD, test coverage, infrastructure, monitoring, PR review, deployment.",
        "work_items": devops_items,
    }
    return security_payload, devops_payload


def get_workflow_mapping_for_execution(workflow_type: str) -> Optional[dict[str, Any]]:
    """
    Look up tier, lambda_id, and role for a workflow type. Use before execution
    so the executor can apply the correct Lambda kernel (Diamond Press).
    """
    return get_workflow_lambda_mapping(workflow_type)
