"""
--- yaml
title: types
file_name: types.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
TypedDict definitions for database query results.

RE-EXPORT SHIM: Canonical implementation in anomalon_kernel.domain.row_types (Clean Architecture).
This module re-exports for backward compatibility during kernel consolidation.

Usage:
    from anomalon_kernel.agents.types import AgentRow, SkillRow
    # Or preferably:
    from anomalon_kernel.domain.row_types import AgentRow, SkillRow
"""

from datetime import datetime
from typing import Any, TypedDict
from uuid import UUID

# Re-export from canonical implementation (domain per Clean Architecture)
# pylint: disable=unused-import
from anomalon_kernel.domain.row_types import (
    AgentIdResult,
    AgentRow,
    AgentRowPartial,
    EvaluationRow,
    InvocationStatsResult,
    IsInsertResult,
    ProficiencyResult,
    SkillExistsResult,
    SkillRow,
    SkillRowPartial,
    WorkflowCommandRow,
    WorkflowInstanceRow,
)

# Additional types only in mcp_servers (not in kernel)


class SkillProficiencyRow(TypedDict):
    """Result from proficiency lookup query."""

    proficiency: str


class SkillInvocationRow(TypedDict):
    """Result from invocation stats query."""

    times_invoked: int | None
    success_rate: float | None


class EvaluationRowPartial(TypedDict, total=False):
    """Partial evaluation row for queries that select subset of columns."""

    evaluation_id: UUID
    agent_id: UUID
    evaluation_json: dict[str, Any]
    phase: str | None
    agent_code: str | None
    task_code: str | None
    brier_score: float | None


class EvaluationIdempotencyRow(TypedDict):
    """Result from idempotency check query."""

    evaluation_id: UUID


class EvaluationEndIdempotencyRow(TypedDict):
    """Result from END idempotency check query."""

    evaluation_id: UUID
    brier_score: str | None


class EvaluationStartRow(TypedDict):
    """Result from START lookup query for END processing."""

    evaluation_id: UUID
    evaluation_json: dict[str, Any]


class WorkflowInstanceWithChildrenRow(TypedDict):
    """Row from optimized workflow query with JSON-aggregated children."""

    instance_id: UUID
    wf_typ_id: UUID
    wf_type_name: str
    sprint_number: str
    current_state: str
    state_entered_at: datetime | None
    previous_state: str | None
    orchestrator_agent_id: UUID | None
    manager_agent_id: UUID | None
    correlation_id: UUID | None
    created_at: datetime
    started_at: datetime | None
    completed_at: datetime | None
    error_count: int
    last_error: str | None
    uows: list[dict[str, Any]]
    evals: list[dict[str, Any]]
    spawned_agents: list[UUID]


class WorkflowTypeRow(TypedDict):
    """Row from workflows.workflow_types table."""

    wf_typ_id: UUID
    wf_name: str
    description: str | None


__all__ = [
    "AgentIdResult",
    "AgentRow",
    "AgentRowPartial",
    "EvaluationEndIdempotencyRow",
    "EvaluationIdempotencyRow",
    "EvaluationRow",
    "EvaluationRowPartial",
    "EvaluationStartRow",
    "InvocationStatsResult",
    "IsInsertResult",
    "ProficiencyResult",
    "SkillExistsResult",
    "SkillInvocationRow",
    "SkillProficiencyRow",
    "SkillRow",
    "SkillRowPartial",
    "WorkflowCommandRow",
    "WorkflowInstanceRow",
    "WorkflowInstanceWithChildrenRow",
    "WorkflowTypeRow",
]
