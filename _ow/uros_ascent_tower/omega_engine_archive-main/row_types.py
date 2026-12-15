"""
--- yaml
title: row_types
file_name: row_types.py
file_location: anomalon_kernel/domain/
status: Mature
invariance_level: Tier 7
substrate: Python
---

Persistence row types (TypedDicts). Moved from infrastructure to domain per Clean Architecture.
"""

from datetime import datetime
from typing import Any, TypedDict
from uuid import UUID


class AgentRow(TypedDict):
    agent_id: UUID
    agent_name: str
    description: str | None
    path: str | None
    created_at: datetime


class AgentRowPartial(TypedDict, total=False):
    agent_id: UUID
    agent_name: str
    description: str | None
    path: str | None
    created_at: datetime


class SkillRow(TypedDict):
    agent_id: UUID
    skill_id: str
    proficiency: str
    sprint_id: str | None
    assigned_by: str | None
    notes: str | None
    assigned_at: datetime
    times_invoked: int | None
    success_rate: float | None
    last_used_at: datetime | None


class SkillRowPartial(TypedDict, total=False):
    agent_id: UUID
    skill_id: str
    proficiency: str
    sprint_id: str | None
    assigned_by: str | None
    notes: str | None
    assigned_at: datetime
    times_invoked: int | None
    success_rate: float | None
    last_used_at: datetime | None


class EvaluationRow(TypedDict):
    evaluation_id: UUID
    agent_id: UUID
    evaluation_json: dict[str, Any]
    created_by: str | None
    created_at: datetime
    phase: str | None
    agent_code: str | None
    task_code: str | None
    sprint_id_int: int | None
    start_client_request_id: str | None
    end_client_request_id: str | None
    start_evaluation_id: UUID | None
    start_hash: str | None
    brier_score: float | None
    schema_version: str | None


class WorkflowInstanceRow(TypedDict):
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


class WorkflowCommandRow(TypedDict):
    command_id: UUID
    instance_id: UUID
    command_type: str
    payload: dict[str, Any]
    status: str
    result: dict[str, Any] | None
    error_code: str | None
    error_message: str | None


AgentIdResult = tuple[UUID]
SkillExistsResult = tuple[int]
ProficiencyResult = tuple[str]
InvocationStatsResult = tuple[int | None, float | None]
IsInsertResult = tuple[bool]


__all__ = [
    "AgentIdResult",
    "AgentRow",
    "AgentRowPartial",
    "EvaluationRow",
    "InvocationStatsResult",
    "IsInsertResult",
    "ProficiencyResult",
    "SkillExistsResult",
    "SkillRow",
    "SkillRowPartial",
    "WorkflowCommandRow",
    "WorkflowInstanceRow",
]
