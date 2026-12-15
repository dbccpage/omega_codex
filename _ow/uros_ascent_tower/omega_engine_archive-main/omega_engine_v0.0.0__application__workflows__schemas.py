"""
--- yaml
title: schemas
file_name: schemas.py
file_location: ~/anomalon/anomalon_kernel/domain/workflow/
status: Mature
invariance_level: Tier 3
logic_system: Category Theory / DDD
substrate: Python
---
"""
from __future__ import annotations

from datetime import datetime
from typing import Any
from uuid import UUID

from pydantic import BaseModel, ConfigDict, Field, field_validator


class WorkItemSchema(BaseModel):
    """Schema for a work item within a Unit of Work."""

    model_config = ConfigDict(strict=False, extra="ignore")

    item_id: str = ""
    title: str = ""
    description: str = ""
    required_skills: list[str] = Field(default_factory=list)
    required_tools: list[str] = Field(default_factory=list)
    suggested_role: str | None = None
    tier: int | None = None
    lambda_id: int | None = None
    primitive_id: str | None = None


class UnitOfWorkSchema(BaseModel):
    """Schema for Unit of Work hydration from database JSON."""

    model_config = ConfigDict(strict=False, extra="ignore")

    uow_id: UUID
    objective_key: str
    objective_description: str = ""
    work_items: list[WorkItemSchema] = Field(default_factory=list)
    assigned_agent_id: UUID | None = None
    status: str = "PENDING"
    result_summary: str | None = None
    started_at: datetime | None = None
    completed_at: datetime | None = None

    @field_validator("uow_id", mode="before")
    @classmethod
    def parse_uuid(cls, v: Any) -> UUID:
        """Parse UUID from string or return as-is."""
        if isinstance(v, str):
            return UUID(v)
        return v


class EvalSubmissionSchema(BaseModel):
    """Schema for evaluation submission hydration from database JSON."""

    model_config = ConfigDict(strict=False, extra="ignore")

    submission_id: UUID
    agent_id: UUID
    eval_phase: str = "activation"
    template_id: UUID | None = None
    eval_json: dict[str, Any] = Field(default_factory=dict)
    is_valid: bool | None = None
    validation_errors: dict[str, Any] | None = None
    written_at: datetime | None = None

    @field_validator("submission_id", "agent_id", "template_id", mode="before")
    @classmethod
    def parse_uuid(cls, v: Any) -> UUID | None:
        """Parse UUID from string or return as-is."""
        if v is None:
            return None
        if isinstance(v, str):
            return UUID(v)
        return v


class WorkflowInstanceSchema(BaseModel):
    """Schema for full workflow instance hydration from database."""

    model_config = ConfigDict(strict=False, extra="ignore")

    instance_id: UUID
    wf_typ_id: UUID
    wf_type_name: str = ""
    sprint_number: str
    current_state: str = "PENDING"
    state_entered_at: datetime | None = None
    previous_state: str | None = None
    orchestrator_agent_id: UUID | None = None
    manager_agent_id: UUID | None = None
    correlation_id: UUID | None = None
    created_at: datetime | None = None
    started_at: datetime | None = None
    completed_at: datetime | None = None
    error_count: int = 0
    last_error: str | None = None

    # Aggregated children (from JSON)
    uows: list[UnitOfWorkSchema] = Field(default_factory=list)
    evals: list[EvalSubmissionSchema] = Field(default_factory=list)
    spawned_agents: list[UUID] = Field(default_factory=list)

    @field_validator(
        "instance_id", "wf_typ_id", "orchestrator_agent_id", "manager_agent_id", "correlation_id", mode="before"
    )
    @classmethod
    def parse_uuid(cls, v: Any) -> UUID | None:
        """Parse UUID from string or return as-is."""
        if v is None:
            return None
        if isinstance(v, str):
            return UUID(v)
        return v

    @field_validator("spawned_agents", mode="before")
    @classmethod
    def parse_uuid_list(cls, v: Any) -> list[UUID]:
        """Parse list of UUIDs from strings or return as-is."""
        if v is None:
            return []
        result = []
        for item in v:
            if isinstance(item, str):
                result.append(UUID(item))
            elif isinstance(item, UUID):
                result.append(item)
        return result


__all__ = [
    "EvalSubmissionSchema",
    "UnitOfWorkSchema",
    "WorkItemSchema",
    "WorkflowInstanceSchema",
]
