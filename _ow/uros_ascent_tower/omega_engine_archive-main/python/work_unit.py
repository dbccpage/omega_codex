"""
--- yaml
title: work_unit
file_name: work_unit.py
file_location: ~/anomalon/anomalon_kernel/domain/orchestration/value_objects/work_unit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

WorkUnit interfaces for Education Engine pipeline.

Sprint 108: STORY-108-002
Defines typed input/output contracts for orchestrator<->engine handoffs.

These are interface contracts only (no DB migration).
"""

from __future__ import annotations

import enum
from dataclasses import dataclass, field
from datetime import datetime
from typing import Any
from uuid import UUID, uuid4


class WorkUnitType(str, enum.Enum):
    """Types of work units the orchestrator can dispatch."""

    LESSON = "lesson"
    SPRINT = "sprint"
    CONTENT = "content"
    REVIEW = "review"


class WorkUnitState(str, enum.Enum):
    """Lifecycle states for a WorkUnit."""

    PENDING = "pending"
    RUNNING = "running"
    COMPLETED = "completed"
    FAILED = "failed"

    def is_terminal(self) -> bool:
        return self in (self.COMPLETED, self.FAILED)


@dataclass(frozen=True)
class WorkUnit:
    """Immutable unit of work dispatched through the orchestration pipeline.

    Represents a single piece of work (e.g., generate a lesson, run a review)
    that flows from orchestrator to engine to agent.

    Example::

        unit = WorkUnit(
            unit_type=WorkUnitType.LESSON,
            pipeline_id="edu-pipeline-001",
            payload={"lesson_id": "003", "section": "1"},
        )
    """

    id: UUID = field(default_factory=uuid4)
    unit_type: WorkUnitType = WorkUnitType.LESSON
    pipeline_id: str = ""
    current_phase: int = 0
    state: WorkUnitState = WorkUnitState.PENDING
    payload: dict[str, Any] = field(default_factory=dict)
    confidence_score: float = 0.0
    schema_version: str = "1.0"
    created_by: str = ""
    model_version: str = ""
    created_at: datetime = field(default_factory=datetime.now)

    def __post_init__(self) -> None:
        if not isinstance(self.unit_type, WorkUnitType):
            raise ValueError(f"unit_type must be WorkUnitType, got {type(self.unit_type)}")
        if not isinstance(self.state, WorkUnitState):
            raise ValueError(f"state must be WorkUnitState, got {type(self.state)}")
        if not 0.0 <= self.confidence_score <= 1.0:
            raise ValueError(f"confidence_score must be in [0.0, 1.0], got {self.confidence_score}")


@dataclass(frozen=True)
class WorkUnitDispatch:
    """Contract for orchestrator -> engine input.

    Contains the WorkUnit plus routing metadata that tells the engine
    which agent should handle the work and with what priority.

    Example::

        dispatch = WorkUnitDispatch(
            work_unit=unit,
            target_engine="education",
            target_agent="lesson-factory",
            priority=1,
        )
    """

    work_unit: WorkUnit
    target_engine: str
    target_agent: str = ""
    priority: int = 0
    dispatch_id: UUID = field(default_factory=uuid4)
    dispatched_at: datetime = field(default_factory=datetime.now)
    schema_version: str = "1.0"
    model_version: str = ""
    created_by: str = ""

    def to_dict(self) -> dict[str, Any]:
        """Serialize for transport."""
        return {
            "dispatch_id": str(self.dispatch_id),
            "work_unit_id": str(self.work_unit.id),
            "work_unit_type": self.work_unit.unit_type.value,
            "target_engine": self.target_engine,
            "target_agent": self.target_agent,
            "priority": self.priority,
            "payload": self.work_unit.payload,
            "schema_version": self.schema_version,
            "dispatched_at": self.dispatched_at.isoformat(),
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> WorkUnitDispatch:
        """Deserialize from transport dict."""
        unit = WorkUnit(
            id=UUID(data["work_unit_id"]),
            unit_type=WorkUnitType(data["work_unit_type"]),
            payload=data.get("payload", {}),
        )
        return cls(
            work_unit=unit,
            target_engine=data["target_engine"],
            target_agent=data.get("target_agent", ""),
            priority=data.get("priority", 0),
            dispatch_id=UUID(data["dispatch_id"]),
            schema_version=data.get("schema_version", "1.0"),
        )


class EngineResultStatus(str, enum.Enum):
    """Outcome status from engine execution."""

    SUCCESS = "success"
    PARTIAL = "partial"
    FAILURE = "failure"
    SKIPPED = "skipped"


@dataclass(frozen=True)
class EngineResult:
    """Contract for engine -> orchestrator output.

    Reports what the engine produced after processing a WorkUnit.

    Example::

        result = EngineResult(
            work_unit_id=unit.id,
            engine_name="education",
            status=EngineResultStatus.SUCCESS,
            outputs_produced=["lesson_003_section_1.md"],
        )
    """

    work_unit_id: UUID
    engine_name: str
    status: EngineResultStatus
    outputs_produced: list[str] = field(default_factory=list)
    error_message: str = ""
    duration_seconds: float = 0.0
    confidence_score: float = 0.0
    result_id: UUID = field(default_factory=uuid4)
    schema_version: str = "1.0"
    model_version: str = ""
    created_by: str = ""
    completed_at: datetime = field(default_factory=datetime.now)

    def __post_init__(self) -> None:
        if not isinstance(self.status, EngineResultStatus):
            raise ValueError(f"status must be EngineResultStatus, got {type(self.status)}")

    @property
    def is_success(self) -> bool:
        return self.status == EngineResultStatus.SUCCESS

    @property
    def is_failure(self) -> bool:
        return self.status == EngineResultStatus.FAILURE
