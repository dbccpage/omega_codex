"""
--- yaml
title: value_objects
file_name: value_objects.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/domain/
status: Goo
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Domain Value Objects

Immutable objects that represent domain concepts without identity.
"""

from dataclasses import dataclass, field
from datetime import datetime
from enum import Enum
from typing import Any, FrozenSet, List, Optional
from uuid import UUID


class WorkflowState(str, Enum):
    """Workflow state machine states."""

    PENDING = "pending"
    INITIALIZING = "initializing"
    ORCHESTRATOR_ACTIVATING = "orchestrator_activating"
    MANAGER_ACTIVATING = "manager_activating"
    UOW_CREATING = "uow_creating"
    WORK_DISTRIBUTING = "work_distributing"
    WORK_EXECUTING = "work_executing"
    EVALS_COLLECTING = "evals_collecting"
    FINALIZING = "finalizing"
    COMPLETED = "completed"
    FAILED = "failed"
    CANCELLED = "cancelled"

    def is_terminal(self) -> bool:
        return self in (self.COMPLETED, self.FAILED, self.CANCELLED)


class CommandStatus(str, Enum):
    """Command execution status."""

    PENDING = "pending"
    DISPATCHED = "dispatched"
    EXECUTING = "executing"
    COMPLETED = "completed"
    FAILED = "failed"
    TIMEOUT = "timeout"
    SKIPPED = "skipped"


class EvalPhase(str, Enum):
    """Evaluation phase (BLOB1 vs BLOB2)."""

    ACTIVATION = "activation"
    DEACTIVATION = "deactivation"


class UOWStatus(str, Enum):
    """Unit of Work status states."""

    PENDING = "pending"
    ASSIGNED = "assigned"
    IN_PROGRESS = "in_progress"
    COMPLETED = "completed"
    BLOCKED = "blocked"
    FAILED = "failed"


@dataclass(frozen=True)
class SprintNumber:
    """Immutable sprint identifier."""

    value: str

    def __post_init__(self) -> None:
        if not self.value or len(self.value) > 10:
            raise ValueError(f"Invalid sprint number: {self.value}")

    def __str__(self) -> str:
        return self.value

    @classmethod
    def daily(cls, prefix: str = "DAILY") -> "SprintNumber":
        """Generate daily sprint number."""
        date_part = datetime.now().strftime("%Y%m%d")
        return cls(f"{prefix}-{date_part}")


@dataclass(frozen=True)
class CapabilitySet:
    """Immutable set of agent capability names."""

    capabilities: FrozenSet[str] = field(default_factory=frozenset)

    def has(self, capability: str) -> bool:
        """Check if capability is present."""
        return capability in self.capabilities

    def has_all(self, required: "CapabilitySet") -> bool:
        """Check if all required capabilities are present."""
        return required.capabilities.issubset(self.capabilities)

    def match_score(self, required: "CapabilitySet") -> float:
        """Calculate match score (0.0 to 1.0) against requirements."""
        if not required.capabilities:
            return 1.0
        matched = len(self.capabilities & required.capabilities)
        total = len(required.capabilities)
        return matched / total if total > 0 else 1.0

    def __or__(self, other: "CapabilitySet") -> "CapabilitySet":
        return CapabilitySet(self.capabilities | other.capabilities)

    def __and__(self, other: "CapabilitySet") -> "CapabilitySet":
        return CapabilitySet(self.capabilities & other.capabilities)

    @classmethod
    def from_list(cls, capabilities: List[str]) -> "CapabilitySet":
        """Create from list of capability names."""
        return cls(frozenset(capabilities))

    @classmethod
    def empty(cls) -> "CapabilitySet":
        return cls(frozenset())


@dataclass(frozen=True)
class ToolSet:
    """Immutable set of agent tool names."""

    tools: FrozenSet[str] = field(default_factory=frozenset)

    def has(self, tool: str) -> bool:
        """Check if tool is present."""
        return tool in self.tools

    def has_all(self, required: "ToolSet") -> bool:
        """Check if all required tools are present."""
        return required.tools.issubset(self.tools)

    def match_score(self, required: "ToolSet") -> float:
        """Calculate match score (0.0 to 1.0) against requirements."""
        if not required.tools:
            return 1.0
        matched = len(self.tools & required.tools)
        total = len(required.tools)
        return matched / total if total > 0 else 1.0

    @classmethod
    def from_list(cls, tools: List[str]) -> "ToolSet":
        """Create from list of tool names."""
        return cls(frozenset(tools))

    @classmethod
    def empty(cls) -> "ToolSet":
        return cls(frozenset())


@dataclass(frozen=True)
class WorkItem:
    """Single unit of work to be completed."""

    item_id: str
    title: str
    description: str
    required_skills: CapabilitySet = field(default_factory=CapabilitySet.empty)
    required_tools: ToolSet = field(default_factory=ToolSet.empty)
    suggested_role: Optional[str] = None
    tier: Optional[int] = None
    lambda_id: Optional[int] = None
    primitive_id: Optional[str] = None

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "item_id": self.item_id,
            "title": self.title,
            "description": self.description,
            "required_skills": list(self.required_skills.capabilities),
            "required_tools": list(self.required_tools.tools),
            "suggested_role": self.suggested_role,
        }
        if self.tier is not None:
            out["tier"] = self.tier
        if self.lambda_id is not None:
            out["lambda_id"] = self.lambda_id
        if self.primitive_id is not None:
            out["primitive_id"] = self.primitive_id
        return out


@dataclass(frozen=True)
class AgentMatch:
    """Result of agent matching operation."""

    agent_id: UUID
    agent_name: str
    capability_score: float
    tool_score: float
    role_match: bool
    overall_score: float

    def is_viable(self, threshold: float = 0.5) -> bool:
        return self.overall_score >= threshold


@dataclass(frozen=True)
class IdempotencyKey:
    """Unique key for command deduplication."""

    value: str

    @classmethod
    def for_command(cls, instance_id: UUID, command_type: str, payload_hash: str) -> "IdempotencyKey":
        return cls(f"{instance_id}:{command_type}:{payload_hash[:16]}")

    def __str__(self) -> str:
        return self.value
