"""
--- yaml
title: definitions
file_name: definitions.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/commands/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Command Definitions

Commands represent intentions to change state.
All commands are immutable and carry their own payload.
"""

from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from datetime import datetime, timezone
from hashlib import sha256
from json import dumps, loads
from typing import Any, Dict, Optional, Type
from uuid import UUID, uuid4


def _hash_payload(payload: dict) -> str:
    """Generate deterministic hash of payload for idempotency."""
    serialized = dumps(payload, sort_keys=True, default=str)
    return sha256(serialized.encode()).hexdigest()


@dataclass(frozen=True)
class Command(ABC):
    """
    Base class for all commands.

    Commands are immutable value objects that represent
    an intention to perform an action in the system.

    Note: instance_id uses kw_only=True to allow required fields
    after fields with defaults (Python 3.10+ feature).
    """

    command_id: UUID = field(default_factory=uuid4)
    instance_id: UUID = field(kw_only=True)  # Required - workflow instance being targeted
    created_at: datetime = field(default_factory=lambda: datetime.now(timezone.utc))

    @property
    @abstractmethod
    def command_type(self) -> str:
        """Return the command type identifier."""
        ...

    @property
    def payload(self) -> Dict[str, Any]:
        """Convert command-specific fields to payload dict."""
        result: Dict[str, Any] = {}
        for key, value in self.__dict__.items():
            if key in ("command_id", "instance_id", "created_at"):
                continue
            if isinstance(value, UUID):
                result[key] = str(value)
            elif isinstance(value, datetime):
                result[key] = value.isoformat()
            elif isinstance(value, (list, tuple)) and key == "work_items":
                # Convert WorkItem objects to dicts for JSON serialization
                result[key] = [item.to_dict() if hasattr(item, "to_dict") else item for item in value]
            elif hasattr(value, "__dict__"):
                result[key] = value.__dict__
            else:
                result[key] = value
        return result

    @property
    def idempotency_key(self) -> str:
        """Generate idempotency key for this command."""
        payload_hash = _hash_payload(self.payload)
        return f"{self.instance_id}:{self.command_type}:{payload_hash[:16]}"


# ============================================================
# Workflow Commands
# ============================================================


@dataclass(frozen=True)
class InitializeWorkflowCommand(Command):
    """Initialize a new workflow instance."""

    wf_type_name: str = ""
    sprint_number: str = ""

    @property
    def command_type(self) -> str:
        return "InitializeWorkflow"


@dataclass(frozen=True)
class TransitionStateCommand(Command):
    """Transition workflow to a new state."""

    target_state: str = ""
    reason: Optional[str] = None

    @property
    def command_type(self) -> str:
        return "TransitionState"


@dataclass(frozen=True)
class FinalizeWorkflowCommand(Command):
    """Finalize and complete workflow."""

    create_documentation: bool = True
    audit_type: Optional[str] = None  # e.g. sovereign_gh_action for GitHub audit trigger

    @property
    def command_type(self) -> str:
        return "FinalizeWorkflow"


# ============================================================
# Agent Spawn Commands
# ============================================================


@dataclass(frozen=True)
class SpawnOrchestratorCommand(Command):
    """Spawn the orchestrator agent (Blackrod)."""

    orchestrator_name: str = "Blackrod"

    @property
    def command_type(self) -> str:
        return "SpawnOrchestrator"


@dataclass(frozen=True)
class SpawnManagerCommand(Command):
    """Spawn the manager agent (SADC_Director)."""

    manager_name: str = "SADC_Director"

    @property
    def command_type(self) -> str:
        return "SpawnManager"


@dataclass(frozen=True)
class SpawnSubagentCommand(Command):
    """Spawn a subagent for work execution."""

    target_agent_id: Optional[UUID] = None
    required_role: Optional[str] = None
    required_capabilities: int = 0
    required_tools: int = 0
    uow_id: Optional[UUID] = None

    @property
    def command_type(self) -> str:
        return "SpawnSubagent"


# ============================================================
# Work Commands
# ============================================================


@dataclass(frozen=True)
class CreateUOWCommand(Command):
    """Create Unit of Work from sprint documents or inline work_items.

    Either provide sprint_docs_path (parse plan files) or objective_key +
    objective_description + work_items (inline CODEX/calculus tasks).
    """

    sprint_docs_path: str = ""
    objective_key: str = ""
    objective_description: str = ""
    work_items: tuple = field(default_factory=tuple)  # list of dicts when from JSON

    @property
    def command_type(self) -> str:
        return "CreateUOW"


@dataclass(frozen=True)
class AssignWorkCommand(Command):
    """Assign a unit of work to an agent."""

    uow_id: UUID = field(kw_only=True)  # Required - UoW to assign
    target_agent_id: UUID = field(kw_only=True)  # Required - agent to assign to
    target_agent_role: str = ""

    @property
    def command_type(self) -> str:
        return "AssignWork"


@dataclass(frozen=True)
class ExecuteWorkItemCommand(Command):
    """Execute a single work item."""

    uow_id: UUID = field(kw_only=True)  # Required - UoW containing the work item
    work_item_id: str = ""
    target_agent_id: Optional[UUID] = None  # Optional - specific agent, or let system pick

    @property
    def command_type(self) -> str:
        return "ExecuteWorkItem"


# ============================================================
# Evaluation Commands
# ============================================================


@dataclass(frozen=True)
class CollectActivationEvalCommand(Command):
    """Collect activation evaluation (BLOB1) from agent."""

    target_agent_id: UUID = field(kw_only=True)  # Required - agent to collect from
    template_id: UUID = field(kw_only=True)  # Required - evaluation template

    @property
    def command_type(self) -> str:
        return "CollectActivationEval"


@dataclass(frozen=True)
class CollectDeactivationEvalCommand(Command):
    """Collect deactivation evaluation (BLOB2) from agent."""

    target_agent_id: UUID = field(kw_only=True)  # Required - agent to collect from
    template_id: UUID = field(kw_only=True)  # Required - evaluation template
    uow_id: Optional[UUID] = None

    @property
    def command_type(self) -> str:
        return "CollectDeactivationEval"


@dataclass(frozen=True)
class ValidateEvalCommand(Command):
    """Validate an evaluation against its schema."""

    submission_id: UUID = field(kw_only=True)  # Required - submission to validate

    @property
    def command_type(self) -> str:
        return "ValidateEval"


@dataclass(frozen=True)
class WriteEvalCommand(Command):
    """Write validated evaluation to target table."""

    submission_id: UUID = field(kw_only=True)  # Required - submission to write
    target_table: str = ""

    @property
    def command_type(self) -> str:
        return "WriteEval"


# ============================================================
# Command Registry
# ============================================================

COMMAND_REGISTRY: Dict[str, Type[Command]] = {
    "InitializeWorkflow": InitializeWorkflowCommand,
    "TransitionState": TransitionStateCommand,
    "FinalizeWorkflow": FinalizeWorkflowCommand,
    "SpawnOrchestrator": SpawnOrchestratorCommand,
    "SpawnManager": SpawnManagerCommand,
    "SpawnSubagent": SpawnSubagentCommand,
    "CreateUOW": CreateUOWCommand,
    "AssignWork": AssignWorkCommand,
    "ExecuteWorkItem": ExecuteWorkItemCommand,
    "CollectActivationEval": CollectActivationEvalCommand,
    "CollectDeactivationEval": CollectDeactivationEvalCommand,
    "ValidateEval": ValidateEvalCommand,
    "WriteEval": WriteEvalCommand,
}


def _work_items_from_payload(payload: dict) -> tuple:
    """Build tuple of WorkItem from payload work_items (list of dicts). Used for CreateUOW."""
    from ..domain.value_objects import CapabilitySet, ToolSet, WorkItem

    raw = payload.get("work_items") or []
    if not isinstance(raw, list):
        return ()
    out = []
    for item in raw:
        if not isinstance(item, dict):
            continue
        tier = item.get("tier")
        lambda_id = item.get("lambda_id")
        primitive_id = item.get("primitive_id")
        out.append(
            WorkItem(
                item_id=str(item.get("item_id", "")),
                title=str(item.get("title", "")),
                description=str(item.get("description", "")),
                required_skills=CapabilitySet.from_list(item.get("required_skills", []))
                if item.get("required_skills")
                else CapabilitySet.empty(),
                required_tools=ToolSet.from_list(item.get("required_tools", []))
                if item.get("required_tools")
                else ToolSet.empty(),
                suggested_role=item.get("suggested_role"),
                tier=int(tier) if tier is not None else None,
                lambda_id=int(lambda_id) if lambda_id is not None else None,
                primitive_id=str(primitive_id) if primitive_id is not None else None,
            )
        )
    return tuple(out)


def deserialize_command(
    command_type: str,
    command_id: UUID,
    instance_id: UUID,
    payload: dict | str | None,
    created_at: datetime,
) -> Command:
    """Deserialize a command from database representation."""
    cmd_class = COMMAND_REGISTRY.get(command_type)
    if cmd_class is None:
        raise ValueError(f"Unknown command type: {command_type}")

    # Normalize payload: DB may return JSONB as string; dict(str) would raise
    if payload is None:
        payload = {}
    elif isinstance(payload, str):
        payload = loads(payload) if payload.strip() else {}
    if not isinstance(payload, dict):
        payload = {}
    payload = dict(payload)

    # CreateUOW: convert inline work_items (list of dicts) to tuple of WorkItem for hashability
    if command_type == "CreateUOW" and "work_items" in payload:
        payload["work_items"] = _work_items_from_payload(payload)

    # AssignWork / ExecuteWorkItem: string UUIDs from JSON -> UUID
    for key in ("uow_id", "target_agent_id"):
        if key in payload and isinstance(payload[key], str):
            try:
                payload[key] = UUID(payload[key])
            except (TypeError, ValueError):
                pass  # Invalid UUID format; leave as string

    return cmd_class(
        command_id=command_id,
        instance_id=instance_id,
        created_at=created_at,
        **payload,
    )
