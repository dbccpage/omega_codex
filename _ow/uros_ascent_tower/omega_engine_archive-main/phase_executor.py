"""
--- yaml
title: phase_executor
file_name: phase_executor.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/shared/phase_executor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Generic Phase Execution Infrastructure

Provides base classes for executing orchestration phases
with agent invocation, metrics collection, and error handling.
"""

from __future__ import annotations

import json
from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Any, Callable, Optional, TypeVar

from anomalon_kernel.infrastructure.logging.structlog_adapter import get_logger

log = get_logger(__name__)

# Type variable for phase enum
P = TypeVar("P", bound=Enum)


class PhaseStatus(str, Enum):
    """Status for each phase."""

    PENDING = "pending"
    IN_PROGRESS = "in_progress"
    COMPLETED = "completed"
    FAILED = "failed"
    BLOCKED = "blocked"
    SKIPPED = "skipped"


@dataclass
class PhaseConfig:
    """
    Configuration for an orchestration phase.

    This is a generic config that works for both SDLC and Research phases.
    """

    phase_id: str
    phase_name: str
    agent_code: str
    model_tier: int
    output_file: str
    description: str
    inputs: list[str] = field(default_factory=list)
    timeout_seconds: int = 600
    retry_count: int = 1
    parallel_capable: bool = False
    dependencies: list[str] = field(default_factory=list)
    metadata: dict[str, Any] = field(default_factory=dict)


@dataclass
class PhaseResult:
    """
    Result from executing an orchestration phase.

    Captures execution details, outputs, and metrics.
    """

    phase_id: str
    status: PhaseStatus
    agent_code: str
    started_at: datetime
    completed_at: Optional[datetime] = None
    duration_seconds: float = 0.0
    output_file: Optional[str] = None
    output_data: Optional[dict[str, Any]] = None
    thinking_log: list[str] = field(default_factory=list)
    metrics: dict[str, Any] = field(default_factory=dict)
    issues: list[str] = field(default_factory=list)
    handoff_notes: Optional[str] = None
    error_message: Optional[str] = None
    retry_count: int = 0

    def mark_complete(
        self,
        status: PhaseStatus = PhaseStatus.COMPLETED,
        output_file: Optional[str] = None,
        output_data: Optional[dict[str, Any]] = None,
        metrics: Optional[dict[str, Any]] = None,
        issues: Optional[list[str]] = None,
        handoff_notes: Optional[str] = None,
    ) -> "PhaseResult":
        """Mark the phase as complete with results."""
        self.completed_at = datetime.utcnow()
        self.duration_seconds = (self.completed_at - self.started_at).total_seconds()
        self.status = status
        self.output_file = output_file or self.output_file
        self.output_data = output_data
        self.metrics = metrics or self.metrics
        self.issues = issues or self.issues
        self.handoff_notes = handoff_notes
        return self

    def mark_failed(self, error_message: str) -> "PhaseResult":
        """Mark the phase as failed."""
        self.completed_at = datetime.utcnow()
        self.duration_seconds = (self.completed_at - self.started_at).total_seconds()
        self.status = PhaseStatus.FAILED
        self.error_message = error_message
        return self

    def add_thinking(self, message: str) -> None:
        """Add a thinking log entry."""
        self.thinking_log.append(message)

    def add_issue(self, issue: str) -> None:
        """Add an issue."""
        self.issues.append(issue)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "phase_id": self.phase_id,
            "status": self.status.value,
            "agent_code": self.agent_code,
            "started_at": self.started_at.isoformat(),
            "completed_at": self.completed_at.isoformat() if self.completed_at else None,
            "duration_seconds": self.duration_seconds,
            "output_file": self.output_file,
            "output_data": self.output_data,
            "thinking_log": self.thinking_log,
            "metrics": self.metrics,
            "issues": self.issues,
            "handoff_notes": self.handoff_notes,
            "error_message": self.error_message,
            "retry_count": self.retry_count,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "PhaseResult":
        """Deserialize from dictionary."""
        return cls(
            phase_id=data["phase_id"],
            status=PhaseStatus(data["status"]),
            agent_code=data["agent_code"],
            started_at=datetime.fromisoformat(data["started_at"]),
            completed_at=(datetime.fromisoformat(data["completed_at"]) if data.get("completed_at") else None),
            duration_seconds=data.get("duration_seconds", 0.0),
            output_file=data.get("output_file"),
            output_data=data.get("output_data"),
            thinking_log=data.get("thinking_log", []),
            metrics=data.get("metrics", {}),
            issues=data.get("issues", []),
            handoff_notes=data.get("handoff_notes"),
            error_message=data.get("error_message"),
            retry_count=data.get("retry_count", 0),
        )


@dataclass
class OrchestrationState:
    """
    Base state for any orchestration workflow.

    Tracks the current phase, results, and overall status.
    """

    workflow_id: str
    workflow_type: str  # "sprint", "research", "peer_review"
    current_phase: str
    status: str  # "pending", "in_progress", "complete", "failed"
    started_at: datetime
    completed_at: Optional[datetime] = None
    phase_results: dict[str, PhaseResult] = field(default_factory=dict)
    issues: list[str] = field(default_factory=list)
    metadata: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        """Serialize state to dict for persistence."""
        return {
            "workflow_id": self.workflow_id,
            "workflow_type": self.workflow_type,
            "current_phase": self.current_phase,
            "status": self.status,
            "started_at": self.started_at.isoformat(),
            "completed_at": self.completed_at.isoformat() if self.completed_at else None,
            "phase_results": {phase: result.to_dict() for phase, result in self.phase_results.items()},
            "issues": self.issues,
            "metadata": self.metadata,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "OrchestrationState":
        """Deserialize state from dict."""
        state = cls(
            workflow_id=data["workflow_id"],
            workflow_type=data["workflow_type"],
            current_phase=data["current_phase"],
            status=data["status"],
            started_at=datetime.fromisoformat(data["started_at"]),
            completed_at=(datetime.fromisoformat(data["completed_at"]) if data.get("completed_at") else None),
            issues=data.get("issues", []),
            metadata=data.get("metadata", {}),
        )
        for phase, result_data in data.get("phase_results", {}).items():
            state.phase_results[phase] = PhaseResult.from_dict(result_data)
        return state


class PhaseExecutor(ABC):
    """
    Base class for phase execution.

    Handles common concerns like:
    - State management
    - Callbacks for progress reporting
    - Output file management
    - Error handling and retries
    """

    def __init__(
        self,
        workflow_id: str,
        workflow_type: str,
        output_dir: Path,
    ):
        self.workflow_id = workflow_id
        self.workflow_type = workflow_type
        self.output_dir = Path(output_dir)
        self.state: Optional[OrchestrationState] = None

        # Callbacks
        self._on_phase_start: Optional[Callable[[PhaseConfig], None]] = None
        self._on_thinking: Optional[Callable[[str], None]] = None
        self._on_phase_complete: Optional[Callable[[PhaseResult], None]] = None
        self._on_issue: Optional[Callable[[str], None]] = None

    @abstractmethod
    def get_phase_configs(self) -> list[PhaseConfig]:
        """Get all phase configurations in order."""

    @abstractmethod
    def get_initial_phase(self) -> str:
        """Get the initial phase ID."""

    def initialize(self) -> OrchestrationState:
        """Initialize a new orchestration run."""
        self.output_dir.mkdir(parents=True, exist_ok=True)

        self.state = OrchestrationState(
            workflow_id=self.workflow_id,
            workflow_type=self.workflow_type,
            current_phase=self.get_initial_phase(),
            status="in_progress",
            started_at=datetime.utcnow(),
        )

        self.save_state()
        log.info(
            "Orchestration initialized",
            workflow_id=self.workflow_id,
            workflow_type=self.workflow_type,
        )
        return self.state

    def save_state(self) -> None:
        """Persist current state to file."""
        if not self.state:
            return

        state_file = self.output_dir / f"{self.workflow_type}_state.json"
        with open(state_file, "w") as f:
            json.dump(self.state.to_dict(), f, indent=2)

        log.debug("State saved", file=str(state_file))

    def load_state(self) -> Optional[OrchestrationState]:
        """Load state from file if it exists."""
        state_file = self.output_dir / f"{self.workflow_type}_state.json"
        if not state_file.exists():
            return None

        try:
            with open(state_file) as f:
                data = json.load(f)
            self.state = OrchestrationState.from_dict(data)
        except (json.JSONDecodeError, KeyError, TypeError, ValueError) as e:
            log.warning("Failed to load state file", file=str(state_file), error=str(e))
            return None

        log.info(
            "State loaded",
            workflow_id=self.state.workflow_id,
            current_phase=self.state.current_phase,
        )
        return self.state

    def start_phase(self, config: PhaseConfig) -> PhaseResult:
        """Start a phase execution."""
        result = PhaseResult(
            phase_id=config.phase_id,
            status=PhaseStatus.IN_PROGRESS,
            agent_code=config.agent_code,
            started_at=datetime.utcnow(),
        )

        if self.state:
            self.state.current_phase = config.phase_id
            self.state.phase_results[config.phase_id] = result
            self.save_state()

        if self._on_phase_start:
            self._on_phase_start(config)

        log.info(
            "Phase started",
            phase_id=config.phase_id,
            agent_code=config.agent_code,
        )

        return result

    def complete_phase(self, result: PhaseResult) -> PhaseResult:
        """Complete a phase execution."""
        if self.state:
            self.state.phase_results[result.phase_id] = result

            # Track issues at workflow level
            if result.issues:
                self.state.issues.extend(result.issues)
                for issue in result.issues:
                    if self._on_issue:
                        self._on_issue(issue)

            self.save_state()

        if self._on_phase_complete:
            self._on_phase_complete(result)

        log.info(
            "Phase completed",
            phase_id=result.phase_id,
            status=result.status.value,
            duration_seconds=result.duration_seconds,
        )

        return result

    def add_thinking(self, message: str) -> None:
        """Add a thinking log message for the current phase."""
        if self.state and self.state.current_phase:
            phase_id = self.state.current_phase
            if phase_id in self.state.phase_results:
                self.state.phase_results[phase_id].add_thinking(message)

        if self._on_thinking:
            self._on_thinking(message)

    def mark_complete(self) -> None:
        """Mark the entire orchestration as complete."""
        if self.state:
            self.state.status = "complete"
            self.state.completed_at = datetime.utcnow()
            self.save_state()

            log.info(
                "Orchestration complete",
                workflow_id=self.workflow_id,
                workflow_type=self.workflow_type,
            )

    def mark_failed(self, reason: str) -> None:
        """Mark orchestration as failed."""
        if self.state:
            self.state.status = "failed"
            self.state.issues.append(f"Orchestration failed: {reason}")
            self.state.completed_at = datetime.utcnow()
            self.save_state()

            log.error(
                "Orchestration failed",
                workflow_id=self.workflow_id,
                reason=reason,
            )

    def get_progress_summary(self) -> dict[str, Any]:
        """Get a summary of orchestration progress."""
        if not self.state:
            return {"status": "not_started"}

        phases = self.get_phase_configs()
        completed = sum(
            1
            for p in phases
            if p.phase_id in self.state.phase_results
            and self.state.phase_results[p.phase_id].status == PhaseStatus.COMPLETED
        )

        return {
            "workflow_id": self.workflow_id,
            "workflow_type": self.workflow_type,
            "status": self.state.status,
            "current_phase": self.state.current_phase,
            "phases_completed": completed,
            "phases_total": len(phases),
            "progress_percent": int((completed / len(phases)) * 100) if phases else 0,
            "started_at": self.state.started_at.isoformat(),
            "issues_count": len(self.state.issues),
        }

    def write_output(self, filename: str, data: dict[str, Any]) -> Path:
        """Write output data to file."""
        output_path = self.output_dir / filename
        with open(output_path, "w") as f:
            json.dump(data, f, indent=2)
        return output_path

    def read_input(self, filename: str) -> Optional[dict[str, Any]]:
        """Read input data from file."""
        input_path = self.output_dir / filename
        if not input_path.exists():
            return None
        with open(input_path) as f:
            return json.load(f)

    # Callback setters
    def on_phase_start(self, callback: Callable[[PhaseConfig], None]) -> "PhaseExecutor":
        """Set callback for phase start events."""
        self._on_phase_start = callback
        return self

    def on_thinking(self, callback: Callable[[str], None]) -> "PhaseExecutor":
        """Set callback for thinking log entries."""
        self._on_thinking = callback
        return self

    def on_phase_complete(self, callback: Callable[[PhaseResult], None]) -> "PhaseExecutor":
        """Set callback for phase completion events."""
        self._on_phase_complete = callback
        return self

    def on_issue(self, callback: Callable[[str], None]) -> "PhaseExecutor":
        """Set callback for issue events."""
        self._on_issue = callback
        return self
