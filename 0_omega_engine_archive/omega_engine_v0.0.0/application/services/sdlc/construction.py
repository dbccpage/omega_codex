"""
--- yaml
title: construction
file_name: construction.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/construction.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Sprint Construction Orchestrator - Pre-sprint planning and document assembly

Manages the sprint construction pipeline:
  triage -> architecture -> task_breakdown -> estimation -> test_strategy -> review -> approval

This phase runs BEFORE the sprint execution workflow (development -> testing -> review -> done).
Each stage is handled by a specific agent from the SADC council:
- triage: product_owner_sadc
- architecture: sprint_architect_sadc
- task_breakdown: team_leader_fullstack
- estimation: sprint_architect_sadc
- test_strategy: tester_sadc
- review: reviewer_sadc
- approval: scrum_master_sadc
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Any, Callable, Optional

from anomalon_kernel.infrastructure.logging.structlog_adapter import get_logger

log = get_logger(__name__)


class ConstructionPhase(str, Enum):
    """Sprint construction phases."""

    TRIAGE = "triage"
    ARCHITECTURE = "architecture"
    TASK_BREAKDOWN = "task_breakdown"
    ESTIMATION = "estimation"
    TEST_STRATEGY = "test_strategy"
    REVIEW = "review"
    APPROVAL = "approval"
    COMPLETE = "complete"


class PhaseStatus(str, Enum):
    """Status for each phase."""

    PENDING = "pending"
    IN_PROGRESS = "in_progress"
    COMPLETED = "completed"
    FAILED = "failed"
    BLOCKED = "blocked"


@dataclass
class PhaseConfig:
    """Configuration for a construction phase."""

    phase: ConstructionPhase
    agent_code: str
    model_tier: int
    output_file: str
    description: str
    inputs: list[str] = field(default_factory=list)


# Phase configurations with agent assignments from SADC
CONSTRUCTION_PHASES: list[PhaseConfig] = [
    PhaseConfig(
        phase=ConstructionPhase.TRIAGE,
        agent_code="product_owner_sadc",
        model_tier=2,
        output_file="01_triage.json",
        description="Select backlog items, define priorities, write user stories",
        inputs=["backlog/*.md", "previous_sprints/*/sprint.json"],
    ),
    PhaseConfig(
        phase=ConstructionPhase.ARCHITECTURE,
        agent_code="sprint_architect_sadc",
        model_tier=2,
        output_file="02_architecture.json",
        description="Design technical approach, identify dependencies, assess risks",
        inputs=["01_triage.json", "codebase_analysis/"],
    ),
    PhaseConfig(
        phase=ConstructionPhase.TASK_BREAKDOWN,
        agent_code="team_leader_fullstack",
        model_tier=3,
        output_file="03_tasks.json",
        description="Break epics into tasks, assign agents, define acceptance criteria",
        inputs=["02_architecture.json", "agent_roster.json"],
    ),
    PhaseConfig(
        phase=ConstructionPhase.ESTIMATION,
        agent_code="sprint_architect_sadc",
        model_tier=2,
        output_file="04_estimated.json",
        description="Estimate story points, predict difficulty, apply Bayesian calibration",
        inputs=["03_tasks.json", "historical_predictions.json"],
    ),
    PhaseConfig(
        phase=ConstructionPhase.TEST_STRATEGY,
        agent_code="tester_sadc",
        model_tier=3,
        output_file="05_tests.json",
        description="Define test strategy, set coverage targets, identify integration needs",
        inputs=["04_estimated.json"],
    ),
    PhaseConfig(
        phase=ConstructionPhase.REVIEW,
        agent_code="reviewer_sadc",
        model_tier=3,
        output_file="06_reviewed.json",
        description="Review completeness, check Frankfurt alignment, validate estimates",
        inputs=["05_tests.json"],
    ),
    PhaseConfig(
        phase=ConstructionPhase.APPROVAL,
        agent_code="scrum_master_sadc",
        model_tier=2,
        output_file="sprint.json",
        description="Final approval, capacity validation, sprint commitment",
        inputs=["06_reviewed.json", "team_capacity.json"],
    ),
]


@dataclass
class PhaseResult:
    """Result from executing a construction phase."""

    phase: ConstructionPhase
    status: PhaseStatus
    agent_code: str
    started_at: datetime
    completed_at: Optional[datetime] = None
    duration_seconds: float = 0.0
    output_file: Optional[str] = None
    thinking_log: list[str] = field(default_factory=list)
    metrics: dict[str, Any] = field(default_factory=dict)
    issues: list[str] = field(default_factory=list)
    handoff_notes: Optional[str] = None


@dataclass
class ConstructionState:
    """Current state of sprint construction."""

    sprint_code: str
    current_phase: ConstructionPhase
    status: str
    started_at: datetime
    phase_results: dict[str, PhaseResult] = field(default_factory=dict)
    issues: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        """Serialize state to dict for persistence."""
        return {
            "sprint_code": self.sprint_code,
            "current_phase": self.current_phase.value,
            "status": self.status,
            "started_at": self.started_at.isoformat(),
            "phase_results": {
                phase: {
                    "phase": result.phase.value,
                    "status": result.status.value,
                    "agent_code": result.agent_code,
                    "started_at": result.started_at.isoformat(),
                    "completed_at": (result.completed_at.isoformat() if result.completed_at else None),
                    "duration_seconds": result.duration_seconds,
                    "output_file": result.output_file,
                    "thinking_log": result.thinking_log,
                    "metrics": result.metrics,
                    "issues": result.issues,
                    "handoff_notes": result.handoff_notes,
                }
                for phase, result in self.phase_results.items()
            },
            "issues": self.issues,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "ConstructionState":
        """Deserialize state from dict."""
        state = cls(
            sprint_code=data["sprint_code"],
            current_phase=ConstructionPhase(data["current_phase"]),
            status=data["status"],
            started_at=datetime.fromisoformat(data["started_at"]),
            issues=data.get("issues", []),
        )
        for phase, result_data in data.get("phase_results", {}).items():
            state.phase_results[phase] = PhaseResult(
                phase=ConstructionPhase(result_data["phase"]),
                status=PhaseStatus(result_data["status"]),
                agent_code=result_data["agent_code"],
                started_at=datetime.fromisoformat(result_data["started_at"]),
                completed_at=(
                    datetime.fromisoformat(result_data["completed_at"]) if result_data.get("completed_at") else None
                ),
                duration_seconds=result_data.get("duration_seconds", 0.0),
                output_file=result_data.get("output_file"),
                thinking_log=result_data.get("thinking_log", []),
                metrics=result_data.get("metrics", {}),
                issues=result_data.get("issues", []),
                handoff_notes=result_data.get("handoff_notes"),
            )
        return state


# Type alias for phase callbacks
PhaseCallback = Callable[[PhaseConfig, ConstructionState], PhaseResult]


class SprintConstructionOrchestrator:
    """
    Orchestrates the sprint construction pipeline.

    Each phase is executed by a specific SADC agent, with handoffs
    between phases. Progress is displayed in the CLI and metrics
    are collected for analysis.

    Usage:
        orchestrator = SprintConstructionOrchestrator(
            sprint_code="032",
            output_dir=Path("./sprints/032/sprint_construction")
        )

        # Execute all phases
        result = await orchestrator.run()

        # Or resume from saved state
        orchestrator.load_state()
        result = await orchestrator.run()
    """

    def __init__(
        self,
        sprint_code: str,
        output_dir: Path,
        backlog_dir: Optional[Path] = None,
    ):
        self.sprint_code = sprint_code
        self.output_dir = Path(output_dir)
        self.backlog_dir = backlog_dir or Path("./backlog")

        # State tracking
        self.state: Optional[ConstructionState] = None
        self._phase_configs = {p.phase: p for p in CONSTRUCTION_PHASES}

        # Callbacks for phase execution (to be set by CLI)
        self._on_phase_start: Optional[Callable[[PhaseConfig], None]] = None
        self._on_thinking: Optional[Callable[[str], None]] = None
        self._on_phase_complete: Optional[Callable[[PhaseResult], None]] = None
        self._on_issue: Optional[Callable[[str], None]] = None

    def get_phase_config(self, phase: ConstructionPhase) -> PhaseConfig:
        """Get configuration for a specific phase."""
        return self._phase_configs[phase]

    def get_phase_order(self) -> list[ConstructionPhase]:
        """Get phases in execution order."""
        return [p.phase for p in CONSTRUCTION_PHASES]

    def get_next_phase(self, current: ConstructionPhase) -> Optional[ConstructionPhase]:
        """Get the next phase after the current one."""
        phases = self.get_phase_order()
        try:
            idx = phases.index(current)
            if idx < len(phases) - 1:
                return phases[idx + 1]
        except ValueError:
            pass
        return None

    def initialize(self) -> ConstructionState:
        """Initialize a new construction run."""
        self.output_dir.mkdir(parents=True, exist_ok=True)

        self.state = ConstructionState(
            sprint_code=self.sprint_code,
            current_phase=ConstructionPhase.TRIAGE,
            status="in_progress",
            started_at=datetime.utcnow(),
        )

        self.save_state()
        log.info(
            "Sprint construction initialized",
            sprint_code=self.sprint_code,
            output_dir=str(self.output_dir),
        )
        return self.state

    def save_state(self) -> None:
        """Persist current state to file."""
        if not self.state:
            return

        state_file = self.output_dir / "construction_state.json"
        with open(state_file, "w") as f:
            json.dump(self.state.to_dict(), f, indent=2)

        log.debug("State saved", file=str(state_file))

    def load_state(self) -> Optional[ConstructionState]:
        """Load state from file if it exists."""
        state_file = self.output_dir / "construction_state.json"
        if not state_file.exists():
            return None

        with open(state_file) as f:
            data = json.load(f)

        self.state = ConstructionState.from_dict(data)
        log.info(
            "State loaded",
            sprint_code=self.state.sprint_code,
            current_phase=self.state.current_phase.value,
        )
        return self.state

    def start_phase(self, phase: ConstructionPhase) -> PhaseResult:
        """Start a construction phase."""
        config = self.get_phase_config(phase)

        result = PhaseResult(
            phase=phase,
            status=PhaseStatus.IN_PROGRESS,
            agent_code=config.agent_code,
            started_at=datetime.utcnow(),
        )

        if self.state:
            self.state.current_phase = phase
            self.state.phase_results[phase.value] = result
            self.save_state()

        if self._on_phase_start:
            self._on_phase_start(config)

        log.info(
            "Phase started",
            phase=phase.value,
            agent_code=config.agent_code,
        )

        return result

    def add_thinking(self, message: str) -> None:
        """Add a thinking log message for the current phase."""
        if self.state and self.state.current_phase:
            phase_key = self.state.current_phase.value
            if phase_key in self.state.phase_results:
                self.state.phase_results[phase_key].thinking_log.append(message)

        if self._on_thinking:
            self._on_thinking(message)

    def complete_phase(
        self,
        phase: ConstructionPhase,
        status: PhaseStatus,
        output_file: Optional[str] = None,
        metrics: Optional[dict[str, Any]] = None,
        issues: Optional[list[str]] = None,
        handoff_notes: Optional[str] = None,
    ) -> PhaseResult:
        """Complete a construction phase."""
        if not self.state or phase.value not in self.state.phase_results:
            raise ValueError(f"Phase {phase.value} not started")

        result = self.state.phase_results[phase.value]
        result.status = status
        result.completed_at = datetime.utcnow()
        result.duration_seconds = (result.completed_at - result.started_at).total_seconds()
        result.output_file = output_file
        result.metrics = metrics or {}
        result.issues = issues or []
        result.handoff_notes = handoff_notes

        # Track issues at construction level too
        if issues:
            self.state.issues.extend(issues)
            for issue in issues:
                if self._on_issue:
                    self._on_issue(issue)

        self.save_state()

        if self._on_phase_complete:
            self._on_phase_complete(result)

        log.info(
            "Phase completed",
            phase=phase.value,
            status=status.value,
            duration_seconds=result.duration_seconds,
        )

        return result

    def advance_to_next_phase(self) -> Optional[ConstructionPhase]:
        """Advance to the next phase in the pipeline."""
        if not self.state:
            return None

        next_phase = self.get_next_phase(self.state.current_phase)
        if next_phase:
            self.state.current_phase = next_phase
            self.save_state()
            log.info("Advanced to next phase", phase=next_phase.value)

        return next_phase

    def mark_construction_complete(self) -> None:
        """Mark the entire construction as complete."""
        if self.state:
            self.state.status = "complete"
            self.state.current_phase = ConstructionPhase.COMPLETE
            self.save_state()

            log.info(
                "Sprint construction complete",
                sprint_code=self.sprint_code,
            )

    def mark_construction_failed(self, reason: str) -> None:
        """Mark construction as failed."""
        if self.state:
            self.state.status = "failed"
            self.state.issues.append(f"Construction failed: {reason}")
            self.save_state()

            log.error(
                "Sprint construction failed",
                sprint_code=self.sprint_code,
                reason=reason,
            )

    def get_progress_summary(self) -> dict[str, Any]:
        """Get a summary of construction progress."""
        if not self.state:
            return {"status": "not_started"}

        phases = self.get_phase_order()
        completed = sum(
            1
            for p in phases
            if p.value in self.state.phase_results and self.state.phase_results[p.value].status == PhaseStatus.COMPLETED
        )

        return {
            "sprint_code": self.sprint_code,
            "status": self.state.status,
            "current_phase": self.state.current_phase.value,
            "phases_completed": completed,
            "phases_total": len(phases),
            "progress_percent": int((completed / len(phases)) * 100),
            "started_at": self.state.started_at.isoformat(),
            "issues_count": len(self.state.issues),
        }

    def get_metrics_report(self) -> dict[str, Any]:
        """Generate a metrics report for all phases."""
        if not self.state:
            return {}

        phase_metrics = []
        total_duration = 0.0

        for phase in self.get_phase_order():
            if phase.value in self.state.phase_results:
                result = self.state.phase_results[phase.value]
                config = self.get_phase_config(phase)

                phase_metrics.append(
                    {
                        "phase": phase.value,
                        "agent_code": result.agent_code,
                        "model_tier": config.model_tier,
                        "status": result.status.value,
                        "duration_seconds": result.duration_seconds,
                        "thinking_entries": len(result.thinking_log),
                        "issues": result.issues,
                        "metrics": result.metrics,
                    }
                )
                total_duration += result.duration_seconds

        return {
            "sprint_code": self.sprint_code,
            "construction_status": self.state.status,
            "total_duration_seconds": total_duration,
            "total_duration_minutes": round(total_duration / 60, 2),
            "phases": phase_metrics,
            "issues": self.state.issues,
            "started_at": self.state.started_at.isoformat(),
            "current_phase": self.state.current_phase.value,
        }

    # Callback setters for CLI integration
    def on_phase_start(self, callback: Callable[[PhaseConfig], None]) -> "SprintConstructionOrchestrator":
        """Set callback for phase start events."""
        self._on_phase_start = callback
        return self

    def on_thinking(self, callback: Callable[[str], None]) -> "SprintConstructionOrchestrator":
        """Set callback for thinking log entries."""
        self._on_thinking = callback
        return self

    def on_phase_complete(self, callback: Callable[[PhaseResult], None]) -> "SprintConstructionOrchestrator":
        """Set callback for phase completion events."""
        self._on_phase_complete = callback
        return self

    def on_issue(self, callback: Callable[[str], None]) -> "SprintConstructionOrchestrator":
        """Set callback for issue events."""
        self._on_issue = callback
        return self
