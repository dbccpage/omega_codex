"""
--- yaml
title: metrics_base
file_name: metrics_base.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/shared/metrics_base.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Base Metrics Collection for Orchestration

Provides common metrics tracking for both Sprint and Research orchestration.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime
from typing import Any, Optional

from anomalon_kernel.infrastructure.logging.structlog_adapter import get_logger

log = get_logger(__name__)


@dataclass
class PhaseMetrics:
    """Metrics for a single phase execution."""

    phase_id: str
    agent_code: str
    model_tier: int
    started_at: datetime
    completed_at: Optional[datetime] = None
    duration_seconds: float = 0.0
    status: str = "pending"

    # Execution metrics
    thinking_entries: int = 0
    tokens_input: int = 0
    tokens_output: int = 0
    api_calls: int = 0

    # Quality metrics
    issues_raised: int = 0
    issues_resolved: int = 0
    quality_score: Optional[float] = None

    # Custom metrics
    custom: dict[str, Any] = field(default_factory=dict)

    def complete(
        self,
        status: str = "completed",
        quality_score: Optional[float] = None,
    ) -> "PhaseMetrics":
        """Mark phase as complete and calculate duration."""
        self.completed_at = datetime.utcnow()
        self.duration_seconds = (self.completed_at - self.started_at).total_seconds()
        self.status = status
        self.quality_score = quality_score
        return self

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "phase_id": self.phase_id,
            "agent_code": self.agent_code,
            "model_tier": self.model_tier,
            "started_at": self.started_at.isoformat(),
            "completed_at": self.completed_at.isoformat() if self.completed_at else None,
            "duration_seconds": self.duration_seconds,
            "status": self.status,
            "thinking_entries": self.thinking_entries,
            "tokens_input": self.tokens_input,
            "tokens_output": self.tokens_output,
            "api_calls": self.api_calls,
            "issues_raised": self.issues_raised,
            "issues_resolved": self.issues_resolved,
            "quality_score": self.quality_score,
            "custom": self.custom,
        }


@dataclass
class OrchestratorMetrics:
    """Aggregate metrics for an orchestration run."""

    workflow_id: str
    workflow_type: str
    started_at: datetime
    completed_at: Optional[datetime] = None

    # Phase tracking
    phases_total: int = 0
    phases_completed: int = 0
    phases_failed: int = 0
    phases_skipped: int = 0

    # Timing
    total_duration_seconds: float = 0.0
    average_phase_duration: float = 0.0

    # Quality
    total_issues: int = 0
    critical_issues: int = 0
    issues_resolved: int = 0

    # Resource usage
    total_tokens_input: int = 0
    total_tokens_output: int = 0
    total_api_calls: int = 0

    # Per-phase metrics
    phase_metrics: dict[str, PhaseMetrics] = field(default_factory=dict)

    def add_phase_metrics(self, metrics: PhaseMetrics) -> None:
        """Add metrics for a completed phase."""
        self.phase_metrics[metrics.phase_id] = metrics

        # Update aggregates
        if metrics.status == "completed":
            self.phases_completed += 1
        elif metrics.status == "failed":
            self.phases_failed += 1
        elif metrics.status == "skipped":
            self.phases_skipped += 1

        self.total_duration_seconds += metrics.duration_seconds
        self.total_tokens_input += metrics.tokens_input
        self.total_tokens_output += metrics.tokens_output
        self.total_api_calls += metrics.api_calls
        self.total_issues += metrics.issues_raised

        # Recalculate average
        completed_phases = self.phases_completed + self.phases_failed
        if completed_phases > 0:
            self.average_phase_duration = self.total_duration_seconds / completed_phases

    def complete(self) -> "OrchestratorMetrics":
        """Mark orchestration as complete."""
        self.completed_at = datetime.utcnow()
        return self

    def get_progress_percent(self) -> int:
        """Get completion percentage."""
        if self.phases_total == 0:
            return 0
        return int((self.phases_completed / self.phases_total) * 100)

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "workflow_id": self.workflow_id,
            "workflow_type": self.workflow_type,
            "started_at": self.started_at.isoformat(),
            "completed_at": self.completed_at.isoformat() if self.completed_at else None,
            "phases_total": self.phases_total,
            "phases_completed": self.phases_completed,
            "phases_failed": self.phases_failed,
            "phases_skipped": self.phases_skipped,
            "progress_percent": self.get_progress_percent(),
            "total_duration_seconds": self.total_duration_seconds,
            "total_duration_minutes": round(self.total_duration_seconds / 60, 2),
            "average_phase_duration": round(self.average_phase_duration, 2),
            "total_issues": self.total_issues,
            "critical_issues": self.critical_issues,
            "issues_resolved": self.issues_resolved,
            "total_tokens_input": self.total_tokens_input,
            "total_tokens_output": self.total_tokens_output,
            "total_api_calls": self.total_api_calls,
            "phase_metrics": {phase_id: metrics.to_dict() for phase_id, metrics in self.phase_metrics.items()},
        }


class MetricsCollector:
    """
    Collects and manages metrics for an orchestration run.

    Usage:
        collector = MetricsCollector("PROJ-2025-001", "research")

        # Record phase start
        collector.start_phase("literature_review", "professor_bayesian", model_tier=2)

        # Record thinking/progress
        collector.record_thinking("literature_review")

        # Record completion
        collector.complete_phase(
            "literature_review",
            status="completed",
            issues_raised=2,
            quality_score=0.85
        )

        # Get summary
        summary = collector.get_summary()
    """

    def __init__(self, workflow_id: str, workflow_type: str, phases_total: int = 0):
        self.metrics = OrchestratorMetrics(
            workflow_id=workflow_id,
            workflow_type=workflow_type,
            started_at=datetime.utcnow(),
            phases_total=phases_total,
        )
        self._active_phases: dict[str, PhaseMetrics] = {}

    def start_phase(
        self,
        phase_id: str,
        agent_code: str,
        model_tier: int = 3,
    ) -> PhaseMetrics:
        """Start tracking metrics for a phase."""
        metrics = PhaseMetrics(
            phase_id=phase_id,
            agent_code=agent_code,
            model_tier=model_tier,
            started_at=datetime.utcnow(),
            status="in_progress",
        )
        self._active_phases[phase_id] = metrics
        return metrics

    def record_thinking(self, phase_id: str) -> None:
        """Record a thinking entry for a phase."""
        if phase_id in self._active_phases:
            self._active_phases[phase_id].thinking_entries += 1

    def record_tokens(self, phase_id: str, input_tokens: int = 0, output_tokens: int = 0) -> None:
        """Record token usage for a phase."""
        if phase_id in self._active_phases:
            self._active_phases[phase_id].tokens_input += input_tokens
            self._active_phases[phase_id].tokens_output += output_tokens
            self._active_phases[phase_id].api_calls += 1

    def record_issue(self, phase_id: str, critical: bool = False) -> None:
        """Record an issue raised during a phase."""
        if phase_id in self._active_phases:
            self._active_phases[phase_id].issues_raised += 1
        if critical:
            self.metrics.critical_issues += 1

    def resolve_issue(self, phase_id: str) -> None:
        """Record an issue resolution."""
        if phase_id in self._active_phases:
            self._active_phases[phase_id].issues_resolved += 1
        self.metrics.issues_resolved += 1

    def complete_phase(
        self,
        phase_id: str,
        status: str = "completed",
        quality_score: Optional[float] = None,
        custom_metrics: Optional[dict[str, Any]] = None,
    ) -> Optional[PhaseMetrics]:
        """Complete a phase and add to aggregate metrics."""
        if phase_id not in self._active_phases:
            log.warning("Attempted to complete unknown phase", phase_id=phase_id)
            return None

        metrics = self._active_phases.pop(phase_id)
        metrics.complete(status=status, quality_score=quality_score)

        if custom_metrics:
            metrics.custom.update(custom_metrics)

        self.metrics.add_phase_metrics(metrics)
        return metrics

    def complete(self) -> OrchestratorMetrics:
        """Mark the entire orchestration as complete."""
        # Complete any remaining active phases as "incomplete"
        for phase_id in list(self._active_phases.keys()):
            self.complete_phase(phase_id, status="incomplete")

        self.metrics.complete()
        return self.metrics

    def get_summary(self) -> dict[str, Any]:
        """Get a summary of current metrics."""
        return self.metrics.to_dict()

    def get_phase_metrics(self, phase_id: str) -> Optional[PhaseMetrics]:
        """Get metrics for a specific phase."""
        if phase_id in self._active_phases:
            return self._active_phases[phase_id]
        return self.metrics.phase_metrics.get(phase_id)
