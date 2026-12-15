"""
--- yaml
title: metrics
file_name: metrics.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/learning/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Graduation Metrics Tracking.

Tracks cost savings, token reduction, and other metrics from pattern graduation.

Sprint 029 - STORY-029-005: Graduation metrics tracking
"""

import threading
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any

import structlog

from anomalon_kernel.infrastructure.configuration.config_service import ConfigService

logger = structlog.get_logger()

# Token pricing (approximate Anthropic pricing as of 2025)
PRICING = {
    "claude-3-opus": {"input": 15.0 / 1_000_000, "output": 75.0 / 1_000_000},
    "claude-3-sonnet": {"input": 3.0 / 1_000_000, "output": 15.0 / 1_000_000},
    "claude-3-haiku": {"input": 0.25 / 1_000_000, "output": 1.25 / 1_000_000},
    "claude-3-5-sonnet": {"input": 3.0 / 1_000_000, "output": 15.0 / 1_000_000},
    "claude-opus-4": {"input": 15.0 / 1_000_000, "output": 75.0 / 1_000_000},
    "default": {"input": 3.0 / 1_000_000, "output": 15.0 / 1_000_000},
}


def _get_default_model() -> str:
    try:
        return ConfigService().get_anthropic_model()
    except Exception:
        return "claude-3-sonnet"


@dataclass
class GraduationMetrics:
    """Metrics for a graduated pattern."""

    pattern_signature: str
    task_type: str
    graduated_at: datetime
    total_executions: int = 0
    successful_executions: int = 0
    failed_executions: int = 0
    total_tokens_saved: int = 0
    total_cost_saved: float = 0.0
    total_latency_saved_ms: int = 0
    avg_pre_graduation_tokens: int = 0
    avg_pre_graduation_latency_ms: int = 0
    original_model: str = field(default_factory=_get_default_model)


@dataclass
class GlobalMetrics:
    """Global metrics across all graduated patterns."""

    patterns_graduated: int = 0
    total_executions: int = 0
    total_tokens_saved: int = 0
    total_cost_saved: float = 0.0
    total_latency_saved_ms: int = 0
    since: datetime = field(default_factory=lambda: datetime.now(timezone.utc))


class MetricsTracker:
    """Tracks graduation metrics for cost/performance analysis.

    Example:
        tracker = MetricsTracker()

        # Record a graduation event
        tracker.record_graduation(
            pattern_signature="abc123",
            task_type="file_read",
            avg_tokens=1500,
            avg_latency_ms=500,
            model="claude-3-sonnet",
        )

        # Record execution of graduated handler
        tracker.record_execution(
            pattern_signature="abc123",
            success=True,
        )

        # Get summary
        summary = tracker.get_summary()
    """

    def __init__(self) -> None:
        """Initialize the metrics tracker."""
        self._pattern_metrics: dict[str, GraduationMetrics] = {}
        self._global_metrics = GlobalMetrics()

    def record_graduation(
        self,
        pattern_signature: str,
        task_type: str,
        avg_tokens: int,
        avg_latency_ms: int,
        model: str | None = None,
    ) -> None:
        """Record a pattern graduation event.

        Args:
            pattern_signature: Unique pattern identifier
            task_type: Type of task
            avg_tokens: Average tokens per execution pre-graduation
            avg_latency_ms: Average latency pre-graduation
            model: Model used pre-graduation
        """
        model = model or _get_default_model()
        self._pattern_metrics[pattern_signature] = GraduationMetrics(
            pattern_signature=pattern_signature,
            task_type=task_type,
            graduated_at=datetime.now(timezone.utc),
            avg_pre_graduation_tokens=avg_tokens,
            avg_pre_graduation_latency_ms=avg_latency_ms,
            original_model=model,
        )
        self._global_metrics.patterns_graduated += 1

        logger.info(
            "graduation_recorded",
            pattern=pattern_signature,
            task_type=task_type,
            avg_tokens=avg_tokens,
            model=model,
        )

    def record_execution(
        self,
        pattern_signature: str,
        success: bool,
        latency_ms: int = 0,
    ) -> dict[str, Any] | None:
        """Record an execution of a graduated handler.

        Args:
            pattern_signature: Pattern that was executed
            success: Whether execution was successful
            latency_ms: Actual latency of graduated handler

        Returns:
            Metrics update or None if pattern not found
        """
        metrics = self._pattern_metrics.get(pattern_signature)
        if not metrics:
            return None

        metrics.total_executions += 1
        self._global_metrics.total_executions += 1

        if success:
            metrics.successful_executions += 1

            # Calculate savings
            tokens_saved = metrics.avg_pre_graduation_tokens
            latency_saved = max(0, metrics.avg_pre_graduation_latency_ms - latency_ms)

            # Calculate cost savings
            pricing = PRICING.get(metrics.original_model, PRICING["default"])
            # Assume 50/50 split input/output tokens
            input_cost = (tokens_saved * 0.5) * pricing["input"]
            output_cost = (tokens_saved * 0.5) * pricing["output"]
            cost_saved = input_cost + output_cost

            # Update metrics
            metrics.total_tokens_saved += tokens_saved
            metrics.total_cost_saved += cost_saved
            metrics.total_latency_saved_ms += latency_saved

            # Update global
            self._global_metrics.total_tokens_saved += tokens_saved
            self._global_metrics.total_cost_saved += cost_saved
            self._global_metrics.total_latency_saved_ms += latency_saved

            # Update global
            self._global_metrics.total_tokens_saved += tokens_saved
            self._global_metrics.total_cost_saved += cost_saved
            self._global_metrics.total_latency_saved_ms += latency_saved

            return {
                "tokens_saved": tokens_saved,
                "cost_saved": cost_saved,
                "latency_saved_ms": latency_saved,
            }
        else:
            metrics.failed_executions += 1
            return {"tokens_saved": 0, "cost_saved": 0.0, "latency_saved_ms": 0}

    def get_pattern_metrics(self, pattern_signature: str) -> GraduationMetrics | None:
        """Get metrics for a specific pattern."""
        return self._pattern_metrics.get(pattern_signature)

    def get_global_metrics(self) -> GlobalMetrics:
        """Get global metrics summary."""
        return self._global_metrics

    def get_summary(self) -> dict[str, Any]:
        """Get a summary of all metrics.

        Returns:
            Summary dict with global and per-pattern metrics
        """
        pattern_summaries = []
        for sig, metrics in self._pattern_metrics.items():
            success_rate = (
                metrics.successful_executions / metrics.total_executions if metrics.total_executions > 0 else 0.0
            )
            pattern_summaries.append(
                {
                    "pattern_signature": sig,
                    "task_type": metrics.task_type,
                    "graduated_at": metrics.graduated_at.isoformat(),
                    "total_executions": metrics.total_executions,
                    "success_rate": f"{success_rate:.2%}",
                    "total_tokens_saved": metrics.total_tokens_saved,
                    "total_cost_saved": f"${metrics.total_cost_saved:.4f}",
                    "total_latency_saved_ms": metrics.total_latency_saved_ms,
                }
            )

        return {
            "global": {
                "patterns_graduated": self._global_metrics.patterns_graduated,
                "total_executions": self._global_metrics.total_executions,
                "total_tokens_saved": self._global_metrics.total_tokens_saved,
                "total_cost_saved": f"${self._global_metrics.total_cost_saved:.4f}",
                "total_latency_saved_ms": self._global_metrics.total_latency_saved_ms,
                "tracking_since": self._global_metrics.since.isoformat(),
            },
            "patterns": pattern_summaries,
        }

    def to_dict(self) -> dict[str, Any]:
        """Serialize metrics to dict for persistence."""
        return {
            "global": {
                "patterns_graduated": self._global_metrics.patterns_graduated,
                "total_executions": self._global_metrics.total_executions,
                "total_tokens_saved": self._global_metrics.total_tokens_saved,
                "total_cost_saved": self._global_metrics.total_cost_saved,
                "total_latency_saved_ms": self._global_metrics.total_latency_saved_ms,
                "since": self._global_metrics.since.isoformat(),
            },
            "patterns": {
                sig: {
                    "task_type": m.task_type,
                    "graduated_at": m.graduated_at.isoformat(),
                    "total_executions": m.total_executions,
                    "successful_executions": m.successful_executions,
                    "failed_executions": m.failed_executions,
                    "total_tokens_saved": m.total_tokens_saved,
                    "total_cost_saved": m.total_cost_saved,
                    "total_latency_saved_ms": m.total_latency_saved_ms,
                    "avg_pre_graduation_tokens": m.avg_pre_graduation_tokens,
                    "avg_pre_graduation_latency_ms": m.avg_pre_graduation_latency_ms,
                    "original_model": m.original_model,
                }
                for sig, m in self._pattern_metrics.items()
            },
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "MetricsTracker":
        """Deserialize metrics from dict."""
        tracker = cls()

        global_data = data.get("global", {})
        tracker._global_metrics = GlobalMetrics(
            patterns_graduated=global_data.get("patterns_graduated", 0),
            total_executions=global_data.get("total_executions", 0),
            total_tokens_saved=global_data.get("total_tokens_saved", 0),
            total_cost_saved=global_data.get("total_cost_saved", 0.0),
            total_latency_saved_ms=global_data.get("total_latency_saved_ms", 0),
            since=datetime.fromisoformat(global_data["since"])
            if "since" in global_data
            else datetime.now(timezone.utc),
        )

        for sig, pdata in data.get("patterns", {}).items():
            tracker._pattern_metrics[sig] = GraduationMetrics(
                pattern_signature=sig,
                task_type=pdata["task_type"],
                graduated_at=datetime.fromisoformat(pdata["graduated_at"]),
                total_executions=pdata.get("total_executions", 0),
                successful_executions=pdata.get("successful_executions", 0),
                failed_executions=pdata.get("failed_executions", 0),
                total_tokens_saved=pdata.get("total_tokens_saved", 0),
                total_cost_saved=pdata.get("total_cost_saved", 0.0),
                total_latency_saved_ms=pdata.get("total_latency_saved_ms", 0),
                avg_pre_graduation_tokens=pdata.get("avg_pre_graduation_tokens", 0),
                avg_pre_graduation_latency_ms=pdata.get("avg_pre_graduation_latency_ms", 0),
                original_model=pdata.get("original_model", _get_default_model()),
            )

        return tracker


# Global tracker instance
_tracker: MetricsTracker | None = None
_tracker_lock = threading.Lock()


def get_metrics_tracker() -> MetricsTracker:
    """Get the global metrics tracker."""
    global _tracker
    if _tracker is None:  # Fast path (no lock)
        with _tracker_lock:
            if _tracker is None:  # Double-check under lock
                _tracker = MetricsTracker()
    return _tracker


def calculate_cost(tokens_in: int, tokens_out: int, model: str = "default") -> float:
    """Calculate cost for a given token count.

    Args:
        tokens_in: Input tokens
        tokens_out: Output tokens
        model: Model name

    Returns:
        Cost in dollars
    """
    pricing = PRICING.get(model, PRICING["default"])
    return (tokens_in * pricing["input"]) + (tokens_out * pricing["output"])
