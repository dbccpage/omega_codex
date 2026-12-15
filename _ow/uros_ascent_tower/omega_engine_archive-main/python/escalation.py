"""
--- yaml
title: escalation
file_name: escalation.py
file_location: ~/anomalon/anomalon_kernel/application/services/orchestration/orchestration/escalation.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Escalation chain configuration and enforcement.

Sprint 104: STORY-104-004

Defines thresholds and handlers for the escalation chain:
- Agent → Step Orchestrator → Sprint Orchestrator → Secretary-SADC → Director-SADC → Blackrod
"""

from dataclasses import dataclass, field
from enum import Enum
from typing import Callable


class EscalationTarget(Enum):
    """Who to escalate to."""

    STEP_ORCHESTRATOR = "step_orchestrator"
    SPRINT_ORCHESTRATOR = "sprint_orchestrator"
    SECRETARY_SADC = "secretary_sadc"
    DIRECTOR_SADC = "director_sadc"
    BLACKROD = "blackrod"


@dataclass
class EscalationThresholds:
    """Thresholds that trigger escalation."""

    # Retry thresholds
    step_retries: int = 3  # Escalate to step orchestrator

    # Story thresholds
    story_failures: int = 2  # Escalate to SADC Director

    # Quality thresholds
    quality_gate_failures: int = 1  # Escalate to Blackrod

    # BLOB thresholds
    blob_orphans: int = 5  # Escalate to Blackrod

    # Time thresholds
    step_timeout_minutes: int = 60  # Escalate to step orchestrator
    story_timeout_hours: int = 24  # Escalate to sprint orchestrator


@dataclass
class EscalationState:
    """Current state for escalation tracking."""

    step_retries: int = 0
    story_failures: int = 0
    quality_gate_failures: int = 0
    blob_orphans: int = 0
    escalations_fired: list[str] = field(default_factory=list)


class EscalationChain:
    """Manages escalation logic.

    Example:
        chain = EscalationChain()
        chain.record_step_retry()
        chain.record_step_retry()
        chain.record_step_retry()  # This triggers escalation
    """

    def __init__(
        self,
        thresholds: EscalationThresholds | None = None,
        handlers: dict[EscalationTarget, Callable] | None = None,
    ) -> None:
        """Initialize escalation chain.

        Args:
            thresholds: Custom thresholds (uses defaults if not provided).
            handlers: Optional handlers for each escalation target.
        """
        self.thresholds = thresholds or EscalationThresholds()
        self.handlers = handlers or {}
        self.state = EscalationState()

    def record_step_retry(self) -> EscalationTarget | None:
        """Record a step retry and check threshold.

        Returns:
            EscalationTarget if threshold exceeded, None otherwise.
        """
        self.state.step_retries += 1

        if self.state.step_retries >= self.thresholds.step_retries:
            return self._escalate(EscalationTarget.STEP_ORCHESTRATOR, "step_retries_exceeded")
        return None

    def record_story_failure(self) -> EscalationTarget | None:
        """Record a story failure and check threshold.

        Returns:
            EscalationTarget if threshold exceeded, None otherwise.
        """
        self.state.story_failures += 1

        if self.state.story_failures >= self.thresholds.story_failures:
            return self._escalate(EscalationTarget.DIRECTOR_SADC, "story_failures_exceeded")
        return None

    def record_quality_gate_failure(self) -> EscalationTarget | None:
        """Record a quality gate failure and check threshold.

        Returns:
            EscalationTarget if threshold exceeded (always Blackrod), None otherwise.
        """
        self.state.quality_gate_failures += 1

        if self.state.quality_gate_failures >= self.thresholds.quality_gate_failures:
            return self._escalate(EscalationTarget.BLACKROD, "quality_gate_failure")
        return None

    def record_blob_orphan(self) -> EscalationTarget | None:
        """Record a BLOB orphan and check threshold.

        Returns:
            EscalationTarget if threshold exceeded (Blackrod), None otherwise.
        """
        self.state.blob_orphans += 1

        if self.state.blob_orphans >= self.thresholds.blob_orphans:
            return self._escalate(EscalationTarget.BLACKROD, "blob_orphans_exceeded")
        return None

    def _escalate(self, target: EscalationTarget, reason: str) -> EscalationTarget:
        """Fire an escalation.

        Args:
            target: Who to escalate to.
            reason: Why we're escalating.

        Returns:
            The escalation target.
        """
        self.state.escalations_fired.append(f"{target.value}:{reason}")

        # Call handler if registered
        handler = self.handlers.get(target)
        if handler:
            handler(reason)

        return target

    def reset_step_retries(self) -> None:
        """Reset step retry counter (after successful step)."""
        self.state.step_retries = 0

    def get_escalation_summary(self) -> dict:
        """Get summary of escalation state.

        Returns:
            Dict with current state and fired escalations.
        """
        return {
            "step_retries": self.state.step_retries,
            "story_failures": self.state.story_failures,
            "quality_gate_failures": self.state.quality_gate_failures,
            "blob_orphans": self.state.blob_orphans,
            "escalations_fired": self.state.escalations_fired,
            "thresholds": {
                "step_retries": self.thresholds.step_retries,
                "story_failures": self.thresholds.story_failures,
                "quality_gate_failures": self.thresholds.quality_gate_failures,
                "blob_orphans": self.thresholds.blob_orphans,
            },
        }


# Singleton for default escalation chain
_default_chain: EscalationChain | None = None


def get_escalation_chain() -> EscalationChain:
    """Get or create the default escalation chain."""
    global _default_chain
    if _default_chain is None:
        _default_chain = EscalationChain()
    return _default_chain


def reset_escalation_chain() -> None:
    """Reset the default escalation chain (for testing)."""
    global _default_chain
    _default_chain = None
