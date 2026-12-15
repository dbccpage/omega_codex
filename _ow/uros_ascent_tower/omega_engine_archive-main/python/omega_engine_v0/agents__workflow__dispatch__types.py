"""
--- yaml
title: types
file_name: types.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/dispatch/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Execution Dispatch Types

Immutable value objects for the multi-tier execution dispatch system.

Sprint 028: STORY-028-001
"""

from dataclasses import dataclass, field
from enum import Enum
from typing import Any
from uuid import UUID


class ExecutionTier(str, Enum):
    """Execution tier selection.

    Tier 1: Deterministic Python - codified patterns, zero LLM cost
    Tier 2: Claude Code Local - Task tool on local machine
    Tier 3: Anthropic API Cloud - SDK-based, 1000+ parallel agents
    """

    DETERMINISTIC = "deterministic"  # Tier 1
    LOCAL = "local"  # Tier 2
    CLOUD = "cloud"  # Tier 3

    @property
    def tier_number(self) -> int:
        """Return numeric tier for sorting/comparison."""
        return {
            self.DETERMINISTIC: 1,
            self.LOCAL: 2,
            self.CLOUD: 3,
        }[self]

    def is_llm_tier(self) -> bool:
        """Check if this tier uses LLM inference."""
        return self != self.DETERMINISTIC


class ModelTier(str, Enum):
    """Model selection for LLM-based execution tiers.

    Maps to Anthropic model IDs for cloud execution.
    """

    HAIKU = "haiku"  # Fast, cheap - parsing, extraction, classification
    SONNET = "sonnet"  # Balanced - default for most tasks
    OPUS = "opus"  # Powerful - deep analysis, synthesis, architecture

    def to_model_id(self) -> str:
        """Convert to Anthropic model ID."""
        return {
            self.HAIKU: "claude-3-5-haiku-20241022",
            self.SONNET: "claude-sonnet-4-20250514",
            self.OPUS: "claude-opus-4-20250514",
        }[self]

    @classmethod
    def from_task_prefix(cls, task_type: str) -> "ModelTier":
        """Select model based on task type prefix.

        Haiku: parse_, extract_, classify_, validate_, score_basic_, filter_
        Opus: analyze_deep_, synthesize_, research_, design_, architect_
        Sonnet: Default for everything else
        """
        haiku_prefixes = ("parse_", "extract_", "classify_", "validate_", "score_basic_", "filter_")
        opus_prefixes = ("analyze_deep_", "synthesize_", "research_", "design_", "architect_")

        task_lower = task_type.lower()
        if any(task_lower.startswith(p) for p in haiku_prefixes):
            return cls.HAIKU
        if any(task_lower.startswith(p) for p in opus_prefixes):
            return cls.OPUS
        return cls.SONNET


@dataclass(frozen=True)
class ExecutionRequest:
    """Immutable request for task execution.

    Represents a unit of work to be executed by one of the three tiers.
    The GovernorAgent uses this to make routing decisions.
    """

    uow_id: UUID
    """Unit of Work ID - links back to workflow state."""

    task_type: str
    """Task type identifier (e.g., 'parse_profile', 'analyze_code')."""

    task_payload: dict[str, Any] = field(default_factory=dict)
    """Task-specific data and parameters."""

    preferred_tier: ExecutionTier | None = None
    """Explicit tier preference (None = let Governor decide)."""

    preferred_model: ModelTier | None = None
    """Explicit model preference for LLM tiers (None = auto-select)."""

    max_tokens: int | None = None
    """Maximum tokens for LLM response (None = model default)."""

    timeout_seconds: int = 300
    """Execution timeout in seconds."""

    parallel_budget: int = 1
    """Number of parallel executions allowed (for batch operations)."""

    context: dict[str, Any] = field(default_factory=dict)
    """Additional context for execution (agent identity, sprint info, etc.)."""

    def with_tier(self, tier: ExecutionTier) -> "ExecutionRequest":
        """Create copy with explicit tier preference."""
        return ExecutionRequest(
            uow_id=self.uow_id,
            task_type=self.task_type,
            task_payload=self.task_payload,
            preferred_tier=tier,
            preferred_model=self.preferred_model,
            max_tokens=self.max_tokens,
            timeout_seconds=self.timeout_seconds,
            parallel_budget=self.parallel_budget,
            context=self.context,
        )

    def with_model(self, model: ModelTier) -> "ExecutionRequest":
        """Create copy with explicit model preference."""
        return ExecutionRequest(
            uow_id=self.uow_id,
            task_type=self.task_type,
            task_payload=self.task_payload,
            preferred_tier=self.preferred_tier,
            preferred_model=model,
            max_tokens=self.max_tokens,
            timeout_seconds=self.timeout_seconds,
            parallel_budget=self.parallel_budget,
            context=self.context,
        )

    def is_batch(self) -> bool:
        """Check if this is a batch operation."""
        return self.parallel_budget > 1


@dataclass(frozen=True)
class ExecutionResult:
    """Immutable result from task execution.

    Captures outcome, metrics, and learning loop data.
    """

    uow_id: UUID
    """Unit of Work ID - links back to request."""

    success: bool
    """Whether execution succeeded."""

    outcome: dict[str, Any] = field(default_factory=dict)
    """Task-specific result data."""

    tier_used: ExecutionTier = ExecutionTier.CLOUD
    """Which tier actually executed the task."""

    model_used: ModelTier | None = None
    """Which model was used (None for deterministic tier)."""

    tokens_consumed: int = 0
    """Total tokens consumed (input + output)."""

    execution_time_ms: int = 0
    """Execution time in milliseconds."""

    pattern_signature: str | None = None
    """SHA256 hash of task structure for learning loop."""

    codification_candidate: bool = False
    """Whether this pattern should be considered for Tier 1 graduation."""

    error_message: str | None = None
    """Error details if success=False."""

    retry_count: int = 0
    """Number of retries before success/failure."""

    @classmethod
    def failure(
        cls,
        uow_id: UUID,
        error: str,
        tier_used: ExecutionTier = ExecutionTier.CLOUD,
        execution_time_ms: int = 0,
        retry_count: int = 0,
    ) -> "ExecutionResult":
        """Create a failure result."""
        return cls(
            uow_id=uow_id,
            success=False,
            outcome={},
            tier_used=tier_used,
            model_used=None,
            tokens_consumed=0,
            execution_time_ms=execution_time_ms,
            pattern_signature=None,
            codification_candidate=False,
            error_message=error,
            retry_count=retry_count,
        )

    @classmethod
    def deterministic_success(
        cls,
        uow_id: UUID,
        outcome: dict[str, Any],
        execution_time_ms: int,
        pattern_signature: str | None = None,
    ) -> "ExecutionResult":
        """Create a successful deterministic (Tier 1) result."""
        return cls(
            uow_id=uow_id,
            success=True,
            outcome=outcome,
            tier_used=ExecutionTier.DETERMINISTIC,
            model_used=None,
            tokens_consumed=0,
            execution_time_ms=execution_time_ms,
            pattern_signature=pattern_signature,
            codification_candidate=False,  # Already codified
        )

    def to_metrics_dict(self) -> dict[str, Any]:
        """Convert to dict for BLOB2 execution metadata."""
        return {
            "execution_tier": self.tier_used.value,
            "model_used": self.model_used.value if self.model_used else None,
            "tokens_consumed": self.tokens_consumed,
            "execution_time_ms": self.execution_time_ms,
            "pattern_signature": self.pattern_signature,
            "codification_candidate": self.codification_candidate,
        }
