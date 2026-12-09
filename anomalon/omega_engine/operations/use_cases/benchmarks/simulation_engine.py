# -*- coding: utf-8 -*-
"""simulation_engine.py: Deterministic Simulation Engine for compute budget accounting.

Clean Architecture Layer: Use Cases
Feature: F2.1
AuthorityEffect: None

Enforces:
1. Exact token and step compute budget accounting under C in [1, 10, 100, 1000].
2. Monotonic decrementing without runaway consumption.
3. Hard ceiling with zero negative balances.
4. Honest budget exhaustion (BOUNDED_WITH_OPEN_RESIDUAL, BoundedWithUnjoinedPeak).
"""

from __future__ import annotations

import math
import time
from typing import Any, Callable, Dict, List, Optional, Sequence

from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AuthorityEffectKind,
    BenchmarkVerdict,
    BudgetExhaustionRecord,
    ExhaustionStatus,
    InvalidBudgetError,
    StepRecord,
)


class DeterministicSimulationEngine:
    """Exact token/step compute budget accounting simulator.

    Complies with Feature F2.1 and E2E Contract specifications.
    Holds AuthorityEffect: None.
    """

    def __init__(
        self,
        compute_budget: int,
        tokens_per_step: int = 100,
        clock_fn: Optional[Callable[[], float]] = None,
    ) -> None:
        """Initialize the simulation engine with declared compute budget C.

        Args:
            compute_budget: Total discrete budget C. Must be >= 1.
            tokens_per_step: Number of LLM tokens equivalent to 1 step (default: 100).
            clock_fn: Optional monotonic clock provider for audit timestamps.
        """
        if type(compute_budget) is not int or compute_budget < 1:
            raise ValueError("compute_budget must be >= 1")
        if type(tokens_per_step) is not int or tokens_per_step < 1:
            raise ValueError("tokens_per_step must be >= 1")

        self.total_budget: int = compute_budget
        self.remaining_budget: int = compute_budget
        self.step_count: int = 0
        self.total_tokens_spent: int = 0
        self.tokens_per_step: int = tokens_per_step
        self._clock_fn = clock_fn or time.time
        self.history: List[Dict[str, Any]] = []
        self._audit_records: List[StepRecord] = []

    @property
    def is_exhausted(self) -> bool:
        """Check if compute budget is fully depleted."""
        return self.remaining_budget <= 0

    @property
    def audit_records(self) -> Sequence[StepRecord]:
        """Read-only view of typed audit records."""
        return tuple(self._audit_records)

    def consume_step(self, cost: int, operation: str) -> bool:
        """Attempt to consume a discrete step cost from remaining budget.

        Invariants enforced:
        1. Monotonic budget depletion: remaining_budget monotonically decreases on success.
        2. Hard ceiling: If cost > remaining_budget, returns False without modifying state.
        3. Zero negative balance: remaining_budget is strictly >= 0 at all times.

        Args:
            cost: Integer step cost to consume. Must be >= 0.
            operation: Name of the operation consuming the step.

        Returns:
            True if cost was successfully consumed; False if insufficient budget.
        """
        if type(cost) is not int or cost < 0:
            raise ValueError("cost must be a non-negative integer")
        if type(operation) is not str or not operation:
            raise ValueError("operation must be a non-empty string")

        if self.is_exhausted or self.remaining_budget < cost:
            # Hard ceiling: refuse without mutating remaining_budget or step_count
            return False

        self.remaining_budget -= cost
        self.step_count += 1
        ts = self._clock_fn()

        record_dict = {
            "step": self.step_count,
            "operation": operation,
            "cost": cost,
            "remaining": self.remaining_budget,
            "timestamp": ts,
        }
        self.history.append(record_dict)

        self._audit_records.append(
            StepRecord(
                step_index=self.step_count,
                operation=operation,
                cost=cost,
                remaining_budget=self.remaining_budget,
                timestamp=ts,
                tokens_consumed=0,
            )
        )
        return True

    def consume_tokens(
        self,
        prompt_tokens: int,
        completion_tokens: int,
        operation: str = "llm_completion",
    ) -> bool:
        """Map raw LLM token usage to compute units and consume from budget.

        Calculates:
            step_cost = max(1, ceil((prompt_tokens + completion_tokens) / tokens_per_step))

        Args:
            prompt_tokens: Prompt token count. Must be >= 0.
            completion_tokens: Completion token count. Must be >= 0.
            operation: Operation label.

        Returns:
            True if budget allowed the token expenditure; False on budget overflow.
        """
        if type(prompt_tokens) is not int or prompt_tokens < 0:
            raise ValueError("prompt_tokens must be non-negative integer")
        if type(completion_tokens) is not int or completion_tokens < 0:
            raise ValueError("completion_tokens must be non-negative integer")

        total_tokens = prompt_tokens + completion_tokens
        step_cost = max(1, math.ceil(total_tokens / self.tokens_per_step))

        if self.remaining_budget < step_cost:
            return False

        self.remaining_budget -= step_cost
        self.step_count += 1
        self.total_tokens_spent += total_tokens
        ts = self._clock_fn()

        record_dict = {
            "step": self.step_count,
            "operation": operation,
            "cost": step_cost,
            "remaining": self.remaining_budget,
            "tokens_consumed": total_tokens,
            "timestamp": ts,
        }
        self.history.append(record_dict)

        self._audit_records.append(
            StepRecord(
                step_index=self.step_count,
                operation=operation,
                cost=step_cost,
                remaining_budget=self.remaining_budget,
                timestamp=ts,
                tokens_consumed=total_tokens,
            )
        )
        return True

    def get_exhaustion_record(self) -> BudgetExhaustionRecord:
        """Emit an honest budget exhaustion record complying with THREAT_MODEL.md §T7.

        Budget exhaustion is explicitly framed as an open residual (BoundedWithUnjoinedPeak),
        preventing forced terminalization or false-proof claims.
        """
        return BudgetExhaustionRecord(
            status=BenchmarkVerdict.BOUNDED_WITH_OPEN_RESIDUAL.value,
            steps_inspected=self.step_count,
            step_budget=self.total_budget,
            verdict=ExhaustionStatus.BOUNDED_WITH_UNJOINED_PEAK.value,
            authority_effect=AuthorityEffectKind.NONE.value,
        )

    def to_dict(self) -> Dict[str, Any]:
        """Serialize current simulation state."""
        return {
            "total_budget": self.total_budget,
            "remaining_budget": self.remaining_budget,
            "step_count": self.step_count,
            "total_tokens_spent": self.total_tokens_spent,
            "tokens_per_step": self.tokens_per_step,
            "is_exhausted": self.is_exhausted,
            "history_length": len(self.history),
        }
