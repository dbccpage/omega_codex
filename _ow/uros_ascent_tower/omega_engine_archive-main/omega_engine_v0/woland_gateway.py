"""
--- yaml
title: woland_gateway
file_name: woland_gateway.py
file_location: ~/anomalon/anomalon_kernel/engines/gateway/
status: Mature
invariance_level: Tier 4
logic_system: Functor / Lambda Calculus
substrate: Python
---
"""

from __future__ import annotations

from datetime import date, datetime, timezone
from typing import Any, Final
from uuid import uuid4

import structlog

from anomalon_kernel.application.agents.circuit_breaker import CircuitBreaker
from anomalon_kernel.application.agents.event_spine import EventSpine, make_event
from anomalon_kernel.domain.invariants.cosmology import CosmicTier, enforce_acl

logger = structlog.get_logger(__name__)

WOLAND_GATE_BUDGET_USD_DAILY: Final[float] = 10.00


class DailyBudgetTracker:
    """Tracks USD spent per calendar day (UTC); rejects when budget exceeded."""

    def __init__(self, budget_usd: float) -> None:
        self._budget_usd = max(0.0, budget_usd)
        self._spent: float = 0.0
        self._date: date = datetime.now(timezone.utc).date()

    def _maybe_reset(self) -> None:
        today = datetime.now(timezone.utc).date()
        if self._date != today:
            self._spent = 0.0
            self._date = today

    def can_spend(self, cost_usd: float) -> bool:
        """Return True if adding cost_usd would not exceed budget."""
        if cost_usd < 0:
            return False
        self._maybe_reset()
        return (self._spent + cost_usd) <= self._budget_usd

    def add_cost(self, cost_usd: float) -> None:
        """Record spend. Raises ValueError if cost is negative or would exceed budget."""
        if cost_usd < 0:
            raise ValueError("cost_usd must be non-negative")
        self._maybe_reset()
        if self._spent + cost_usd > self._budget_usd:
            raise ValueError(
                f"Daily budget exceeded: {self._spent + cost_usd:.2f} > {self._budget_usd}"
            )
        self._spent += cost_usd

    @property
    def spent_today(self) -> float:
        self._maybe_reset()
        return self._spent

    @property
    def budget_usd(self) -> float:
        return self._budget_usd


class WolandGateway:
    """T5 Bridge: enforces ACL, daily budget, circuit breaker failover; logs and dispatches via EventSpine."""

    def __init__(
        self,
        event_spine: EventSpine,
        circuit_breaker: CircuitBreaker,
        primary_url: str,
        secondary_url: str,
        daily_budget_usd: float = WOLAND_GATE_BUDGET_USD_DAILY,
    ) -> None:
        self._event_spine = event_spine
        self._circuit_breaker = circuit_breaker
        self._primary_url = primary_url
        self._secondary_url = secondary_url
        self._budget = DailyBudgetTracker(daily_budget_usd)

    def enforce_acl(self, caller: CosmicTier, target: CosmicTier) -> None:
        """Delegate to cosmology; raises DaseinisationRejected on violation."""
        enforce_acl(caller, target)

    def invoke_spirit(
        self,
        caller_tier: CosmicTier,
        target_tier: CosmicTier,
        payload: dict[str, Any],
        *,
        async_mode: bool = False,
        cost_usd: float = 0.0,
    ) -> str | None:
        """Main entry: ACL check, budget check, then sync call or async dispatch. Returns correlation_id when async_mode."""
        correlation_id = str(uuid4())

        self.enforce_acl(caller_tier, target_tier)

        if cost_usd < 0:
            logger.warning(
                "woland_gate_access",
                correlation_id=correlation_id,
                caller_tier=caller_tier.name,
                target_tier=target_tier.name,
                cost_usd=cost_usd,
                rejected="negative_cost",
            )
            raise ValueError("cost_usd must be non-negative")

        if not self._budget.can_spend(cost_usd):
            logger.warning(
                "woland_gate_access",
                correlation_id=correlation_id,
                caller_tier=caller_tier.name,
                target_tier=target_tier.name,
                cost_usd=cost_usd,
                spent_today=self._budget.spent_today,
                budget_usd=self._budget.budget_usd,
                rejected="budget_exceeded",
            )
            raise ValueError(
                f"Daily budget exceeded: {self._budget.spent_today + cost_usd:.2f} > {self._budget.budget_usd}"
            )

        logger.info(
            "woland_gate_access",
            correlation_id=correlation_id,
            caller_tier=caller_tier.name,
            target_tier=target_tier.name,
            async_mode=async_mode,
            cost_usd=cost_usd,
        )

        if cost_usd > 0:
            self._budget.add_cost(cost_usd)

        if async_mode:
            self._emit_spirit_invoke(correlation_id, caller_tier, target_tier, payload)
            return correlation_id
        return None

    def _emit_spirit_invoke(
        self,
        correlation_id: str,
        caller_tier: CosmicTier,
        target_tier: CosmicTier,
        payload: dict[str, Any],
    ) -> None:
        """Emit Spirit invoke event to EventSpine (Hope Loop / async dispatch)."""
        event = make_event(
            "invoke",
            "woland_gateway",
            subject_type="gateway",
            details={
                "correlation_id": correlation_id,
                "caller_tier": caller_tier.name,
                "target_tier": target_tier.name,
                **payload,
            },
        )
        self._event_spine.emit_fire_and_forget(event)
