"""
--- yaml
title: governor
file_name: governor.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/dispatch/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Governor Agent - Intelligent Execution Routing

Routes ExecutionRequests to the appropriate tier based on:
1. Handler availability (Tier 1 if deterministic handler exists)
2. Task requirements (parallel budget, complexity)
3. Explicit preferences

Sprint 028: STORY-028-005
"""

import logging
from dataclasses import dataclass
from typing import Any

from .anthropic_executor import AnthropicAPIExecutor, get_anthropic_executor
from .deterministic import DeterministicExecutor, get_deterministic_executor
from .types import ExecutionRequest, ExecutionResult, ExecutionTier, ModelTier

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class RoutingDecision:
    """Result of Governor's routing decision."""

    tier: ExecutionTier
    model: ModelTier | None
    reason: str

    def to_dict(self) -> dict[str, Any]:
        """Convert to dict for logging/metrics."""
        return {
            "tier": self.tier.value,
            "model": self.model.value if self.model else None,
            "reason": self.reason,
        }


class GovernorAgent:
    """Intelligent router for execution requests.

    Decision tree:
    1. If explicit preferred_tier is set → use it
    2. If deterministic handler exists → Tier 1
    3. If bulk/parallel required (parallel_budget > 1) → Tier 3 (Cloud API)
    4. If interactive/debugging context → Tier 2 (Local Claude)
    5. Default → Tier 3 with appropriate model

    Example:
        governor = GovernorAgent()

        # Route and execute in one call
        result = await governor.route_and_execute(request)

        # Or just get routing decision
        decision = governor.route(request)
    """

    def __init__(
        self,
        deterministic_executor: DeterministicExecutor | None = None,
        anthropic_executor: AnthropicAPIExecutor | None = None,
    ) -> None:
        """Initialize Governor with executors.

        Args:
            deterministic_executor: Tier 1 executor (defaults to global singleton)
            anthropic_executor: Tier 3 executor (defaults to global singleton)
        """
        self._tier1 = deterministic_executor or get_deterministic_executor()
        self._tier3 = anthropic_executor or get_anthropic_executor()

    def route(self, request: ExecutionRequest) -> RoutingDecision:
        """Determine the best execution tier for a request.

        Args:
            request: The execution request to route

        Returns:
            RoutingDecision with tier, model, and reason
        """
        # 1. Explicit preference takes priority
        if request.preferred_tier is not None:
            model = self._select_model(request)
            return RoutingDecision(
                tier=request.preferred_tier,
                model=model if request.preferred_tier.is_llm_tier() else None,
                reason="explicit_preference",
            )

        # 2. Check for deterministic handler
        if self._tier1.can_handle(request.task_type):
            return RoutingDecision(
                tier=ExecutionTier.DETERMINISTIC,
                model=None,
                reason="deterministic_handler_available",
            )

        # 3. Check for batch/parallel requirements
        if request.parallel_budget > 1:
            model = self._select_model(request)
            return RoutingDecision(
                tier=ExecutionTier.CLOUD,
                model=model,
                reason="parallel_execution_required",
            )

        # 4. Check for interactive/debugging context
        if self._is_interactive_context(request):
            return RoutingDecision(
                tier=ExecutionTier.LOCAL,
                model=ModelTier.SONNET,  # Local typically uses balanced model
                reason="interactive_context",
            )

        # 5. Default to cloud with auto-selected model
        model = self._select_model(request)
        return RoutingDecision(
            tier=ExecutionTier.CLOUD,
            model=model,
            reason="default_cloud_routing",
        )

    async def route_and_execute(self, request: ExecutionRequest) -> ExecutionResult:
        """Route the request and execute on the selected tier.

        Args:
            request: The execution request

        Returns:
            ExecutionResult from the selected executor
        """
        decision = self.route(request)

        logger.info(f"Routing {request.task_type} to {decision.tier.value} (reason: {decision.reason})")

        if decision.tier == ExecutionTier.DETERMINISTIC:
            return await self._tier1.execute(request)

        elif decision.tier == ExecutionTier.LOCAL:
            # Tier 2 (Local Claude Code) is not yet implemented
            # Fall back to Tier 3 for now
            logger.warning("Tier 2 (Local) not implemented, falling back to Tier 3 (Cloud)")
            return await self._tier3.execute(request.with_model(decision.model or ModelTier.SONNET))

        else:  # CLOUD
            return await self._tier3.execute(request.with_model(decision.model or ModelTier.SONNET))

    async def execute_batch(
        self,
        requests: list[ExecutionRequest],
    ) -> list[ExecutionResult]:
        """Execute multiple requests, routing each appropriately.

        Deterministic requests are executed in parallel locally.
        Cloud requests are batched to the API executor.

        Args:
            requests: List of execution requests

        Returns:
            List of results in same order as requests
        """
        # Partition requests by routing decision
        deterministic_indices: list[int] = []
        cloud_indices: list[int] = []
        cloud_requests: list[ExecutionRequest] = []

        for i, req in enumerate(requests):
            decision = self.route(req)
            if decision.tier == ExecutionTier.DETERMINISTIC:
                deterministic_indices.append(i)
            else:
                cloud_indices.append(i)
                cloud_requests.append(req.with_model(decision.model or ModelTier.SONNET))

        # Initialize results array
        results: list[ExecutionResult | None] = [None] * len(requests)

        # Execute deterministic requests
        import asyncio

        deterministic_tasks = [self._tier1.execute(requests[i]) for i in deterministic_indices]
        if deterministic_tasks:
            deterministic_results = await asyncio.gather(*deterministic_tasks)
            for idx, result in zip(deterministic_indices, deterministic_results, strict=True):
                results[idx] = result

        # Execute cloud requests in batch
        if cloud_requests:
            cloud_results = await self._tier3.execute_batch(cloud_requests)
            for idx, result in zip(cloud_indices, cloud_results, strict=True):
                results[idx] = result

        # Type assertion - all results should be filled
        return [r for r in results if r is not None]

    def _select_model(self, request: ExecutionRequest) -> ModelTier:
        """Select the appropriate model for an LLM-tier request."""
        if request.preferred_model is not None:
            return request.preferred_model

        return ModelTier.from_task_prefix(request.task_type)

    def _is_interactive_context(self, request: ExecutionRequest) -> bool:
        """Check if the request is in an interactive/debugging context.

        Interactive contexts prefer Tier 2 (Local Claude Code) for:
        - Faster feedback loop
        - Access to local filesystem
        - Debugging capabilities
        """
        context = request.context

        # Check for explicit interactive flag
        if context.get("interactive", False):
            return True

        # Check for debugging flag
        if context.get("debug", False):
            return True

        # Check for conversation/session context (implies interactive)
        if context.get("session_id") or context.get("conversation_id"):
            return True

        return False

    def get_executor_stats(self) -> dict[str, Any]:
        """Get statistics about the executors."""
        return {
            "tier1_handlers": len(self._tier1.list_handlers()),
            "tier3_concurrent_capacity": self._tier3.concurrent_capacity,
            "tier3_available_slots": self._tier3.available_slots,
        }


# Global singleton
_global_governor: GovernorAgent | None = None


def get_governor() -> GovernorAgent:
    """Get or create the global GovernorAgent instance."""
    global _global_governor
    if _global_governor is None:
        _global_governor = GovernorAgent()
    return _global_governor
