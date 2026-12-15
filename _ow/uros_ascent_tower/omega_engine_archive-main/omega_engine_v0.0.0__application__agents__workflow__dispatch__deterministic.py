"""
--- yaml
title: deterministic
file_name: deterministic.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/dispatch/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Deterministic Executor (Tier 1)

Executes codified patterns with zero LLM cost.
Handlers are registered via decorator and matched by task_type.

Sprint 028: STORY-028-002
"""

import hashlib
import json
import logging
import time
from collections.abc import Awaitable, Callable
from typing import Any

from .types import ExecutionRequest, ExecutionResult, ExecutionTier

logger = logging.getLogger(__name__)

# Type alias for handler functions
HandlerFunc = Callable[[ExecutionRequest], Awaitable[dict[str, Any]]]


class DeterministicExecutor:
    """Tier 1 executor for codified patterns.

    Maintains a registry of deterministic handlers mapped by task_type.
    Handlers are pure functions that transform input to output without LLM.

    Example:
        executor = DeterministicExecutor()

        @executor.register("parse_json")
        async def parse_json_handler(request: ExecutionRequest) -> dict[str, Any]:
            return json.loads(request.task_payload["content"])

        # Later, check and execute
        if executor.can_handle("parse_json"):
            result = await executor.execute(request)
    """

    def __init__(self) -> None:
        self._handlers: dict[str, HandlerFunc] = {}
        self._handler_metadata: dict[str, dict[str, Any]] = {}

    def register(
        self,
        task_type: str,
        *,
        description: str = "",
        version: str = "1.0",
    ) -> Callable[[HandlerFunc], HandlerFunc]:
        """Decorator to register a handler for a task type.

        Args:
            task_type: The task type this handler processes
            description: Human-readable description of what handler does
            version: Handler version for tracking changes

        Example:
            @executor.register("extract_email", description="Extract emails from text")
            async def extract_email_handler(request: ExecutionRequest) -> dict:
                # ... implementation
                return {"emails": [...]}
        """

        def decorator(func: HandlerFunc) -> HandlerFunc:
            self._handlers[task_type] = func
            self._handler_metadata[task_type] = {
                "description": description,
                "version": version,
                "function_name": func.__name__,
            }
            logger.debug(f"Registered deterministic handler: {task_type} -> {func.__name__}")
            return func

        return decorator

    def register_handler(
        self,
        task_type: str,
        handler: HandlerFunc,
        *,
        description: str = "",
        version: str = "1.0",
    ) -> None:
        """Programmatically register a handler (non-decorator form).

        Args:
            task_type: The task type this handler processes
            handler: The async handler function
            description: Human-readable description
            version: Handler version
        """
        self._handlers[task_type] = handler
        self._handler_metadata[task_type] = {
            "description": description,
            "version": version,
            "function_name": handler.__name__,
        }
        logger.debug(f"Registered deterministic handler: {task_type} -> {handler.__name__}")

    def can_handle(self, task_type: str) -> bool:
        """Check if a handler exists for the given task type."""
        return task_type in self._handlers

    def list_handlers(self) -> list[dict[str, Any]]:
        """List all registered handlers with metadata."""
        return [{"task_type": task_type, **metadata} for task_type, metadata in self._handler_metadata.items()]

    def get_handler(self, task_type: str) -> HandlerFunc | None:
        """Get handler function for task type, or None if not registered."""
        return self._handlers.get(task_type)

    async def execute(self, request: ExecutionRequest) -> ExecutionResult:
        """Execute the request using the registered handler.

        Args:
            request: The execution request

        Returns:
            ExecutionResult with outcome and metrics

        Raises:
            ValueError: If no handler registered for task_type
        """
        handler = self._handlers.get(request.task_type)
        if handler is None:
            return ExecutionResult.failure(
                uow_id=request.uow_id,
                error=f"No deterministic handler for task_type: {request.task_type}",
                tier_used=ExecutionTier.DETERMINISTIC,
            )

        start_time = time.perf_counter()

        try:
            outcome = await handler(request)
            execution_time_ms = int((time.perf_counter() - start_time) * 1000)

            # Compute pattern signature for tracking
            pattern_signature = self._compute_pattern_signature(request)

            return ExecutionResult.deterministic_success(
                uow_id=request.uow_id,
                outcome=outcome,
                execution_time_ms=execution_time_ms,
                pattern_signature=pattern_signature,
            )

        except Exception as e:
            execution_time_ms = int((time.perf_counter() - start_time) * 1000)
            logger.exception(f"Deterministic handler failed for {request.task_type}")
            return ExecutionResult.failure(
                uow_id=request.uow_id,
                error=str(e),
                tier_used=ExecutionTier.DETERMINISTIC,
                execution_time_ms=execution_time_ms,
            )

    def _compute_pattern_signature(self, request: ExecutionRequest) -> str:
        """Compute SHA256 signature of task structure.

        Used by learning loop to track pattern frequency.
        """
        # Create a canonical representation of the task structure
        # (task_type + sorted payload keys, not values)
        structure = {
            "task_type": request.task_type,
            "payload_keys": sorted(request.task_payload.keys()),
        }
        canonical = json.dumps(structure, sort_keys=True)
        return hashlib.sha256(canonical.encode()).hexdigest()


# Global singleton instance for convenience
_global_executor: DeterministicExecutor | None = None


def get_deterministic_executor() -> DeterministicExecutor:
    """Get or create the global DeterministicExecutor instance."""
    global _global_executor
    if _global_executor is None:
        _global_executor = DeterministicExecutor()
    return _global_executor


def deterministic_handler(
    task_type: str,
    *,
    description: str = "",
    version: str = "1.0",
) -> Callable[[HandlerFunc], HandlerFunc]:
    """Module-level decorator for registering handlers to global executor.

    Example:
        @deterministic_handler("parse_json", description="Parse JSON string")
        async def parse_json(request: ExecutionRequest) -> dict:
            return json.loads(request.task_payload["content"])
    """
    return get_deterministic_executor().register(
        task_type,
        description=description,
        version=version,
    )


# ============================================================================
# Built-in Handlers (can be expanded in future stories)
# ============================================================================


async def _echo_handler(request: ExecutionRequest) -> dict[str, Any]:
    """Simple echo handler for testing."""
    return {"echo": request.task_payload}


async def _noop_handler(request: ExecutionRequest) -> dict[str, Any]:
    """No-op handler that returns empty result."""
    return {}


def register_builtin_handlers(executor: DeterministicExecutor | None = None) -> None:
    """Register built-in test handlers.

    Call this during initialization to add standard test handlers.
    """
    exec_ = executor or get_deterministic_executor()

    exec_.register_handler(
        "echo",
        _echo_handler,
        description="Echo back the task payload (for testing)",
        version="1.0",
    )

    exec_.register_handler(
        "noop",
        _noop_handler,
        description="No-op handler that returns empty result",
        version="1.0",
    )
