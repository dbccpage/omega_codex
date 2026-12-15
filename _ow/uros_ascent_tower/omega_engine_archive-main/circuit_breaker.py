"""
--- yaml
title: circuit_breaker
file_name: circuit_breaker.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Circuit Breaker Pattern for Resilient External Calls.

Implements the circuit breaker pattern to prevent cascading failures
when external services (database, APIs) are unavailable.

States:
- CLOSED: Normal operation, requests flow through
- OPEN: Service failing, requests fail fast (no actual call)
- HALF_OPEN: Testing if service recovered, limited requests allowed

Sprint 024-0 - STORY-024-0-002: Circuit Breaker Pattern
"""

import asyncio
from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from functools import wraps
from typing import Any, Awaitable, Callable, TypeVar

import structlog

logger = structlog.get_logger()

T = TypeVar("T")


class CircuitState(Enum):
    """Circuit breaker states."""

    CLOSED = "closed"  # Normal operation
    OPEN = "open"  # Failing fast
    HALF_OPEN = "half_open"  # Testing recovery


@dataclass
class CircuitBreakerConfig:
    """Configuration for circuit breaker behavior."""

    # HEURISTIC: 5 consecutive failures indicates sustained outage
    failure_threshold: int = 5
    # HEURISTIC: 2 successes in half-open confirms recovery
    success_threshold: int = 2
    # HEURISTIC: 30s allows transient failures to clear
    timeout_seconds: float = 30.0
    # HEURISTIC: 3 test calls gives ~87.5% confidence at p=0.5
    half_open_max_calls: int = 3


@dataclass
class CircuitBreakerStats:
    """Statistics for circuit breaker monitoring."""

    total_calls: int = 0
    successful_calls: int = 0
    failed_calls: int = 0
    rejected_calls: int = 0  # Calls rejected due to open circuit
    state_changes: int = 0
    last_failure_time: datetime | None = None
    last_success_time: datetime | None = None
    consecutive_failures: int = 0
    consecutive_successes: int = 0


class CircuitBreakerOpen(Exception):
    """Raised when circuit is open and call is rejected."""

    def __init__(self, name: str, time_until_half_open: float):
        self.name = name
        self.time_until_half_open = time_until_half_open
        super().__init__(f"Circuit '{name}' is OPEN. Retry in {time_until_half_open:.1f}s")


@dataclass
class CircuitBreaker:
    """Circuit breaker implementation for async operations.

    Example:
        breaker = CircuitBreaker(name="database")

        @breaker
        async def fetch_data():
            return await db.query("SELECT ...")

        try:
            result = await fetch_data()
        except CircuitBreakerOpen as e:
            # Use cached data or return error
            pass
    """

    name: str
    config: CircuitBreakerConfig = field(default_factory=CircuitBreakerConfig)
    _state: CircuitState = field(default=CircuitState.CLOSED, init=False)
    _stats: CircuitBreakerStats = field(default_factory=CircuitBreakerStats, init=False)
    _last_state_change: datetime = field(default_factory=lambda: datetime.now(timezone.utc), init=False)
    _half_open_calls: int = field(default=0, init=False)
    _lock: asyncio.Lock = field(default_factory=asyncio.Lock, init=False)

    @property
    def state(self) -> CircuitState:
        """Current circuit state."""
        return self._state

    @property
    def stats(self) -> CircuitBreakerStats:
        """Circuit breaker statistics."""
        return self._stats

    def _transition_to(self, new_state: CircuitState) -> None:
        """Transition to a new state."""
        if self._state != new_state:
            old_state = self._state
            self._state = new_state
            self._last_state_change = datetime.now(timezone.utc)
            self._stats.state_changes += 1

            if new_state == CircuitState.HALF_OPEN:
                self._half_open_calls = 0

            logger.info(
                "circuit_breaker_state_change",
                name=self.name,
                old_state=old_state.value,
                new_state=new_state.value,
                consecutive_failures=self._stats.consecutive_failures,
            )

    def _should_attempt_reset(self) -> bool:
        """Check if enough time has passed to try half-open."""
        if self._state != CircuitState.OPEN:
            return False

        elapsed = (datetime.now(timezone.utc) - self._last_state_change).total_seconds()
        return elapsed >= self.config.timeout_seconds

    def _time_until_half_open(self) -> float:
        """Time remaining until circuit attempts half-open."""
        if self._state != CircuitState.OPEN:
            return 0.0

        elapsed = (datetime.now(timezone.utc) - self._last_state_change).total_seconds()
        return max(0.0, self.config.timeout_seconds - elapsed)

    async def _record_success(self) -> None:
        """Record a successful call."""
        async with self._lock:
            self._stats.total_calls += 1
            self._stats.successful_calls += 1
            self._stats.consecutive_successes += 1
            self._stats.consecutive_failures = 0
            self._stats.last_success_time = datetime.now(timezone.utc)

            if self._state == CircuitState.HALF_OPEN:
                if self._stats.consecutive_successes >= self.config.success_threshold:
                    self._transition_to(CircuitState.CLOSED)

    async def _record_failure(self, error: Exception) -> None:
        """Record a failed call."""
        async with self._lock:
            self._stats.total_calls += 1
            self._stats.failed_calls += 1
            self._stats.consecutive_failures += 1
            self._stats.consecutive_successes = 0
            self._stats.last_failure_time = datetime.now(timezone.utc)

            logger.warning(
                "circuit_breaker_failure",
                name=self.name,
                error=str(error),
                consecutive_failures=self._stats.consecutive_failures,
                state=self._state.value,
            )

            if self._state == CircuitState.HALF_OPEN:
                # Any failure in half-open immediately opens circuit
                self._transition_to(CircuitState.OPEN)
            elif self._state == CircuitState.CLOSED:
                if self._stats.consecutive_failures >= self.config.failure_threshold:
                    self._transition_to(CircuitState.OPEN)

    async def _check_state(self) -> None:
        """Check and potentially update circuit state before a call."""
        async with self._lock:
            if self._state == CircuitState.OPEN:
                if self._should_attempt_reset():
                    self._transition_to(CircuitState.HALF_OPEN)

    async def call(self, func: Callable[..., Awaitable[T]], *args: Any, **kwargs: Any) -> T:
        """Execute a function through the circuit breaker.

        Args:
            func: Async function to call
            *args: Positional arguments
            **kwargs: Keyword arguments

        Returns:
            Result from the function

        Raises:
            CircuitBreakerOpen: If circuit is open
            Exception: Original exception from function if call fails
        """
        await self._check_state()

        # Check if we should reject the call
        async with self._lock:
            if self._state == CircuitState.OPEN:
                self._stats.rejected_calls += 1
                raise CircuitBreakerOpen(self.name, self._time_until_half_open())

            if self._state == CircuitState.HALF_OPEN:
                if self._half_open_calls >= self.config.half_open_max_calls:
                    self._stats.rejected_calls += 1
                    raise CircuitBreakerOpen(self.name, 0.0)
                self._half_open_calls += 1

        # Execute the call
        try:
            result = await func(*args, **kwargs)
            await self._record_success()
            return result
        except Exception as e:
            await self._record_failure(e)
            raise

    def __call__(self, func: Callable[..., Awaitable[T]]) -> Callable[..., Awaitable[T]]:
        """Decorator form of circuit breaker.

        Example:
            breaker = CircuitBreaker(name="api")

            @breaker
            async def call_api():
                return await http.get(url)
        """

        @wraps(func)
        async def wrapper(*args: Any, **kwargs: Any) -> T:
            return await self.call(func, *args, **kwargs)

        return wrapper

    def reset(self) -> None:
        """Manually reset the circuit breaker to closed state."""
        self._state = CircuitState.CLOSED
        self._stats.consecutive_failures = 0
        self._stats.consecutive_successes = 0
        self._half_open_calls = 0
        self._last_state_change = datetime.now(timezone.utc)
        logger.info("circuit_breaker_manual_reset", name=self.name)


# Global circuit breakers for common services
_circuit_breakers: dict[str, CircuitBreaker] = {}


def get_circuit_breaker(name: str, config: CircuitBreakerConfig | None = None) -> CircuitBreaker:
    """Get or create a named circuit breaker.

    Args:
        name: Unique name for the circuit breaker
        config: Optional configuration (only used on creation)

    Returns:
        Circuit breaker instance
    """
    if name not in _circuit_breakers:
        _circuit_breakers[name] = CircuitBreaker(
            name=name,
            config=config or CircuitBreakerConfig(),
        )
    return _circuit_breakers[name]


def get_all_circuit_breakers() -> dict[str, CircuitBreaker]:
    """Get all registered circuit breakers for monitoring."""
    return _circuit_breakers.copy()


def reset_all_circuit_breakers() -> None:
    """Reset all circuit breakers. Useful for testing."""
    for breaker in _circuit_breakers.values():
        breaker.reset()


# Pre-configured circuit breakers for common use cases
DATABASE_BREAKER = "database"
ANTHROPIC_API_BREAKER = "anthropic_api"
MCP_TOOL_BREAKER = "mcp_tool"


def with_circuit_breaker(
    name: str, config: CircuitBreakerConfig | None = None
) -> Callable[[Callable[..., Awaitable[T]]], Callable[..., Awaitable[T]]]:
    """Decorator to wrap an async function with a circuit breaker.

    Example:
        @with_circuit_breaker("database")
        async def query_db():
            return await pool.fetch("SELECT ...")

        @with_circuit_breaker("api", CircuitBreakerConfig(failure_threshold=3))
        async def call_external_api():
            return await http.get(url)
    """

    def decorator(func: Callable[..., Awaitable[T]]) -> Callable[..., Awaitable[T]]:
        breaker = get_circuit_breaker(name, config)

        @wraps(func)
        async def wrapper(*args: Any, **kwargs: Any) -> T:
            return await breaker.call(func, *args, **kwargs)

        return wrapper

    return decorator
