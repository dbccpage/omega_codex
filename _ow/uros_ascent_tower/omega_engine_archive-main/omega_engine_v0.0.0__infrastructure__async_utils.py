"""
--- yaml
title: async_utils
file_name: async_utils.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import asyncio
from functools import wraps
from typing import Any, Awaitable, Callable, TypeVar

T = TypeVar("T")
F = TypeVar("F", bound=Callable[..., Awaitable[Any]])

# Default timeouts (in seconds)
DEFAULT_DB_TIMEOUT = 30.0  # Database query timeout
DEFAULT_POOL_TIMEOUT = 10.0  # Pool acquire timeout


class AsyncTimeoutError(Exception):
    """Raised when an async operation times out."""

    def __init__(self, operation: str, timeout: float) -> None:
        self.operation = operation
        self.timeout = timeout
        super().__init__(f"{operation} timed out after {timeout}s")


async def with_timeout(
    coro: Awaitable[T],
    timeout: float = DEFAULT_DB_TIMEOUT,
    operation: str = "operation",
) -> T:
    """Execute coroutine with timeout.

    Args:
        coro: The coroutine to execute
        timeout: Timeout in seconds
        operation: Name of operation for error messages

    Returns:
        Result of the coroutine

    Raises:
        AsyncTimeoutError: If operation times out
    """
    try:
        return await asyncio.wait_for(coro, timeout=timeout)
    except asyncio.TimeoutError as err:
        raise AsyncTimeoutError(operation, timeout) from err


async def with_db_timeout(
    coro: Awaitable[T],
    operation: str = "database_operation",
) -> T:
    """Execute database operation with standard timeout.

    Convenience wrapper using DEFAULT_DB_TIMEOUT.

    Args:
        coro: The database coroutine to execute
        operation: Name of operation for error messages

    Returns:
        Result of the coroutine

    Raises:
        AsyncTimeoutError: If operation times out
    """
    return await with_timeout(coro, timeout=DEFAULT_DB_TIMEOUT, operation=operation)


def timeout_decorator(
    timeout: float = DEFAULT_DB_TIMEOUT,
    operation: str | None = None,
) -> Callable[[F], F]:
    """Decorator to add timeout to async functions.

    Args:
        timeout: Timeout in seconds
        operation: Operation name (defaults to function name)

    Usage:
        @timeout_decorator(timeout=30, operation="fetch_workflow")
        async def fetch_workflow(workflow_id: str):
            ...
    """

    def decorator(func: F) -> F:
        @wraps(func)
        async def wrapper(*args: Any, **kwargs: Any) -> Any:
            op_name = operation or func.__name__
            return await with_timeout(
                func(*args, **kwargs),
                timeout=timeout,
                operation=op_name,
            )

        return wrapper  # type: ignore[return-value]

    return decorator


__all__ = [
    "AsyncTimeoutError",
    "DEFAULT_DB_TIMEOUT",
    "DEFAULT_POOL_TIMEOUT",
    "timeout_decorator",
    "with_db_timeout",
    "with_timeout",
]
