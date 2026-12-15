"""
--- yaml
title: retry
file_name: retry.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/dispatch/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Retry Logic and Rate Limiting

Exponential backoff with jitter for API resilience.

Sprint 028: STORY-028-004
"""

import asyncio
import logging
import random
from collections.abc import Awaitable, Callable
from dataclasses import dataclass
from typing import TypeVar

logger = logging.getLogger(__name__)

T = TypeVar("T")


@dataclass(frozen=True)
class RetryConfig:
    """Configuration for retry behavior."""

    max_retries: int = 3
    """Maximum number of retry attempts."""

    base_delay_seconds: float = 1.0
    """Base delay between retries (exponential backoff base)."""

    max_delay_seconds: float = 60.0
    """Maximum delay cap."""

    exponential_base: float = 2.0
    """Exponential backoff multiplier."""

    jitter_fraction: float = 0.1
    """Random jitter as fraction of delay (0.1 = ±10%)."""

    retry_on_timeout: bool = True
    """Whether to retry on timeout errors."""

    retry_on_rate_limit: bool = True
    """Whether to retry on rate limit (429) errors."""

    @classmethod
    def aggressive(cls) -> "RetryConfig":
        """Aggressive retry config for critical operations."""
        return cls(
            max_retries=5,
            base_delay_seconds=0.5,
            max_delay_seconds=30.0,
        )

    @classmethod
    def conservative(cls) -> "RetryConfig":
        """Conservative retry config for non-critical operations."""
        return cls(
            max_retries=2,
            base_delay_seconds=2.0,
            max_delay_seconds=120.0,
        )


def calculate_backoff_delay(
    attempt: int,
    config: RetryConfig,
) -> float:
    """Calculate delay for retry attempt with exponential backoff and jitter.

    Args:
        attempt: Current attempt number (0-indexed)
        config: Retry configuration

    Returns:
        Delay in seconds
    """
    # Exponential backoff: base * (multiplier ^ attempt)
    delay = config.service_base_delay_seconds * (config.exponential_base**attempt)

    # Cap at max delay
    delay = min(delay, config.max_delay_seconds)

    # Add jitter (±jitter_fraction)
    jitter_range = delay * config.jitter_fraction
    jitter = random.uniform(-jitter_range, jitter_range)
    delay = max(0.1, delay + jitter)  # Ensure minimum 100ms

    return delay


def is_retryable_error(error: Exception, config: RetryConfig) -> bool:
    """Check if an error should trigger a retry.

    Args:
        error: The exception that occurred
        config: Retry configuration

    Returns:
        True if the error is retryable
    """
    error_str = str(error).lower()
    error_type = type(error).__name__

    # Timeout errors
    if config.retry_on_timeout:
        if isinstance(error, asyncio.TimeoutError):
            return True
        if "timeout" in error_str:
            return True

    # Rate limit errors (HTTP 429)
    if config.retry_on_rate_limit:
        if "429" in error_str or "rate" in error_str and "limit" in error_str:
            return True
        if "overloaded" in error_str:
            return True

    # Transient network errors
    transient_indicators = [
        "connection",
        "network",
        "temporary",
        "unavailable",
        "503",
        "502",
        "504",
    ]
    if any(indicator in error_str for indicator in transient_indicators):
        return True

    # Anthropic-specific retryable errors
    if "anthropic" in error_type.lower():
        if any(err in error_str for err in ["overloaded", "rate_limit", "internal_error"]):
            return True

    return False


async def with_retry(
    operation: Callable[[], Awaitable[T]],
    config: RetryConfig | None = None,
    operation_name: str = "operation",
) -> tuple[T, int]:
    """Execute an async operation with retry logic.

    Args:
        operation: Async callable to execute
        config: Retry configuration (defaults to RetryConfig())
        operation_name: Name for logging

    Returns:
        Tuple of (result, retry_count)

    Raises:
        The last exception if all retries exhausted
    """
    config = config or RetryConfig()
    last_error: Exception | None = None

    for attempt in range(config.max_retries + 1):
        try:
            result = await operation()
            if attempt > 0:
                logger.info(f"{operation_name} succeeded on attempt {attempt + 1} after {attempt} retries")
            return result, attempt

        except Exception as e:
            last_error = e

            if attempt >= config.max_retries:
                logger.warning(f"{operation_name} failed after {attempt + 1} attempts: {e}")
                raise

            if not is_retryable_error(e, config):
                logger.warning(f"{operation_name} failed with non-retryable error: {e}")
                raise

            delay = calculate_backoff_delay(attempt, config)
            logger.info(f"{operation_name} attempt {attempt + 1} failed: {e}. Retrying in {delay:.2f}s...")

            await asyncio.sleep(delay)

    # Should never reach here, but satisfy type checker
    if last_error:
        raise last_error
    raise RuntimeError(f"{operation_name} failed unexpectedly")


class RateLimiter:
    """Token bucket rate limiter for API calls.

    Implements a simple token bucket algorithm to limit request rate.
    """

    def __init__(
        self,
        requests_per_minute: int = 60,
        burst_size: int | None = None,
    ) -> None:
        """Initialize rate limiter.

        Args:
            requests_per_minute: Sustained request rate limit
            burst_size: Maximum burst size (defaults to requests_per_minute)
        """
        self._rate = requests_per_minute / 60.0  # tokens per second
        self._burst_size = burst_size or requests_per_minute
        self._tokens = float(self._burst_size)
        self._last_refill = asyncio.get_event_loop().time()
        self._lock = asyncio.Lock()

    async def acquire(self, timeout: float | None = None) -> bool:
        """Acquire a token, waiting if necessary.

        Args:
            timeout: Maximum time to wait for a token (None = wait forever)

        Returns:
            True if token acquired, False if timeout
        """
        start_time = asyncio.get_event_loop().time()

        while True:
            async with self._lock:
                self._refill()

                if self._tokens >= 1.0:
                    self._tokens -= 1.0
                    return True

                # Calculate wait time for next token
                wait_time = (1.0 - self._tokens) / self._rate

            # Check timeout
            if timeout is not None:
                elapsed = asyncio.get_event_loop().time() - start_time
                if elapsed + wait_time > timeout:
                    return False

            await asyncio.sleep(min(wait_time, 0.1))  # Poll every 100ms max

    def _refill(self) -> None:
        """Refill tokens based on elapsed time."""
        now = asyncio.get_event_loop().time()
        elapsed = now - self._last_refill
        self._last_refill = now

        # Add tokens based on elapsed time
        self._tokens = min(
            self._burst_size,
            self._tokens + elapsed * self._rate,
        )

    @property
    def available_tokens(self) -> float:
        """Return approximate number of available tokens."""
        return self._tokens


# Default rate limiter for Anthropic API (60 RPM for basic tier)
_default_rate_limiter: RateLimiter | None = None


def get_rate_limiter(requests_per_minute: int = 60) -> RateLimiter:
    """Get or create the default rate limiter."""
    global _default_rate_limiter
    if _default_rate_limiter is None:
        _default_rate_limiter = RateLimiter(requests_per_minute=requests_per_minute)
    return _default_rate_limiter
