"""
--- yaml
title: resilient_api
file_name: resilient_api.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/resilient_api.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Resilient Kernel API layer: fail-forward across T3/T4/T5 providers.

Implements II.C kernel_tiered_inference: API error handling. Order:
OpenAI -> Anthropic -> Google. Every API error logged to Event Spine
with error code (429, 401). No silent failures. Sprint 126.
"""

from __future__ import annotations

from typing import Any, Callable, TypeVar

import structlog

from anomalon_kernel.infrastructure.persistence.sprint_events import (
    EventStoreProtocol,
    EventType,
    SprintEvent,
)

logger = structlog.get_logger(__name__)

T = TypeVar("T")

DEFAULT_PROVIDER_PRIORITY: tuple[str, ...] = ("openai", "anthropic", "google")


def _error_code_from_exception(exc: BaseException) -> str | None:
    code = getattr(exc, "status_code", None)
    if code is not None:
        return str(code)
    response = getattr(exc, "response", None)
    if response is not None:
        status = getattr(response, "status_code", None)
        if status is not None:
            return str(status)
    msg = str(exc).lower()
    if "429" in msg or "quota" in msg or "rate limit" in msg:
        return "429"
    if "401" in msg or "auth" in msg or "unauthorized" in msg:
        return "401"
    return None


def _is_quota_or_auth_failure(exc: BaseException) -> bool:
    code = _error_code_from_exception(exc)
    if code in ("429", "401", "403"):
        return True
    msg = str(exc).lower()
    return (
        "quota" in msg
        or "rate limit" in msg
        or "insufficient_quota" in msg
        or "authentication" in msg
        or "unauthorized" in msg
    )


def record_api_error(
    event_store: EventStoreProtocol,
    provider: str,
    error_code: str | None,
    message: str,
    *,
    sprint_id: str = "kernel",
) -> None:
    """Append KERNEL_API_ERROR to Event Spine."""
    event = SprintEvent.create(
        EventType.KERNEL_API_ERROR,
        sprint_id=sprint_id,
        phase="api",
        step_name=provider,
        error_code=error_code or "unknown",
        message=message[:500],
    )
    event_store.append(event)


def resilient_call(
    provider_priority: tuple[str, ...] = DEFAULT_PROVIDER_PRIORITY,
    event_store: EventStoreProtocol | None = None,
    sprint_id: str = "kernel",
) -> Callable[[Callable[..., T]], Callable[..., T]]:
    """Decorator: try providers in order; log each failure to Event Spine; raise when all fail."""

    def decorator(func: Callable[..., T]) -> Callable[..., T]:
        def wrapper(*args: Any, **kwargs: Any) -> T:
            last_exception: Exception | None = None
            for provider in provider_priority:
                try:
                    return func(*args, **kwargs, provider=provider)
                except Exception as e:
                    last_exception = e
                    code = _error_code_from_exception(e)
                    msg = str(e)
                    logger.warning(
                        "api_provider_failed",
                        provider=provider,
                        error_code=code,
                        message=msg[:200],
                        exc_info=True,
                    )
                    if event_store is not None:
                        record_api_error(
                            event_store, provider, code, msg, sprint_id=sprint_id
                        )
                    if not _is_quota_or_auth_failure(e):
                        raise
            raise RuntimeError(
                "All Tier 3/4/5 API resources exhausted."
            ) from last_exception

        return wrapper

    return decorator
