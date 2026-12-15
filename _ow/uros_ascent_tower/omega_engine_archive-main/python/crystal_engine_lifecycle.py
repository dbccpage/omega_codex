"""
--- yaml
title: crystal_engine_lifecycle
file_name: crystal_engine_lifecycle.py
file_location: ~/anomalon/anomalon_kernel/domain/rules/crystal_engine_lifecycle.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Hardened Lambda (Crystallized): Engine Lifecycle Triad.

Topic: engine_lifecycle
Outcome: invoke_complete_error_triad
Stability: 12 convergences (observed across 12+ engines)
Energy Saved: 8000 tokens/invocation
Crystallized: 2026-02-15T05:35:00

Pattern: Every engine that emits to the Event Spine follows the same
attempt -> complete | error triad. This lambda extracts it.

Note: The 'attempt' event is emitted BEFORE operation() to record intent.
      The 'complete' or 'error' event is emitted AFTER to record outcome.
      This maintains causal ordering in the Event Spine.
"""

from __future__ import annotations

from typing import Callable, TypeVar

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

__all__ = ["run", "EngineDetails"]

T = TypeVar("T")

# Type alias for engine details (structured, not Any)
EngineDetails = dict[str, str | int | float | bool | None]


def run(
    engine_name: str,
    operation: Callable[[], T],
    details: EngineDetails | None = None,
) -> Result[T, str]:
    """Execute an operation within the Event Spine lifecycle triad.

    Lifecycle:
        1. Emit 'attempt' event (intent recorded)
        2. Run operation
        3. Emit 'complete' on success OR 'error' on failure (outcome recorded)
        4. Return Result[T, str]

    This is the Kleisli(Result) wrapper that every engine should use.

    Args:
        engine_name: Identifier for the engine (used in Event Spine subject_id).
        operation: Zero-argument callable that performs the engine's work.
        details: Optional structured metadata for the attempt event.

    Returns:
        Ok(result) on success, Err(message) on failure.
    """
    from anomalon_kernel.application.agents.event_spine import get_event_spine, make_event

    spine = get_event_spine()
    event_details = details or {}

    # Record intent (BEFORE operation — this is 'attempt', not 'success')
    spine.emit_fire_and_forget(
        make_event(
            event_type="attempt",
            subject_id=engine_name,
            subject_type="engine",
            details=event_details,
        )
    )

    try:
        result = operation()
    except (KeyboardInterrupt, SystemExit):
        # Re-raise system-level exceptions without logging as errors
        raise
    except Exception as e:  # noqa: BLE001 - intentional catch-all for engine errors
        # Record failure outcome
        spine.emit_fire_and_forget(
            make_event(
                event_type="error",
                subject_id=engine_name,
                subject_type="engine",
                severity="ERROR",
                details={"error": str(e), "error_type": type(e).__name__},
            )
        )
        return Err(str(e))

    # Record success outcome (AFTER operation completed)
    spine.emit_fire_and_forget(
        make_event(
            event_type="complete",
            subject_id=engine_name,
            subject_type="engine",
            details={"success": True},
        )
    )

    return Ok(result)
