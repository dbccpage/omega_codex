"""Harness-event chain verification by the native engine. AuthorityEffect: None.

The adapter behind :class:`EventChainVerifierPort`. It sends a task's events, in
their canonical form, to the runtime action ``oeos_verify_event_chain``. Rust
(``omega_task_harness::harness_event_v1``) owns the eleven-state lifecycle and the
``omega.oeos.harness-event.v1`` schema; this file decides nothing about it.

What stays here only binds the answer to the request: the native event count and
chain tip must equal the events that were sent, or the answer is refused as
``EVENT_CHAIN_VERDICT_MISMATCH``. A transport failure is raised as
``EVENT_CHAIN_VERIFIER_UNAVAILABLE`` with the seam's code as detail. There is no
fallback to the Python verifier.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from anomalon.omega_engine.operations.domain.rop.result import Err

from ...domain import HarnessEventV1, TaskInvariantError, TaskStateV1
from .ffi import RustSymbolGameHost

VERIFY_ACTION = "oeos_verify_event_chain"
VERDICT_SCHEMA = "omega.oeos.event-chain-verdict.v1"


class NativeEventChainVerifier:
    """``EventChainVerifierPort`` over the native host; one subprocess per call."""

    def __init__(self, host: RustSymbolGameHost | None = None) -> None:
        self._host = host or RustSymbolGameHost()

    def verify_canonical(self, events: list[dict[str, object]]) -> Mapping[str, Any]:
        """Return the native ``{"ok": ...}`` or ``{"error": ...}`` answer as sent."""
        outcome = self._host.invoke_runtime(VERIFY_ACTION, {"events": events})
        if isinstance(outcome, Err):
            raise TaskInvariantError("EVENT_CHAIN_VERIFIER_UNAVAILABLE", outcome.error.code)
        native = outcome.value
        result = native.get("result")
        if native.get("success") is not True or not isinstance(result, dict):
            raise TaskInvariantError(
                "EVENT_CHAIN_VERIFIER_UNAVAILABLE", str(native.get("error") or "no result")
            )
        return result

    def verify(self, events: tuple[HarnessEventV1, ...]) -> TaskStateV1:
        if type(events) is not tuple or not all(type(e) is HarnessEventV1 for e in events):
            raise TaskInvariantError("INVALID_EVENT", "event type differs")
        answer = self.verify_canonical([event.to_canonical() for event in events])
        if "error" in answer:
            error = answer["error"]
            raise TaskInvariantError(str(error["code"]), str(error["message"]))
        verdict = answer["ok"]
        tip = events[-1].event_digest if events else None
        if (
            verdict.get("schema") != VERDICT_SCHEMA
            or verdict.get("event_count") != len(events)
            or verdict.get("chain_tip") != tip
        ):
            raise TaskInvariantError(
                "EVENT_CHAIN_VERDICT_MISMATCH", "native verdict differs from the events sent"
            )
        return TaskStateV1(verdict["state"])


__all__ = ["NativeEventChainVerifier", "VERIFY_ACTION"]
