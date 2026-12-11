"""The native Level Engine port. AuthorityEffect: None.

The ladder certifier, the binding digests and the gate, freeze, pin,
preflight, injection and Lean-audit verdicts are computed by the Rust host
action ``level_engine`` (``omega_lifts::level_engine``). Use cases call
``evaluate`` here; the composition root registers the adapter that reaches
the host. Nothing is computed in Python when no adapter is registered: that
is the typed refusal ``LEVEL_ENGINE_NATIVE_UNAVAILABLE``.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any, Protocol

from omega_engine_pfp.infrastructure.level_engine.host.context import ContextRefusal


class NativeRefusal(ContextRefusal):
    """A refusal the native engine answered, with the engine's exact code."""

    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(code, detail)
        self.detail = detail
        # The engine's text: the code alone when there is no detail.
        self.args = (f"{code}: {detail}" if detail else code,)


class LevelEngineNativePort(Protocol):
    def evaluate(self, request: Mapping[str, Any]) -> Any: ...


_NATIVE: LevelEngineNativePort | None = None


def register_native(port: LevelEngineNativePort | None) -> None:
    """Register (or, with None, clear) the adapter that reaches the host."""
    global _NATIVE
    _NATIVE = port


def evaluate(family: str, op: str, **payload: Any) -> Any:
    """Answer one native operation, or raise its typed refusal."""
    if _NATIVE is None:
        raise ContextRefusal("LEVEL_ENGINE_NATIVE_UNAVAILABLE", "no native Level Engine adapter is registered")
    return _NATIVE.evaluate({"family": family, "op": op, **payload})


def check(op: str, **payload: Any) -> Any:
    """One gate, freeze, pin or audit decision."""
    return evaluate("check", op, **payload)


__all__ = ("LevelEngineNativePort", "NativeRefusal", "check", "evaluate", "register_native")
