"""Native Level Engine adapter. AuthorityEffect: None.

Sends one ``{"family", "op", ...}`` request to the Rust host action
``level_engine`` (``level_engine_file`` above the envelope ceiling) and
returns the decoded answer. It decides nothing itself. An engine refusal
keeps the engine's code (``NativeRefusal``); a missing host, a transport
failure or an unreadable answer is ``LEVEL_ENGINE_NATIVE_UNAVAILABLE``, never
a Python fallback.
"""

from __future__ import annotations

import re
from collections.abc import Mapping
from typing import Any

from omega_engine_pfp.infrastructure.level_engine.host.context import ContextRefusal
from omega_engine_pfp.infrastructure.level_engine.host.native_port import (
    NativeRefusal,
    register_native,
)

ACTION = "level_engine"
FILE_ACTION = "level_engine_file"
_CODED = re.compile(r"^([A-Z][A-Z0-9_-]*)(?:: (.*))?$", re.DOTALL)


def _unavailable(detail: str) -> ContextRefusal:
    return ContextRefusal("LEVEL_ENGINE_NATIVE_UNAVAILABLE", f"native Level Engine unavailable: {detail}")


class RustLevelEngine:
    """Evaluate Level Engine operations through the native host."""

    def __init__(self, host: Any | None = None) -> None:
        self._host = host

    def _resolved_host(self) -> Any:
        if self._host is None:
            from omega_engine_operating_system.adapters.rust_host.ffi import (
                RustSymbolGameHost,
            )

            self._host = RustSymbolGameHost()
        return self._host

    def evaluate(self, request: Mapping[str, Any]) -> Any:
        try:
            response = self._resolved_host().invoke_runtime_with_file(
                ACTION, dict(request), file_action=FILE_ACTION)
        except Exception as error:  # the host could not be started at all
            raise _unavailable(type(error).__name__) from error
        value = getattr(response, "value", None)
        if not isinstance(value, Mapping):
            error = getattr(response, "error", response)
            raise _unavailable(f"{getattr(error, 'code', '')} {getattr(error, 'message', error)}".strip())
        if not value.get("success"):
            text = str(value.get("error"))
            coded = _CODED.match(text)
            if coded is None or coded.group(1).startswith("HOST_") or coded.group(1).startswith("UNKNOWN_LEVEL"):
                raise _unavailable(text)
            raise NativeRefusal(coded.group(1), coded.group(2) or "")
        if "result" not in value:
            raise _unavailable("the host answered without a result")
        return value["result"]


def bind() -> None:
    """Register the native adapter; called by every composition root."""
    register_native(RustLevelEngine())


bind()
