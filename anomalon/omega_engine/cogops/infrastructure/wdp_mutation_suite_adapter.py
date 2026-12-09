"""Native binding for the mutation bridge's suite analysis.

The kill matrix goes to `omega_wdp::mutation_suite` through the host action
`wdp_mutation_suite_analyse`; the answer comes back unchanged. A transport
failure or native refusal raises `BridgeRefusal`, never a Python fallback.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_cognitive_operations.domain.mutation_bridge import BridgeRefusal
from anomalon.omega_engine.os.adapters.rust_host.ffi import RustSymbolGameHost
from anomalon.omega_engine.operations.domain.rop.result import Err

ACTION = "wdp_mutation_suite_analyse"


class NativeSuiteKernel:
    """`SuiteKernelPort` over the owning Rust host, one invocation per suite."""

    def __init__(self, host: RustSymbolGameHost | None = None) -> None:
        self._host = host

    def analyse(self, request: Mapping[str, Any]) -> Mapping[str, Any]:
        host = self._host if self._host is not None else RustSymbolGameHost()
        outcome = host.invoke_runtime(ACTION, dict(request))
        if isinstance(outcome, Err):
            error = outcome.error
            raise BridgeRefusal("VERIFIER_ADAPTER_UNAVAILABLE", f"{error.code}: {error.message}")
        envelope = outcome.value
        if envelope.get("success") is not True:
            text = str(envelope.get("error") or "")
            code, _, detail = text.partition(": ")
            raise BridgeRefusal(code or "NATIVE_REFUSED", detail or text)
        result = envelope.get("result")
        if not isinstance(result, Mapping):
            raise BridgeRefusal("NATIVE_REPLY_INVALID", "the native result is not a mapping")
        return result
