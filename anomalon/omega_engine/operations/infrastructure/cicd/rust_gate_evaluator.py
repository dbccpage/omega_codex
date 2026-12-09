"""Native local-CI gate evaluator adapter.

Sends the canonical bytes of one `omega.policy.local_ci_gate_request.v1` request to the Rust
host action `local_ci_gate_evaluate` (`omega_policy::local_ci_gates`) and
returns the decoded receipt. It decides nothing itself: a missing host, a
transport failure or an unreadable answer is the typed refusal
`VERIFIER_ADAPTER_UNAVAILABLE`, never a Python fallback.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/infrastructure/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:infrastructure:cicd:rust_gate_evaluator:v1
Scope fence: Thin FFI transport adapter to omega_policy::local_ci_gates; creates no execution authority.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from anomalon.omega_engine.operations.domain.cicd.errors import (
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
)
from anomalon.omega_engine.operations.domain.cicd.protocols import register_gate_evaluator
from anomalon.omega_engine.operations.infrastructure.cicd.serialization import (
    _canonical_value_bytes,
)

ACTION = "local_ci_gate_evaluate"


def _unavailable(detail: str) -> LocalCiReceiptError:
    return LocalCiReceiptError(
        LocalCiReceiptErrorCode.VERIFIER_ADAPTER_UNAVAILABLE,
        f"native gate evaluator unavailable: {detail}",
    )


class RustGateEvaluator:
    """Evaluate gate results through the native host."""

    def __init__(self, host: Any | None = None) -> None:
        self._host = host

    def _resolved_host(self) -> Any:
        if self._host is None:
            from anomalon.omega_engine.os.adapters.rust_host.ffi import (
                RustSymbolGameHost,
            )

            self._host = RustSymbolGameHost()
        return self._host

    def evaluate(self, request: Mapping[str, Any]) -> Mapping[str, Any]:
        text = _canonical_value_bytes(dict(request)).decode("utf-8")
        try:
            response = self._resolved_host().invoke_runtime(ACTION, {"request": text})
        except (
            OSError,
            RuntimeError,
            ValueError,
            TypeError,
            LookupError,
            AttributeError,
            ImportError,
        ) as error:
            raise _unavailable(type(error).__name__) from error
        value = getattr(response, "value", None)
        if not isinstance(value, Mapping):
            raise _unavailable(str(getattr(response, "error", response)))
        if not value.get("success"):
            raise _unavailable(str(value.get("error")))
        receipt = value.get("result")
        if not isinstance(receipt, Mapping):
            raise _unavailable("the host answered without a receipt")
        return receipt


register_gate_evaluator(RustGateEvaluator())
