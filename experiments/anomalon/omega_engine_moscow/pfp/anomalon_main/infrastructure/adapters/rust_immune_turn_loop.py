"""Native adapter for the legacy PFP immune turn loop. AuthorityEffect: None.

Sends one request to the Rust host action ``pfp_immune_turn_loop``
(``omega_epistemic_immune_system::pfp_turn_loop``) and returns the decided
value. It decides nothing itself: a missing host, a transport failure or an
unreadable answer is ``IMMUNE_KERNEL_UNAVAILABLE``; a refusal of the rule is
``ImmuneKernelRefusal`` with the rule's code. Importing this module binds it
as the immune kernel.
"""

from __future__ import annotations

from typing import Any, Mapping

from omega_engine_pfp.domain.bounded_contexts.governance.immune.ports import (
    ImmuneKernelRefusal,
    register_immune_kernel,
)

ACTION = "pfp_immune_turn_loop"


def _unavailable(detail: str) -> ImmuneKernelRefusal:
    return ImmuneKernelRefusal(
        "IMMUNE_KERNEL_UNAVAILABLE", f"IMMUNE_KERNEL_UNAVAILABLE: {detail}"
    )


class RustImmuneTurnLoop:
    """Evaluate legacy immune turn-loop requests through the native host."""

    def __init__(self, host: Any | None = None) -> None:
        self._host = host

    def _resolved_host(self) -> Any:
        if self._host is None:
            from omega_engine_operating_system.adapters.rust_host.ffi import (
                RustSymbolGameHost,
            )

            self._host = RustSymbolGameHost()
        return self._host

    def decide(self, request: Mapping[str, Any]) -> Mapping[str, Any]:
        try:
            response = self._resolved_host().invoke_runtime(ACTION, dict(request))
        except Exception as error:  # the host could not be started at all
            raise _unavailable(type(error).__name__) from error
        value = getattr(response, "value", None)
        if not isinstance(value, Mapping):
            error = getattr(response, "error", response)
            raise _unavailable(str(getattr(error, "message", error)))
        if value.get("success") is not True:
            refusal = value.get("refusal")
            if isinstance(refusal, Mapping):
                code, message = refusal.get("code"), refusal.get("message")
                if isinstance(code, str) and code and isinstance(message, str):
                    raise ImmuneKernelRefusal(code, message)
            elif isinstance(value.get("error"), str) and value["error"]:
                raise _unavailable(value["error"])
            raise _unavailable("the host answered a failure without a refusal")
        result = value.get("result")
        if not isinstance(result, Mapping):
            raise _unavailable("the host answered without a result")
        refusal = result.get("refusal")
        if isinstance(refusal, Mapping):
            raise ImmuneKernelRefusal(str(refusal.get("code")), str(refusal.get("message")))
        return result


register_immune_kernel(RustImmuneTurnLoop())

__all__ = ["ACTION", "RustImmuneTurnLoop"]
