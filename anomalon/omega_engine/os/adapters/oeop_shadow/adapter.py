"""Retired: effect-free LicensedTerm evaluation for the WAS shadow host.

`WasShadowHostAdapter` evaluated a `LicensedTerm` from the Python higher-operad
kernel, retired in f4c6fcf3 (see `..kernel_retirement`). Both entry points now
fail closed with a typed `RUNTIME_RETIRED` refusal: nothing is dispatched,
evaluated, stored or replayed. The receipt and capability models in
`models.py` do not depend on the kernel and are unchanged. The evaluation
implementation remains in git history before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from anomalon.omega_engine.operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired
from .models import ApplicationReceipt, HostCapability, ReplayReceipt

_LOCUS = "anomalon.omega_engine.os.adapters.oeop_shadow"


class WasShadowHostAdapter:
    """Retired shadow host; every call refuses without evaluating anything."""

    def __init__(self, cas_root: str | None = None) -> None:
        self.cas_root = cas_root

    def dispatch(
        self,
        licensed_term: Any,
        capability: HostCapability,
        input_payload: Mapping[str, Any] | bytes | str = b"",
    ) -> Result[ApplicationReceipt, Refusal]:
        del licensed_term, capability, input_payload
        return kernel_retired(_LOCUS)

    def replay_verify(
        self,
        receipt: ApplicationReceipt,
        licensed_term: Any,
        capability: HostCapability,
        input_payload: Mapping[str, Any] | bytes | str = b"",
    ) -> Result[ReplayReceipt, Refusal]:
        del receipt, licensed_term, capability, input_payload
        return kernel_retired(_LOCUS)
