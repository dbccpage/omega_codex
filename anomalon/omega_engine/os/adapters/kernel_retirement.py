"""Typed refusal for OEOS adapters built on the retired higher-operad kernel.

The Python kernel (`omega_engine/kernel/higher_operad`, bar `result.py`) was
retired in f4c6fcf3. Its Rust successor, `omega_engine/crates_rs/
omega_operad_theory`, has no Python seam yet, so under
RULE_RUST_CRATES_RS_EXCLUSIVE_001 the adapters that needed it fail closed here
instead of raising import errors.

AuthorityEffect: None.
"""

from __future__ import annotations

from anomalon.omega_engine.operations.domain.rop.result import Err, Refusal

RUNTIME_RETIRED = "RUNTIME_RETIRED"
KERNEL_RETIRED_MESSAGE = (
    "the Python higher-operad kernel is retired; its Rust successor "
    "omega_engine/crates_rs/omega_operad_theory has no Python seam yet"
)


def kernel_retired(locus: str, message: str = KERNEL_RETIRED_MESSAGE) -> Err[Refusal]:
    """A diagnostic refusal; it executes, admits and authorizes nothing."""
    return Err(Refusal(code=RUNTIME_RETIRED, message=message, locus=locus))


__all__ = ["KERNEL_RETIRED_MESSAGE", "RUNTIME_RETIRED", "kernel_retired"]
