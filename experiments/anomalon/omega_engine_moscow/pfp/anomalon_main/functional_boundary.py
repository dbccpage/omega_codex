"""Fail closed when legacy Python code would calculate named functionals.

Phi1, Gamma2, and Xi values must originate in
``omega_engine/crates_rs/omega_functional/src``. A caller may still use
Python for packets, proposals, and display; it may not mint these values.
"""

from __future__ import annotations

from typing import Any

from omega_engine_operations.domain.rop.result import Err, Refusal, Result
from omega_engine_pfp.domain.errors.exceptions import RefusalError

FUNCTIONAL_OWNER = "omega_engine/crates_rs/omega_functional/src"
REFUSAL_CODE = "RUST_FUNCTIONAL_REQUIRED"


class RustFunctionalRequired(RefusalError, ValueError):
    """A legacy Python metric producer has no Rust functional adapter."""

    code = REFUSAL_CODE

    def __init__(self, source: str) -> None:
        self.source = source
        super().__init__(
            f"{REFUSAL_CODE}: {source} cannot calculate Phi1, Gamma2, or Xi "
            f"in Python; {FUNCTIONAL_OWNER} is the sole calculator. "
            "A Rust-backed adapter is required."
        )

    def as_refusal(self) -> Refusal:
        return Refusal(
            code=self.code,
            message=str(self),
            locus=self.source,
        )


def rust_functional_refusal(source: str) -> Refusal:
    return Refusal(
        code=REFUSAL_CODE,
        message=(
            f"{REFUSAL_CODE}: {source} cannot calculate Phi1, Gamma2, or Xi "
            f"in Python; {FUNCTIONAL_OWNER} is the sole calculator. "
            "A Rust-backed adapter is required."
        ),
        locus=source,
    )


def require_rust_functional_result(source: str) -> Result[Any, Refusal]:
    return Err(rust_functional_refusal(source))


def require_rust_functional(source: str) -> None:
    """Stop a legacy producer before it computes or writes named metrics."""
    raise RustFunctionalRequired(source)


__all__ = [
    "FUNCTIONAL_OWNER",
    "REFUSAL_CODE",
    "RustFunctionalRequired",
    "require_rust_functional",
    "require_rust_functional_result",
    "rust_functional_refusal",
]
