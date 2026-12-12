"""Derivation Map Operad Report Value Object.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class DerivationMapOperadReport:
    """Declared composition preflight; it does not attest native verification."""

    prompt_uris: tuple[str, ...]
    operation_ids: tuple[str, ...]
    composite_signature: str
    total_locked_constraints: int
    residual_degrees_of_freedom: int
    collected_antibody_ids: tuple[str, ...]
    collected_anti_op_ids: tuple[str, ...]
    status: str  # "PASS" or "REFUSED"
    refusal_code: str | None = None
    refusal_message: str | None = None
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.status not in {"PASS", "REFUSED"} or self.authority_effect != "None":
            raise ValueError("Invalid derivation report status or authority")
        if any(type(n) is not int or n < 0 for n in (
            self.total_locked_constraints, self.residual_degrees_of_freedom
        )):
            raise ValueError("Declared-check counts must be nonnegative integers")
        if self.status == "PASS" and (
            self.residual_degrees_of_freedom or self.refusal_code is not None
            or self.refusal_message is not None
        ):
            raise ValueError("PASS cannot retain refused or outstanding checks")
        if self.status == "REFUSED" and (
            type(self.refusal_code) is not str or not self.refusal_code.strip()
            or type(self.refusal_message) is not str or not self.refusal_message.strip()
        ):
            raise ValueError("REFUSED requires a code and message")


__all__ = ["DerivationMapOperadReport"]
