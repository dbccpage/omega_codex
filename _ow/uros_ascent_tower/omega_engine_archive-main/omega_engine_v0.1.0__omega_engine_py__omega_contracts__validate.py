"""Python validation entry points for the omega_contracts mirror."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .contract_corpus import ContractValidationReport, validate_contract_corpus


@dataclass(frozen=True)
class ValidationDecision:
    ok: bool
    code: str
    message: str
    details: dict[str, Any]

    def require_ok(self) -> "ValidationDecision":
        if not self.ok:
            raise ValueError(f"{self.code}: {self.message}")
        return self


def validate_python_contract_mirror() -> ValidationDecision:
    report = validate_contract_corpus()
    return ValidationDecision(
        ok=report.ok,
        code="OMEGA_CONTRACTS_MIRROR_OK"
        if report.ok
        else "OMEGA_CONTRACTS_MIRROR_INVALID",
        message="Python contract mirror corpus validation completed.",
        details=report.summary_dict(),
    )


def validate() -> ValidationDecision:
    return validate_python_contract_mirror()


__all__ = [
    "ContractValidationReport",
    "ValidationDecision",
    "validate",
    "validate_contract_corpus",
    "validate_python_contract_mirror",
]
