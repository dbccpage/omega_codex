"""Python validation entry points for the omega_contracts mirror."""

from __future__ import annotations
from pydantic import ConfigDict



from pydantic.dataclasses import dataclass
from typing import Any

from .contract_corpus import ContractValidationReport, CorpusValidationStatus, validate_contract_corpus


@dataclass(config=ConfigDict(arbitrary_types_allowed=True, frozen=True))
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
    summary = report.summary_dict()
    return ValidationDecision(
        ok=report.status is CorpusValidationStatus.COMPLETE,
        code="OMEGA_CONTRACTS_MIRROR_OK"
        if report.status is CorpusValidationStatus.COMPLETE
        else ("OMEGA_CONTRACTS_MIRROR_INVALID" if summary["status"] == "INVALID" else "OMEGA_CONTRACTS_MIRROR_INCOMPLETE"),
        message="Corpus discovery/dispatch result; parsing and partial shape checks do not establish operational enforcement.",
        details=summary,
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



