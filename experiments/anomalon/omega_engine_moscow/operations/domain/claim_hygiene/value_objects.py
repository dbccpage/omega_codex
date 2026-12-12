"""Value objects for Claim Hygiene Linter (U22).

AuthorityEffect: None.
"""
from __future__ import annotations

from dataclasses import dataclass

from .enums import FindingCode, FindingSeverity


@dataclass(frozen=True, slots=True)
class ClaimBinding:
    """Number binding specification from claims.bind.yaml."""

    anchor: str
    value: str | int | float
    receipt: str
    pointer: str


@dataclass(frozen=True, slots=True)
class LintFinding:
    """Diagnostic finding reported by the claim hygiene linter."""

    code: FindingCode
    message: str
    locus: str
    severity: FindingSeverity = FindingSeverity.CRITICAL


@dataclass(frozen=True, slots=True)
class LintReport:
    """Summary report of linting a document."""

    document_path: str
    findings: tuple[LintFinding, ...]
    passed: bool
    authority_effect: str = "None"
