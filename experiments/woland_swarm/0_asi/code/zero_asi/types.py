"""Shared fail-closed types, DDC alphabet, and exact arithmetic guards for 0_asi."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Literal

AUTHORITY_EFFECT: Literal["None"] = "None"
DDC_ALPHABET: tuple[str, ...] = ("E", "R", "C", "I", "Λ", "D", "M", "T")

ProvenanceTag = Literal[
    "VerifierProduced",
    "ModelProposedUnchecked",
    "FixtureDrivenStructuralDemo",
]

DdcLetter = Literal["E", "R", "C", "I", "Λ", "D", "M", "T"]


class Refusal(Exception):
    """Explicit fail-closed refusal carrying a typed refusal code."""

    def __init__(self, code: str) -> None:
        self.code = code
        super().__init__(code)


def require_int(value: Any, name: str = "value") -> int:
    """Reject bool subclasses when strict integer semantics are required."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be a non-bool int, got {type(value).__name__}")
    return value


def require_fraction(value: Any, name: str = "value") -> Fraction:
    """Convert non-bool int/Fraction strictly to exact Fraction."""
    if isinstance(value, bool):
        raise TypeError(f"{name} must not be bool")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    raise TypeError(f"{name} must be int or Fraction, got {type(value).__name__}")


@dataclass(frozen=True)
class DiagnosticMasses:
    """Separated exact l1 coboundary distance phi_1 and 2-cell defect gamma_2."""

    phi_1: Fraction
    gamma_2: Fraction

    def __post_init__(self) -> None:
        require_fraction(self.phi_1, "phi_1")
        require_fraction(self.gamma_2, "gamma_2")
        if self.phi_1 < 0 or self.gamma_2 < 0:
            raise ValueError("Diagnostic masses must be nonnegative")

    def to_dict(self) -> dict[str, str]:
        return {
            "phi_1": f"{self.phi_1.numerator}/{self.phi_1.denominator}",
            "gamma_2": f"{self.gamma_2.numerator}/{self.gamma_2.denominator}",
        }


@dataclass(frozen=True)
class DdcTapeEntry:
    """One append-only transition entry on the 8-letter Woland DDC tape."""

    letter: DdcLetter
    phase: int
    summary: str
    provenance: ProvenanceTag = "VerifierProduced"

    def __post_init__(self) -> None:
        if self.letter not in DDC_ALPHABET:
            raise Refusal(f"invalid_ddc_letter:{self.letter}")


def _json_safe(obj: Any) -> Any:
    """Recursively normalize Python sets/tuples/Fractions into JSON-serializable values."""
    if isinstance(obj, (frozenset, set)):
        return sorted((_json_safe(x) for x in obj), key=repr)
    if isinstance(obj, tuple):
        return [_json_safe(x) for x in obj]
    if isinstance(obj, list):
        return [_json_safe(x) for x in obj]
    if isinstance(obj, dict):
        return {str(k): _json_safe(v) for k, v in obj.items()}
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}"
    return obj


@dataclass(frozen=True)
class ZeroAsiReceipt:
    """Immutable solver receipt keeping AuthorityEffect permanently None."""

    problem_id: str
    status: str
    masses: DiagnosticMasses
    tape: tuple[DdcTapeEntry, ...]
    findings: dict[str, Any]
    tower_result: dict[str, Any]
    authority_effect: Literal["None"] = AUTHORITY_EFFECT
    authorized: bool = False
    proposal_is_execution: bool = False
    provenance: ProvenanceTag = "VerifierProduced"

    def to_dict(self) -> dict[str, Any]:
        return _json_safe({
            "problem_id": self.problem_id,
            "status": self.status,
            "masses": self.masses.to_dict(),
            "tape": [
                {
                    "letter": entry.letter,
                    "phase": entry.phase,
                    "summary": entry.summary,
                    "provenance": entry.provenance,
                }
                for entry in self.tape
            ],
            "findings": self.findings,
            "tower_result": self.tower_result,
            "authority_effect": self.authority_effect,
            "authorized": self.authorized,
            "proposal_is_execution": self.proposal_is_execution,
            "provenance": self.provenance,
        })
