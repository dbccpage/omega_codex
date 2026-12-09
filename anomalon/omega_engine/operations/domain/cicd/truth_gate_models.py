"""Domain entities, findings, and token sets for receipt truth checking.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:truth_gate_models:v1
Scope fence: Pure domain receipt truth entities and token sets; creates no execution authority.
"""

from __future__ import annotations

from dataclasses import dataclass

# Result tokens that assert success. A receipt carrying one of these has made a positive claim.
ASSERTS_SUCCESS: frozenset[str] = frozenset(
    {"PASS", "PASSED", "OK", "GREEN", "SUCCESS", "COMPLETE", "COMPLETE_SCOPED"}
)

# Result tokens that assert failure or unverified states.
ASSERTS_FAILURE: frozenset[str] = frozenset(
    {
        "FAIL",
        "FAILED",
        "RED",
        "ERROR",
        "UNVERIFIED",
        "LEAN_UNVERIFIED",
        "NOT_PRODUCED_BY_A_BUILD",
        "BUILDS_BUT_PROVES_NOTHING_CLAIMED",
        "NOT_RUN",
    }
)

# Abstention tokens where the author explicitly declined to make a proof or execution claim.
ABSTAINS: frozenset[str] = frozenset(
    {"NOT_ATTEMPTED", "N/A", "NA", "-", "RUN-AND-REPORT"}
)

# Claim values that assert a proof was mechanized.
ASSERTS_PROOF: frozenset[str] = frozenset(
    {"proved", "mechanized", "verified", "PROVED", "MECHANIZED"}
)


@dataclass(frozen=True)
class Finding:
    """Frozen dataclass representing a receipt truth violation."""

    packet: str
    kind: str
    detail: str

    def __str__(self) -> str:
        return f"  [{self.kind}] {self.packet}\n      {self.detail}"


def receipt_shape_finding(packet: str, data: object) -> Finding | None:
    """Admit the checkers' mapping shape, not a complete/authenticated receipt."""
    if not isinstance(data, dict) or not data:
        return Finding(packet, "MALFORMED_RECEIPT", "expected a nonempty YAML mapping")
    if not any(key in data for key in ("status", "lean", "python", "rust", "claims")):
        return Finding(packet, "MALFORMED_RECEIPT", "receipt has no recognized status, execution arm or claims key")
    for arm in ("lean", "python", "rust"):
        if arm in data and not isinstance(data[arm], dict):
            return Finding(packet, "MALFORMED_RECEIPT", f"{arm} must be a mapping when present")
    return None


@dataclass(frozen=True)
class ReceiptCheckSummary:
    """Summary of all findings across checked receipts."""

    total_receipts: int
    contradictions: tuple[Finding, ...]
    dangling: tuple[Finding, ...]

    @property
    def has_errors(self) -> bool:
        return bool(self.contradictions)

    def is_failing(self, strict: bool = False) -> bool:
        return bool(self.contradictions or (self.dangling if strict else ()))
