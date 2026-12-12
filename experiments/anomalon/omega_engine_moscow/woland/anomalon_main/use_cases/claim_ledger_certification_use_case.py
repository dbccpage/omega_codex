"""P5 Continuous Claim-Ledger Certification Use Case (PROD-P5).

Zero outer-layer imports; depends strictly on domain ROP Result/Refusal contracts
and pure protocols. Recomputes each claim's 5-status classification after a change
from its evidence pointers and dependencies, treating missing pointers as unknown
and gating quantitative claims through P2 provenance verification.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Protocol, Sequence

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

_LOCUS = "omega_engine_woland.use_cases.claim_ledger_certification_use_case"


@dataclass(frozen=True)
class ClaimLedgerEntrySpecV1:
    claim_id: str
    raw_status: str
    evidence_pointers: tuple[str, ...] = ()
    depends_on: tuple[str, ...] = ()
    requires_numeric_provenance: bool = False


class ClaimLedgerCertificationPort(Protocol):
    """Port for continuous 15-to-5 claim-ledger status recomputation and pointer verification."""

    def certify_ledger(
        self,
        entries: Sequence[ClaimLedgerEntrySpecV1],
        available_pointers: frozenset[str],
        *,
        p2_provenance_verified: bool = True,
    ) -> Mapping[str, Any]: ...


def evaluate_claim_ledger_certification(
    entries: Sequence[ClaimLedgerEntrySpecV1],
    available_pointers: frozenset[str],
    certifier: ClaimLedgerCertificationPort,
    *,
    p2_provenance_verified: bool = True,
) -> Result[dict[str, Any], Refusal]:
    """Recompute claim-ledger statuses and emit a proof-carrying certification summary."""
    if not entries:
        return Err(
            Refusal(
                locus=_LOCUS,
                code="EMPTY_CLAIM_LEDGER",
                message="entries must contain at least one ClaimLedgerEntrySpecV1",
            )
        )
    try:
        report = dict(
            certifier.certify_ledger(
                entries,
                available_pointers,
                p2_provenance_verified=p2_provenance_verified,
            )
        )
        return Ok(report)
    except Exception as exc:
        return Err(
            Refusal(
                locus=_LOCUS,
                code="CERTIFICATION_FAILED",
                message=f"Claim-ledger certification failed: {exc}",
            )
        )
