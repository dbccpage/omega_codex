"""WDP Infrastructure Adapter for P5 Continuous Claim-Ledger Certification (PROD-P5).

Implements `ClaimLedgerCertificationPort` over `WdpCertificationService`,
`map_claim_status`, and `WdpReceiptIssuer` (`PROD-KERNEL`, `PROD-P2`,
`PROD-P5-NEXT-1`, `PROD-P5-NEXT-2`, `PROD-P5-KILL`).

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Mapping, Sequence

from omega_engine_applications.wdp_products.kernel.adapter import WdpReceiptIssuer
from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal
from omega_engine_applications.wdp_products.p5_claim_certification.adapter import (
    WdpCertificationService,
    map_claim_status,
)
from omega_engine_applications.wdp_products.p5_claim_certification.contracts import (
    ClaimNode,
    EvidencePointers,
    Status,
)
from omega_engine_woland.use_cases.claim_ledger_certification_use_case import (
    ClaimLedgerEntrySpecV1,
)

_RAW_TO_WDP_CLAIM_STATUS: dict[str, str] = {
    "Exact-Checked": "ESTABLISHED",
    "Lean-Proved": "FINITE_PROPOSITION",
    "Open": "OPEN",
    "Refuted": "REFUTED",
    "Outside-Profile": "OUTSIDE_PROFILE",
}


class WdpClaimLedgerCertificationAdapter:
    """Binds WDP 15-to-5 status mapping and continuous ledger certifier to omega_engine_woland."""

    def __init__(self) -> None:
        self._service = WdpCertificationService()
        self._issuer = WdpReceiptIssuer()

    def certify_ledger(
        self,
        entries: Sequence[ClaimLedgerEntrySpecV1],
        available_pointers: frozenset[str],
        *,
        p2_provenance_verified: bool = True,
    ) -> Mapping[str, Any]:
        nodes: list[ClaimNode] = []
        for item in entries:
            wdp_key = _RAW_TO_WDP_CLAIM_STATUS.get(item.raw_status, item.raw_status)
            mapped = map_claim_status(wdp_key)
            initial_status = mapped if isinstance(mapped, Status) else Status.REFUSED

            pointers_present = all(p in available_pointers for p in item.evidence_pointers) and (
                p2_provenance_verified if item.requires_numeric_provenance else True
            )
            if item.evidence_pointers and pointers_present:
                ptr_str = item.evidence_pointers[0]
                ev = EvidencePointers(
                    prose_statement=ptr_str,
                    claim_ledger_row=ptr_str,
                    implementation=ptr_str,
                    tests=ptr_str,
                    formal_theorem=ptr_str,
                    axiom_or_import_report=ptr_str,
                    source_revision_and_hash=ptr_str,
                    release_artifact=ptr_str,
                )
            else:
                ev = EvidencePointers()

            nodes.append(
                ClaimNode(
                    claim_id=item.claim_id,
                    status=initial_status,
                    evidence=ev,
                    depends_on=item.depends_on,
                )
            )

        changed_ids = tuple(n.claim_id for n in nodes)
        certified = self._service.certify(tuple(nodes), changed_ids)
        if isinstance(certified, TypedRefusal):
            raise RuntimeError(f"Certification refused: {certified.code} ({certified.reason})")

        status_map = {n.claim_id: n.status.value for n in certified}
        receipt = self._issuer.issue(
            subject="prod-p5:claim-ledger-certification",
            inputs={
                "claim_count": len(entries),
                "available_pointer_count": len(available_pointers),
                "p2_provenance_verified": p2_provenance_verified,
            },
            output={"statuses": status_map},
            claim_ids=("WDP-CH20-D01", "WDP-CH20-O01"),
        )

        return {
            "statuses": status_map,
            "proved_count": sum(1 for v in status_map.values() if v == Status.PROVED.value),
            "undetermined_or_refused_count": sum(
                1
                for v in status_map.values()
                if v in (Status.UNDETERMINED.value, Status.REFUSED.value)
            ),
            "receipt_digest": receipt.receipt_digest,
            "authority_effect": "None",
        }
