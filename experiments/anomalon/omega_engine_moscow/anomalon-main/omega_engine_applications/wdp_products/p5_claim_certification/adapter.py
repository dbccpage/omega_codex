"""P5 claim-ledger certification.

``omega_wdp`` has no ``claim_certification`` owner. This adapter does not map
Chapter 20 statuses and does not import the paper package. AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal
from omega_engine_applications.wdp_products.p5_claim_certification.contracts import (
    CertificationService,
    ClaimNode,
    Status,
)

CLAIM_CERTIFICATION_OWNER = "omega_wdp::claim_certification"


def _missing() -> TypedRefusal:
    return TypedRefusal(
        code="missing_native_owner",
        reason=f"missing owner {CLAIM_CERTIFICATION_OWNER}; authority_effect=None",
        authority_effect="None",
    )


def _invalid(reason: str) -> TypedRefusal:
    return TypedRefusal(code="invalid_input", reason=reason, authority_effect="None")


def map_claim_status(status: object) -> Status | TypedRefusal:
    """Refuse a claim label. The 15-to-5 map has no production owner."""
    if not isinstance(status, str) or not status.strip():
        return _invalid("claim status must be a non-empty string")
    return _missing()


def route_claim_to_ch20_status(
    claim: object,
    profile: object,
    *,
    policy_refused: bool = False,
) -> Status | TypedRefusal:
    """Refuse routing. ``policy_refused`` does not by itself yield ``Status.REFUSED``."""
    if type(policy_refused) is not bool:
        return _invalid("policy_refused must be an explicit boolean")
    if claim is None or profile is None:
        return _invalid("claim and profile are required")
    return _missing()


class WdpCertificationService:
    """CertificationService that names the missing claim-certification owner."""

    def __init__(self, root: Path | None = None) -> None:
        self.root = root

    def certify(
        self, ledger: tuple[ClaimNode, ...], changed: tuple[str, ...]
    ) -> tuple[ClaimNode, ...] | TypedRefusal:
        if not isinstance(ledger, tuple) or any(not isinstance(node, ClaimNode) for node in ledger):
            return _invalid("ledger must be a tuple of ClaimNode instances")
        if not isinstance(changed, tuple) or any(
            not isinstance(cid, str) or not cid for cid in changed
        ):
            return _invalid("changed must be a tuple of non-empty claim_id strings")
        return _missing()


def evaluate_pilot_p5_kill_conditions(
    ledger: tuple[ClaimNode, ...],
    changed: tuple[str, ...],
    *,
    ci_executed: bool = True,
    service: WdpCertificationService | None = None,
) -> TypedRefusal:
    """PROD-P5-KILL cannot emit a kill dict until claim certification has an owner."""
    if type(ci_executed) is not bool:
        return _invalid("ci_executed must be an explicit boolean")
    svc = service if service is not None else WdpCertificationService()
    certified = svc.certify(ledger, changed)
    if isinstance(certified, TypedRefusal):
        return certified
    return _missing()


_check_protocol: CertificationService = WdpCertificationService()
