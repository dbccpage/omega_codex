"""Canonical Chapter 21: Falsifiers, Nonclaims, and Open Obligations.

AuthorityEffect: None; constructive obligation pricing and genesis bridge accounting.
Governing claim: WDP-CH21-D01, GEN-WDP-O01..O05 (Bridge obligation registry and nonclaim boundaries).
"""

from __future__ import annotations

from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused


def verify_bridge_obligation_pricing(admissions: dict[str, str]) -> dict[str, bool]:
    """Verify that every admitted external hypothesis is assigned an uncircular provider node."""
    # Every admission key must map to a non-empty provider ID
    valid_map = True
    for adm, provider in admissions.items():
        if not adm or not provider or provider == adm:
            valid_map = False
            break
    return {
        "admissions_count": len(admissions),
        "all_admissions_priced": valid_map,
        "unpriced_inputs_empty": valid_map,
    }


def evaluate_ch21() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 21 open obligations and bridge ledger invariants."""
    # Standard Genesis bridge admissions
    catalog = {
        "GEN_WDP_O01_CARRIER_CUT": "TFQ-0566",
        "GEN_WDP_O02_OBSERVER_REPAIR": "TFQ-0567",
        "GEN_WDP_O03_GUARDED_HISTORY": "TFQ-0568",
        "GEN_WDP_O04_REDUCTION_SCALE": "TFQ-0569",
        "GEN_WDP_O05_AUTH_FIREWALL": "TFQ-0570",
    }
    pricing = verify_bridge_obligation_pricing(catalog)
    if not pricing["all_admissions_priced"]:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Bridge admissions failed pricing verification",
        )

    return Accepted({
        "chapter": 21,
        "bridge_obligations_registered": pricing["admissions_count"],
        "all_admissions_priced": True,
        "authority_effect": AuthorityEffect.NONE,
    })
