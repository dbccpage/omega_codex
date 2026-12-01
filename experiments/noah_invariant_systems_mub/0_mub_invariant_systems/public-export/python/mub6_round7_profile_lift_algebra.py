#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Round 7 receipt: profile lift algebra behind the d12/d24 defect identity.

Round 6 found a numerical structural lift between the d=12 and d=24 k=4
rooms: the d=24 democratic profile values are half the d=12 values, while
profile multiplicities double.  This receipt checks that this profile lift
explains the scalar identity

    11 * (1 - W12) = 23 * (1 - W24)

through the Lemma-1 defect formula, rather than treating that identity as an
isolated PSLQ coincidence.
"""
from __future__ import annotations

import json
from datetime import datetime, timezone
from decimal import Decimal, localcontext
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_ROOT = REPO_ROOT / "evidence"
ROUND6_EVIDENCE = EVIDENCE_ROOT / "d12-d24-closed-form-hunt-2026-06-12.json"
D10_EVIDENCE = EVIDENCE_ROOT / "d10-wall-closed-form-hunt-2026-06-11.json"
EVIDENCE_PATH = EVIDENCE_ROOT / "round7-profile-lift-algebra-2026-06-11.json"

DECIMAL_PRECISION = 100
PROFILE_TOL = Decimal("1e-50")
ROUNDED_DEFECT_TOL = Decimal("2e-50")


def _decimal(value: str | int) -> Decimal:
    return Decimal(str(value))


def _nstr(value: Decimal, digits: int = 80) -> str:
    text = format(+value, "f")
    if "." not in text:
        return text
    return text.rstrip("0").rstrip(".")[: digits + 1]


def _room_profile(room: dict, profile_key: str) -> tuple[list[Decimal], list[int]]:
    values = [_decimal(x) for x in room["profile"]["values_50_per_class"][profile_key]]
    multiplicities = [int(x) for x in room["profile"]["multiplicities_per_basis"][0]]
    return values, multiplicities


def _profile_defect(room: dict, dim: int, profile_key: str, basis_count: int) -> dict:
    values, multiplicities = _room_profile(room, profile_key)
    center = Decimal(1) / Decimal(dim)
    per_basis = sum(_decimal(m) * (value - center) ** 2
                    for value, m in zip(values, multiplicities))
    total = _decimal(basis_count) * per_basis
    defect = total / (Decimal(1) - Decimal(1) / Decimal(dim))
    recorded = _decimal(room["one_minus_wall_50"])
    return {
        "profile_key": profile_key,
        "dimension": dim,
        "basis_count": basis_count,
        "per_basis_centered_l2": _nstr(per_basis),
        "total_centered_l2": _nstr(total),
        "defect_from_profile": _nstr(defect),
        "recorded_defect": room["one_minus_wall_50"],
        "abs_error_vs_recorded_defect": _nstr(abs(defect - recorded)),
        "matches_recorded_defect_at_1e_50": bool(abs(defect - recorded) < PROFILE_TOL),
    }


def build_receipt() -> dict:
    round6 = json.loads(ROUND6_EVIDENCE.read_text(encoding="utf-8"))
    d10 = json.loads(D10_EVIDENCE.read_text(encoding="utf-8"))
    d12 = round6["rooms"]["d12_k4"]
    d24 = round6["rooms"]["d24_k4"]
    lift = round6["cross_room"]["profile_lift"]

    key12 = lift["d12_profile_key"]
    key24 = lift["d24_profile_key"]
    with localcontext() as ctx:
        ctx.prec = DECIMAL_PRECISION
        vals12, mult12 = _room_profile(d12, key12)
        vals24, mult24 = _room_profile(d24, key24)
        profile_errors = [abs(value12 - 2 * value24)
                          for value12, value24 in zip(vals12, vals24)]
        max_profile_error = max(profile_errors) if profile_errors else Decimal("Infinity")
        multiplicities_double = (
            len(mult12) == len(mult24)
            and all(2 * a == b for a, b in zip(mult12, mult24)))

        prof12 = _profile_defect(d12, 12, key12, 4)
        prof24 = _profile_defect(d24, 24, key24, 4)
        defect12 = _decimal(d12["one_minus_wall_50"])
        defect24 = _decimal(d24["one_minus_wall_50"])
        scaled12 = Decimal(11) * defect12
        scaled24 = Decimal(23) * defect24
        scaled_gap = abs(scaled12 - scaled24)
        d10_scaled = Decimal(9) * _decimal(d10["mp_stage"]["one_minus_wall_50"])
        qutrit_constant = _decimal(round6["cross_room"]["defect12_times_11_50"])

        return {
            "schema": "invariant_systems.mub6_round7_profile_lift_algebra.v1",
            "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "inputs": {
                "round6_evidence": str(ROUND6_EVIDENCE.relative_to(REPO_ROOT)),
                "d10_negative_control": str(D10_EVIDENCE.relative_to(REPO_ROOT)),
            },
            "profile_lift": {
                "source_round6_profile_lift": lift,
                "max_abs_error_d12_minus_2d24": _nstr(max_profile_error),
                "profile_relation_at_1e_50": bool(max_profile_error < PROFILE_TOL),
                "multiplicities_double": multiplicities_double,
                "profile_second_moment_relation": "S24 = S12/2",
            },
            "profile_defects": {
                "d12_k4": prof12,
                "d24_k4": prof24,
            },
            "defect_algebra": {
                "lemma1_defect_formula": "1-W_d = Sum_j (p_j-1/d)^2 / (1-1/d)",
                "basis_count": 4,
                "lift_implication": "if p24=p12/2 and multiplicities double, then centered_l2_24 = centered_l2_12/2",
                "defect_ratio_from_lift": "11/23",
                "scaled_defect_identity": "11*(1-W12) = 23*(1-W24)",
                "scaled_d12_defect": _nstr(scaled12),
                "scaled_d24_defect": _nstr(scaled24),
                "scaled_defect_abs_gap": _nstr(scaled_gap),
                "rounded_defect_identity_at_2e_50": bool(scaled_gap < ROUNDED_DEFECT_TOL),
                "round6_newton_cross_room_identity_at_1e_50": bool(round6["cross_room"]["equal_at_1e-50"]),
                "rounding_note": "the rounded one_minus_wall_50 strings recompute the scaled identity to about 1.3e-50; the source cross_room field keeps the 60-digit Newton residual",
            },
            "negative_control": {
                "room": "d10_k3",
                "scaled_d10_defect_9_times": _nstr(d10_scaled),
                "qutrit_chain_constant": _nstr(qutrit_constant),
                "abs_gap_vs_qutrit_chain_constant": _nstr(abs(d10_scaled - qutrit_constant)),
                "not_same_constant_at_1e_2": bool(abs(d10_scaled - qutrit_constant) > Decimal("1e-2")),
            },
            "proof_obligation_next": {
                "statement": "replace the rounded-profile receipt with a constructive map between the d12 and d24 stationary witnesses",
                "why": "the algebra explains the scalar defect identity once profile lift is known; it does not prove the lift itself",
            },
            "non_claims": [
                "profile_lift_is_read_from_rounded_round6_evidence_not_proven_symbolically",
                "receipt_does_not_certify_global_optimality_of_either_room",
                "negative_control_only_rules_out_the_d10_scaled_constant_for_this_menu",
            ],
        }


def main() -> int:
    receipt = build_receipt()
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"profile relation at 1e-50: {receipt['profile_lift']['profile_relation_at_1e_50']}")
    print(f"rounded defect identity at 2e-50: {receipt['defect_algebra']['rounded_defect_identity_at_2e_50']}")
    print(f"round6 Newton identity at 1e-50: {receipt['defect_algebra']['round6_newton_cross_room_identity_at_1e_50']}")
    print(f"negative control gap: {receipt['negative_control']['abs_gap_vs_qutrit_chain_constant']}")
    print(f"evidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
