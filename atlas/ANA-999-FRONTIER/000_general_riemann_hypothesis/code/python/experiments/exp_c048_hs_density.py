#!/usr/bin/env python3
"""Origin-mode identities for the restricted spline family, not a density replay.

AuthorityEffect: None. Powers of the mesh size are not measured norm errors.
"""
from __future__ import annotations

if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath
    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint
    route_direct_entrypoint(__file__)

import json
from fractions import Fraction
from pathlib import Path


def evaluate_steelman_clause3_c2() -> dict:
    rows = []
    for h in (Fraction(1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 10), Fraction(1, 20)):
        value = Fraction(2, 3)
        second = -2 / h**2
        ratio = second / value
        rows.append({"h": str(h), "s_0": str(value), "s_pp0": str(second),
                     "computed_ratio": str(ratio), "expected_ratio": str(-3 / h**2),
                     "ratio_matches_locked_formula": ratio == -3 / h**2})
    return {
        "family": "C035 sparse origin-plus-margin family: origin B3(x/h) plus symmetric margin translates with centers at least 2h; the translate at h is absent",
        "nonzero_origin_ratio": "s''(0)/s(0) = -3/h^2",
        "small_cell_identity": "8*s(h/2)-s(h) = (11/2)*s(0)",
        "scope": "These identities do not apply to C038 EvenCardinalCubic, which also has a translate at h. They do not refute that family's C2 density obligation.",
        "h_ratio_checks": rows,
    }


def evaluate_full_cardinal_origin_mode() -> dict:
    rows = []
    for h in (Fraction(1), Fraction(1, 2), Fraction(1, 4)):
        value = Fraction(1, 3)
        second = 2 / h**2
        rows.append({"h": str(h), "e1_0": str(value), "e1_pp0": str(second),
                     "computed_ratio": str(second / value), "expected_ratio": str(6 / h**2),
                     "violates_sparse_origin_lock": second != -3 * value / h**2})
    return {
        "family": "C038 EvenCardinalCubic, including the symmetric translate centered at h",
        "mode": "e1(x)=B3(x/h-1)+B3(x/h+1)",
        "source": "src/bspline_basis.py:EvenCardinalCubicBasis",
        "h_ratio_checks": rows,
        "C2_density_status": "PROOF_CANDIDATE_REFER_TO_EC_C2_GENERATOR_REVIEW",
        "analytic_pointer": "proof/sl02_origin_density.md Section 9, EC-C2-GENERATOR-REVIEW",
        "scope": "The sparse C035 origin lock is false on this larger carrier. The separately written analytic candidate proves C2 density for real-even C_c2 generators of fixed support by inward dilation and cardinal spline approximation; this experiment only checks the displayed origin mode. No broader weighted-norm completion or full-slice density is claimed.",
    }


def evaluate_hs_density() -> dict:
    return {
        "id": "EXP-C048-HS-DENSITY-REVIEWED",
        "historical_result": "experiments/exp_c048_hs_density_result.json",
        "reviewed_status": "DENSITY_NOT_ESTABLISHED",
        "claim_type": "EXACT_RESTRICTED_FAMILY_IDENTITIES",
        "authority_effect": "None", "certificate_authority": False,
        "packet": "EC-DENSITY-C2", "density_status": "OPEN",
        "steelman_clause3_evaluation": evaluate_steelman_clause3_c2(),
        "full_cardinal_origin_mode": evaluate_full_cardinal_origin_mode(),
        "margin_only_C029": {
            "family": "C029 margin-only translates centered at least 2h, with no origin mode",
            "target": "g_star(x)=x^2*max(L_g^2-x^2,0)^3 for L_g>0",
            "target_g0": "0", "target_second_derivative_at_0": "2*L_g^6",
            "family_second_derivative_at_0": "0",
            "C2_density_status": "REFUTED_AS_STATED_FOR_G_N_ZERO_VALUE",
            "scope": "Every approximant has g''(0)=0, but this compactly supported real-even C2 target has g(0)=0 and g''(0)>0. C2 convergence is impossible; no Hs-density conclusion follows solely from this jet.",
        },
        "convergence_contrast": [],
        "withdrawal": "The former hs_error fields were assigned powers of h, not errors of a constructed approximation. Unbounded second-derivative evaluation does not imply density.",
        "remaining_obligations": ["Name the actual carrier before any density claim", "C038 full-cardinal C2 generator density has a separate analytic proof candidate EC-C2-GENERATOR-REVIEW, not a numerical certificate here", "Any broader weighted-norm completion requires a separately specified target and support-preserving convergence proof"],
        "small_cell_obstruction": "For h tending to zero, the displayed identity is incompatible with uniform convergence to a continuous function nonzero at the origin. No blanket Hs density is asserted.",
    }


def main() -> None:
    data = evaluate_hs_density()
    dest = Path(__file__).resolve().parents[1] / "evidence/reviewed/exp_c048_hs_density_result.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(data["reviewed_status"])


if __name__ == "__main__":
    main()
