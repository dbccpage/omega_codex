#!/usr/bin/env python3
"""Cycle 42 reviewed: conditional constants in the normalized even Hs norm.

AuthorityEffect: None. The norm is
||F||_Hs^2=(1/(2*pi))*integral_R (1+t^2)^s |F_hat(t)|^2 dt.
For real even F supported in [-L,L], s>1/2, and the stated Psi majorant,
the continuity coefficient is (8*sinh(L/2)+2*S(L))*kappa_s+J_s/sqrt(pi),
where kappa_s=sqrt(integral_R (1+t^2)^(-s) dt/(2*pi)).
This writer encloses those coefficients, not a Gram matrix or eigenvalue.
The original float-Simpson output is preserved as an historical artifact.
"""
from __future__ import annotations

if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath

    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint

    route_direct_entrypoint(__file__)

import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from src.interval_hs_enclosure import compute_hs_interval_enclosure_for_N

DEFAULT_STEPS = 1024


def j_s(s: float, *, steps: int = DEFAULT_STEPS) -> float:
    """Return an outward upper bound for J_s, or infinity for s<=1/2.

    This compatibility helper is not an equality evaluation of the integral.
    It includes an analytic bound on the entire omitted tail, not a Simpson
    sample adjacent to a singular transformed endpoint.
    """
    if not math.isfinite(s):
        raise ValueError("s must be finite")
    if s <= 0.5:
        return math.inf
    return compute_hs_interval_enclosure_for_N(s, 2, steps=steps)["J_s_upper"]


def kappa_s(s: float) -> float:
    """Return an outward upper bound for the normalized point-evaluation constant."""
    if not math.isfinite(s):
        raise ValueError("s must be finite")
    if s <= 0.5:
        return math.inf
    return compute_hs_interval_enclosure_for_N(s, 2, steps=1)["kappa_s_upper"]


def compute_hs_continuity_constants(*, steps: int = DEFAULT_STEPS) -> dict:
    ss = (0.51, 0.6, 0.75, 1.0, 1.25, 1.5, 2.0, 2.4)
    rows = [compute_hs_interval_enclosure_for_N(s, N, steps=steps)
            for N in (5, 16, 32, 64) for s in ss]
    return {
        "id": "EXP-C042-HS-CONTINUITY-CONSTANTS-REVIEWED",
        "historical_result": "experiments/exp_c042_hs_continuity_constants_result.json",
        "cycle": 42,
        "packet": "RH-CONTINUUM-PRICE",
        "authority_effect": "None",
        "certificate_authority": False,
        "reviewed_status": "CONDITIONAL_INTERVAL_CONTINUITY_BOUND",
        "claim_id": "CP-SL01-HS",
        "claim_type": "PROOF_CANDIDATE",
        "norm_definition": rows[0]["norm_definition"],
        "claim": "Under the declared hypotheses, |T(F)| <= C_s(L)*||F||_Hs, with C_s(L)=(8*sinh(L/2)+2*S(L))*kappa_s+J_s/sqrt(pi).",
        "hypotheses": ["F is real and even", "support(F) is within [-log(N),log(N)]", "s>1/2", "|Psi(t)|<=log(t+2)+6 for t>=0"],
        "majorant_source": "proof/t_continuity_modulus.md Section 4, Lemma 3 (analytic argument, not a numerical grid or mechanized proof)",
        "why_not_stronger": "Interval evaluations enclose the displayed coefficient. The analytic continuity argument remains a proof candidate; this establishes no positivity, matrix certificate, density, or RH statement.",
        "arithmetic_endpoint": "N is an exact integer; every prime power n<=N is included even when a binary float log would round down.",
        "integration_method": "Interval cells on [0,20] plus a nonnegative analytic upper bound for the entire tail; exported endpoints rounded outward.",
        "constants_by_s": [{key: row[key] for key in ("s", "kappa_s_lower", "kappa_s_upper", "J_s_lower", "J_s_upper", "arch_coefficient_lower", "arch_coefficient_upper")} for row in rows[:len(ss)]],
        "rows": rows,
        "withdrawal": "The historical unnormalized coefficients are not coefficients for the declared normalized Hs norm. Historical float Simpson values with an unresolved singular endpoint are not validated constants. No constant ratio between different norms is interpreted as an improvement.",
        "density_status": "Continuity does not imply density. The declared real-even-square-to-slice fixed-support density is independently refuted; wider factor classes require separate analysis.",
    }


def main() -> int:
    result = compute_hs_continuity_constants()
    dest = ROOT / "evidence" / "reviewed" / "exp_c042_hs_continuity_constants_result.json"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8", newline="\n")
    print(result["reviewed_status"])
    print(f"wrote {dest.relative_to(ROOT)} ({len(result['rows'])} conditional enclosures)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
