#!/usr/bin/env python3
"""
Cycle 41 (RH-CONTINUUM-PRICE): archimedean truncation price applied to every
Gram receipt in the estate, including the three that never paid it.

AuthorityEffect: None. This audits existing receipts. It computes no new Gram,
asserts no positivity, and claims nothing about RH.

WHAT IS BEING PRICED
--------------------
W_infty(F) = (1/pi) * int_0^infty Psi(t) phi(t) dt is an improper integral over an
unbounded continuum. Every Gram matrix in this estate is assembled from it after
truncation to [0, T0]. The discarded piece is

    R_{T0} = (1/pi) * int_{T0}^infty Psi(t) phi(t) dt,

and src/archimedean.py says of its own quadrature: "tail omitted".

Cycle 10 (proof/sharp_winfty_quadrature.md) derived the price. For a cubic
B-spline model with knot spacing h and ||b||_1 <= B1, for t >= t_star := 2/h,

    phi(t) <= K / t^8,   K = 1024 * B1^2 / h^6,

and with |Psi(t)| <= log t + C0 (C0 = 2),

    |R_{T0}| <= (K/pi) * [ log(T0)/(7 T0^7) + 1/(49 T0^7) + C0/(7 T0^7) ].   (R8)

Cycles 16/19/21/23-26/30-33 evaluate R8 and fold it into the error budget:
    E_W = Simpson_remainder + R_T0,   eps_weyl = c_star * E_W,
    lower = lambda_min - eps_weyl.

Cycles 36, 37 and 38 do not. Grep their receipts: no "R_T0", no "K_tail". They
report a bare float lambda_min with no budget. Those three are the experiments
that produced the lambda_min collapse cited by A3-pivot, KR-B1a and G4/G5.

THE AUDIT
---------
K scales as h^-6. Cycles 36-38 refine the mesh, so h falls and K rises as the
sixth power while the reported lambda_min falls. This script evaluates, for every
recorded configuration, the *tail-only* floor

    tail_floor := c_star * R_{T0}                (c_star = (3d-1)/2, TW-01)

which is a strict LOWER bound on the true eps_weyl, because the Simpson remainder
is a further positive term. A row with lambda_min <= tail_floor could not be
certified even with exact quadrature on [0, T0]: it fails on the continuum
truncation alone.

This is not a claim that those Gram matrices are wrong. R8 is a crude envelope and
the true tail is probably far smaller. The finding is narrower and it is about
evidence, not mathematics: those rows sit below the only rigorous truncation bound
the estate owns, so they cannot be read as evidence of positivity OR of collapse.

For each row the script also solves for T0_needed: the truncation point at which
the tail floor would fall to lambda_min/2. That is the price, denominated in T0.
"""
from __future__ import annotations

# Command-line execution must pass the disk-authorized SPOE before any body.
if __name__ == "__main__":
    import sys as _rh_sys
    from pathlib import Path as _RHPath

    _rh_sys.path.insert(0, str(_RHPath(__file__).resolve().parents[1]))
    from omega_integrity.experiment_entrypoint import route_direct_entrypoint

    route_direct_entrypoint(__file__)

import json
import math
from pathlib import Path
from typing import Dict, List, Optional

ROOT = Path(__file__).resolve().parents[1]
EXP = ROOT / "experiments"

B1 = 2.0  # ||b||_1 over polarization directions e_j and e_j+e_k
C0 = 2.0  # |Psi(t)| <= log t + C0


def k_tail(h: float) -> float:
    return 1024.0 * (B1**2) / (h**6)


def r8(h: float, T0: float) -> float:
    """Cycle-10 archimedean tail bound. Requires T0 >= t_star = 2/h."""
    integral_factor = (
        math.log(T0) / (7 * T0**7)
        + 1.0 / (49 * T0**7)
        + C0 / (7 * T0**7)
    )
    return (k_tail(h) / math.pi) * integral_factor


def c_star_of(d: int) -> float:
    """TW-01 polarization-to-spectral amplification."""
    return 0.5 * (3 * d - 1)


def t0_needed(h: float, d: int, lam: float) -> Optional[float]:
    """Smallest T0 with c_star * R8 <= lam/2, by bisection. None if lam <= 0."""
    if lam <= 0:
        return None
    target = lam / 2.0
    lo = hi = 2.0 / h
    for _ in range(80):
        hi *= 2.0
        if c_star_of(d) * r8(h, hi) <= target:
            break
    else:
        return None
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if c_star_of(d) * r8(h, mid) <= target:
            hi = mid
        else:
            lo = mid
    return hi


def price(label: str, h: float, d: int, lam: float, T0: float, paid: bool) -> Dict:
    t_star = 2.0 / h
    floor = c_star_of(d) * r8(h, T0)
    return {
        "row": label,
        "h": h,
        "dim": d,
        "T0": T0,
        "t_star": t_star,
        "envelope_valid_T0_ge_t_star": bool(T0 >= t_star),
        "K_tail": k_tail(h),
        "R_T0": r8(h, T0),
        "c_star": c_star_of(d),
        "tail_floor_c_star_times_R_T0": floor,
        "lambda_min_reported": lam,
        "lambda_min_over_tail_floor": (lam / floor) if floor > 0 else None,
        "above_tail_floor": bool(lam > floor),
        "tail_was_paid_in_original_receipt": paid,
        "T0_needed_for_half_margin": t0_needed(h, d, lam),
    }


def load(name: str) -> Dict:
    return json.loads((EXP / name).read_text(encoding="utf-8"))


def collect() -> List[Dict]:
    rows: List[Dict] = []

    # --- unpriced: cycle 36 Recipe A origin M-scan at N=5 -------------------
    c36 = load("exp_c036_b1a_m_scan_n5_result.json")["result"]
    for r in c36["rows"]:
        rows.append(
            price(
                "C036 N=5 origin M=%d" % r["M"],
                r["h"],
                r["d"],
                r["lambda_min"],
                c36["T0"],
                paid=False,
            )
        )

    # --- unpriced: cycles 37 and 38 dyadic levels --------------------------
    for name, tag in (
        ("exp_c037_nested_dyadic_g5_result.json", "C037 nested-dyadic"),
        ("exp_c038_even_cardinal_nested_g5_result.json", "C038 even-cardinal"),
    ):
        res = load(name)["result"]
        for j, g in sorted(res["grams"].items()):
            rows.append(
                price(
                    "%s j=%s" % (tag, j),
                    g["h"],
                    g["dim"],
                    g["lambda_min"],
                    200.0,  # both scripts hard-code T0 = 200.0
                    paid=False,
                )
            )

    # --- controls: cycles that did pay the tail ---------------------------
    cfg26 = load("exp_c026_simpson_g64_cert_result.json")["result"]["config"]
    geo = cfg26["geometry"]
    rows.append(
        price(
            "C026 G_64 M=3 margin (n_t=5e5)",
            geo["h"],
            cfg26["d"],
            cfg26["assemblies"]["500000"]["lambda_min"],
            geo["T0"],
            paid=True,
        )
    )

    c33 = load("exp_c033_origin_g64_cert_result.json")["result"]
    geo33 = c33["geometry"]
    rows.append(
        price(
            "C033 G_64 M=3 origin (n_t=5e5)",
            geo33["h"],
            geo33["d"],
            c33["assemblies"]["500000"]["lambda_min"],
            geo33["T0"],
            paid=True,
        )
    )
    return rows


def main() -> int:
    rows = collect()
    unpaid = [r for r in rows if not r["tail_was_paid_in_original_receipt"]]
    unpaid_below = [r for r in unpaid if not r["above_tail_floor"]]

    hdr = "%-34s%10s%12s%12s%10s  verdict" % ("row", "h", "lam_min", "tail_floor", "ratio")
    print(hdr)
    print("-" * len(hdr))
    for r in rows:
        verdict = "above" if r["above_tail_floor"] else "BELOW TAIL FLOOR"
        if r["tail_was_paid_in_original_receipt"]:
            verdict += " (tail paid in receipt)"
        print(
            "%-34s%10.5f%12.3e%12.3e%10.2e  %s"
            % (
                r["row"],
                r["h"],
                r["lambda_min_reported"],
                r["tail_floor_c_star_times_R_T0"],
                r["lambda_min_over_tail_floor"],
                verdict,
            )
        )

    print()
    print("unpriced rows below their own tail floor: %d of %d" % (len(unpaid_below), len(unpaid)))
    if unpaid_below:
        worst = min(unpaid_below, key=lambda r: r["lambda_min_over_tail_floor"])
        print(
            "worst: %s  lambda_min/tail_floor = %.3e"
            % (worst["row"], worst["lambda_min_over_tail_floor"])
        )
        print(
            "       T0 needed for a half-margin: %.4g (was %g)"
            % (worst["T0_needed_for_half_margin"], worst["T0"])
        )

    assert all(r["envelope_valid_T0_ge_t_star"] for r in rows), (
        "R8 envelope requires T0 >= 2/h; some row violates it and its bound is void"
    )

    out = {
        "id": "EXP-C041-CONTINUUM-PRICE-TAIL-AUDIT",
        "cycle": 41,
        "packet": "RH-CONTINUUM-PRICE",
        "type": "receipt_audit_no_new_gram",
        "authority_effect": "None",
        "what_this_is": (
            "Applies the cycle-10 archimedean tail bound R8 to every recorded Gram "
            "configuration, including the three cycles that recorded no tail term. "
            "tail_floor = c_star * R_T0 is a strict lower bound on eps_weyl because "
            "the Simpson remainder is a further positive term."
        ),
        "what_this_is_not": (
            "Not a claim that any Gram is wrong. R8 is a crude envelope and the true "
            "tail is very likely far smaller. A row below its tail floor is a row "
            "whose reported lambda_min carries no certified information in either "
            "direction, under the only rigorous truncation bound this estate owns."
        ),
        "constants": {"B1": B1, "C0": C0, "K_tail": "1024*B1^2/h^6", "c_star": "(3d-1)/2"},
        "rows": rows,
        "summary": {
            "unpriced_rows": len(unpaid),
            "unpriced_rows_below_tail_floor": len(unpaid_below),
            "priced_rows": sum(1 for r in rows if r["tail_was_paid_in_original_receipt"]),
        },
        "fence": (
            "Cycles 36-38 supply the empirical support cited by A3-pivot, KR-B1a and "
            "obstructions G4/G5. Rows of those cycles that sit below the tail floor "
            "do not support a lambda_min collapse any more than they support "
            "positivity. Re-running them at the T0 named in T0_needed_for_half_margin "
            "would settle which."
        ),
    }
    dest = EXP / "exp_c041_continuum_price_tail_audit_result.json"
    dest.write_text(json.dumps(out, indent=1), encoding="utf-8")
    print("\nwrote %s" % dest.relative_to(ROOT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
