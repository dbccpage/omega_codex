#!/usr/bin/env python3
"""
Cycle 43 (RH-CONTINUUM-PRICE, CP-01): re-run cycles 36-38 with the archimedean
tail paid, T0 = 200 -> 2643.

AuthorityEffect: None. Reassembles existing Gram models with a longer archimedean
integration domain. Asserts no positivity and claims nothing about RH.

WHY 2643
--------
EXP-C041 found ten of sixteen Gram rows in cycles 36-38 sitting below their own
archimedean truncation floor c_star * R_T0, where

    R8(h, T0) = (K/pi) [ log T0/(7 T0^7) + 1/(49 T0^7) + C0/(7 T0^7) ],
    K = 1024 B1^2 / h^6.

R8 falls like log(T0)/T0^7, so T0 = 2643 drops the floor by about 5.2e7 and
restores a half-margin at the worst row (C037/C038 j=2). 2643 is the bisection
answer from EXP-C041, not a round number chosen afterwards.

DESIGN: ONE VARIABLE
--------------------
The point is to isolate the effect of the omitted tail, so the low band is left
bit-identical to cycles 36-38: the same [0, 200] grid at n_t = 100_000, the same
c030.assemble_G call path, the same c030.hatg_cos (which gives the origin
generator half weight -- c024's vectorised version does not, and using it here
would silently change the model).

    W_low  = (1/pi) Simpson_{[0,200]}   psi phi     <- identical to cycles 36-38
    W_high = (1/pi) Simpson_{[200,2643]} psi phi    <- the mass those cycles dropped

Two Gram matrices are built from the same evaluations: G_low (which must reproduce
the recorded lambda_min) and G_full = G_low + the tail contribution. The
reproduction of G_low is the control. Without it a delta means nothing, because it
could be a re-implementation artifact.

The high band uses its own finer-than-necessary grid (dt = 0.02). Composite
Simpson on each subinterval is a valid quadrature of the whole, and the integrand
there is slow: the fastest oscillation is cos(t c_k) with c_k <= L_g = 0.805,
period 7.8, so dt = 0.02 gives ~390 points per period. A convergence check at
dt = 0.01 covers every diagonal and polarization-pair direction used to assemble
each Gram matrix.

WHAT REMAINS UNPAID
-------------------
The tail beyond 2643, bounded by R8(h, 2643). That is the new floor, and every row
is scored against it.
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
import sys
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402
import bspline_basis as bs  # noqa: E402
import exact_F as eF  # noqa: E402
import exact_poles as ep  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402
import exp_c024_simpson_g16_assembly as c024  # noqa: E402
import exp_c030_origin_mode_g5_cert as c030  # noqa: E402

LOW_T0 = 200.0
LOW_NT = 100_000          # identical to cycles 36, 37, 38
NEW_T0 = 2643.0           # EXP-C041 bisection answer
HIGH_DT = 0.02
HIGH_DT_CHECK = 0.01

B1 = 2.0
C0 = 2.0


def r8(h: float, T0: float) -> float:
    K = 1024.0 * (B1**2) / (h**6)
    integral_factor = (
        math.log(T0) / (7 * T0**7)
        + 1.0 / (49 * T0**7)
        + C0 / (7 * T0**7)
    )
    return (K / math.pi) * integral_factor


def c_star_of(d: int) -> float:
    return 0.5 * (3 * d - 1)


def band_grid(a: float, b: float, dt: float) -> Tuple[np.ndarray, np.ndarray, float]:
    n = int(round((b - a) / dt))
    if n % 2:
        n += 1
    ht = (b - a) / n
    ts = np.linspace(a, b, n + 1)
    psi = np.empty(n + 1, dtype=float)
    t0 = time.time()
    for i, t in enumerate(ts):
        psi[i] = arch.psi_density(float(t))
    print("  psi band [%g,%g] n=%d in %.1fs" % (a, b, n, time.time() - t0), flush=True)
    return ts, psi, ht


def phi_arr_vec(
    ts: np.ndarray, b: Sequence[float], centers: Sequence[float], h: float
) -> np.ndarray:
    """Vectorised mirror of c030.phi_arr, which is a per-point Python loop.

    Deliberately identical in structure, not merely in value: the same
    accumulation order over centers, the same origin-generator half weight
    (`bk*h` rather than `bk*2h*cos`), and the same left-to-right multiplication
    order. `sinc4` is hoisted out of the center loop, where c030 recomputes the
    same value each pass.

    `verify_phi_equivalence` asserts bitwise equality per configuration, so this
    is checked in the run rather than assumed. c024.hatg_cos_arr is NOT usable
    here: it lacks the origin special case and would silently change the model.
    """
    sc = c024.sinc4_arr(ts * h / 2.0)
    s = np.zeros_like(ts)
    for bk, c in zip(b, centers):
        if abs(c) < 1e-14:
            s += bk * h * sc
        else:
            s += bk * 2.0 * h * np.cos(ts * c) * sc
    return s * s


def verify_phi_equivalence(
    centers: Sequence[float], h: float, dim: int, ts: np.ndarray
) -> Dict:
    """Full-array bitwise comparison of the vectorised phi against c030's."""
    e = np.eye(dim)
    worst = 0.0
    all_exact = True
    for bvec in (e[0].tolist(), (e[0] + e[dim - 1]).tolist()):
        slow = c030.phi_arr(ts, bvec, centers, h)
        fast = phi_arr_vec(ts, bvec, centers, h)
        all_exact = all_exact and bool(np.array_equal(slow, fast))
        worst = max(worst, float(np.max(np.abs(slow - fast))))
    return {"bitwise_identical": all_exact, "max_abs_diff": worst}


def w_band(
    b: Sequence[float], centers: Sequence[float], h: float,
    ts: np.ndarray, psi: np.ndarray, ht: float,
) -> float:
    """(1/pi) * Simpson over this band, with the origin generator's half weight."""
    ph = phi_arr_vec(ts, b, centers, h)
    return c024.simpson_integral(psi * ph, ht) / math.pi


def assemble_two_band(
    centers: Sequence[float], h: float, dim: int, terms: list, L_F: float,
    low: Tuple[np.ndarray, np.ndarray, float],
    high: Tuple[np.ndarray, np.ndarray, float],
    high_check: Tuple[np.ndarray, np.ndarray, float],
) -> Tuple[np.ndarray, np.ndarray, List[float], List[float]]:
    """Mirrors c030.assemble_G, tracking W_low and W_low+W_high side by side.

    Poles and the arithmetic sum are independent of T0, so they are computed once
    and enter both matrices unchanged.
    """
    e = np.eye(dim)
    We_low: List[float] = []
    We_full: List[float] = []
    w_high_seen: List[float] = []
    high_band_diffs: List[float] = []

    for j in range(dim):
        bvec = e[j].tolist()
        poles = ep.poles_even(bvec, centers, h)
        Ar = eF.arith_exact(bvec, centers, h, terms, L_F)
        wl = w_band(bvec, centers, h, *low)
        wh = w_band(bvec, centers, h, *high)
        wh_check = w_band(bvec, centers, h, *high_check)
        w_high_seen.append(wh)
        high_band_diffs.append(abs(wh - wh_check))
        We_low.append(poles - Ar + wl)
        We_full.append(poles - Ar + wl + wh)

    G_low = np.zeros((dim, dim))
    G_full = np.zeros((dim, dim))
    for j in range(dim):
        G_low[j, j] = We_low[j]
        G_full[j, j] = We_full[j]
    for j in range(dim):
        for k in range(j + 1, dim):
            bvec = (e[j] + e[k]).tolist()
            poles = ep.poles_even(bvec, centers, h)
            Ar = eF.arith_exact(bvec, centers, h, terms, L_F)
            wl = w_band(bvec, centers, h, *low)
            wh = w_band(bvec, centers, h, *high)
            wh_check = w_band(bvec, centers, h, *high_check)
            w_high_seen.append(wh)
            high_band_diffs.append(abs(wh - wh_check))
            tl = poles - Ar + wl
            tf = poles - Ar + wl + wh
            G_low[j, k] = G_low[k, j] = 0.5 * (tl - We_low[j] - We_low[k])
            G_full[j, k] = G_full[k, j] = 0.5 * (tf - We_full[j] - We_full[k])
    return G_low, G_full, w_high_seen, high_band_diffs


def recorded_lambda_min() -> Dict[str, float]:
    """lambda_min as cycles 36-38 recorded it, keyed by row label."""
    out: Dict[str, float] = {}
    exp = ROOT / "experiments"
    c36 = json.loads((exp / "exp_c036_b1a_m_scan_n5_result.json").read_text(encoding="utf-8"))
    for r in c36["result"]["rows"]:
        out["C036 M=%d" % r["M"]] = r["lambda_min"]
    for fname, tag in (
        ("exp_c037_nested_dyadic_g5_result.json", "C037 j="),
        ("exp_c038_even_cardinal_nested_g5_result.json", "C038 j="),
    ):
        blob = json.loads((exp / fname).read_text(encoding="utf-8"))
        for j, g in blob["result"]["grams"].items():
            out[tag + str(j)] = g["lambda_min"]
    return out


def configurations() -> List[Tuple[str, object]]:
    L_g = 0.5 * math.log(5)
    cfgs: List[Tuple[str, object]] = []
    for M in (0, 1, 2, 3, 4, 5, 6, 8, 10, 12):
        cfgs.append(("C036 M=%d" % M, bs.EvenCubicBSplineBasis(L=L_g, M=M, mode="origin")))
    for j in (0, 1, 2):
        cfgs.append(("C037 j=%d" % j, bs.NestedDyadicEvenBasis(L=L_g, j=j)))
    for j in (0, 1, 2):
        cfgs.append(("C038 j=%d" % j, bs.EvenCardinalCubicBasis(L=L_g, j=j)))
    return cfgs


def main() -> int:
    N = 5
    L_F = math.log(N)
    terms = c001.mangoldt_terms(N)
    recorded = recorded_lambda_min()

    print("precompute psi: low band [0,%g] n_t=%d" % (LOW_T0, LOW_NT), flush=True)
    low = band_grid(0.0, LOW_T0, LOW_T0 / LOW_NT)
    print("precompute psi: high band [%g,%g] dt=%g" % (LOW_T0, NEW_T0, HIGH_DT), flush=True)
    high = band_grid(LOW_T0, NEW_T0, HIGH_DT)
    print("precompute psi: high band check dt=%g" % HIGH_DT_CHECK, flush=True)
    high_chk = band_grid(LOW_T0, NEW_T0, HIGH_DT_CHECK)

    rows: List[Dict] = []
    quad_checks: List[Dict] = []

    phi_equiv: List[Dict] = []
    for label, basis in configurations():
        d, h = basis.dim, basis.h
        eq = verify_phi_equivalence(basis.centers, h, d, low[0])
        eq["row"] = label
        phi_equiv.append(eq)
        assert eq["bitwise_identical"], (
            "vectorised phi diverged from c030.phi_arr at %s (max abs diff %g)"
            % (label, eq["max_abs_diff"])
        )
        G_low, G_full, w_high, quad_diffs = assemble_two_band(
            basis.centers, h, d, terms, L_F, low, high, high_chk
        )
        ev_low = sorted(float(x) for x in np.linalg.eigvalsh(G_low))
        ev_full = sorted(float(x) for x in np.linalg.eigvalsh(G_full))
        lam_low, lam_full = ev_low[0], ev_full[0]

        rec = recorded[label]
        # Control: does the reassembled low band reproduce the source cycle?
        repro_abs = abs(lam_low - rec)
        repro_rel = repro_abs / abs(rec) if rec else float("inf")

        floor_old = c_star_of(d) * r8(h, LOW_T0)
        floor_new = c_star_of(d) * r8(h, NEW_T0)

        quad_checks.append(
            {
                "row": label,
                "directions_checked": len(quad_diffs),
                "max_abs_high_band_dt_diff": max(quad_diffs) if quad_diffs else 0.0,
            }
        )

        row = {
            "row": label,
            "dim": d,
            "h": h,
            "lambda_min_recorded_T0_200": rec,
            "lambda_min_reassembled_low_band": lam_low,
            "reproduction_abs_diff": repro_abs,
            "reproduction_rel_diff": repro_rel,
            "lambda_min_with_tail_T0_2643": lam_full,
            "delta_lambda_min": lam_full - lam_low,
            "max_abs_W_high_over_directions": max(abs(x) for x in w_high),
            "tail_floor_at_T0_200": floor_old,
            "tail_floor_at_T0_2643": floor_new,
            "above_floor_at_200": bool(rec > floor_old),
            "above_floor_at_2643": bool(lam_full > floor_new),
            "still_positive_with_tail": bool(lam_full > 0.0),
            "eigenvalues_with_tail": ev_full,
        }
        rows.append(row)
        print(
            "%-10s d=%2d h=%.5f  lam(200)=%.6e  lam(2643)=%.6e  "
            "delta=%+.3e  |W_high|max=%.3e  floor_new=%.3e  %s"
            % (
                label, d, h, lam_low, lam_full, row["delta_lambda_min"],
                row["max_abs_W_high_over_directions"], floor_new,
                "ABOVE" if row["above_floor_at_2643"] else "below",
            ),
            flush=True,
        )

    worst_repro = max(rows, key=lambda r: r["reproduction_rel_diff"])
    n_above_before = sum(1 for r in rows if r["above_floor_at_200"])
    n_above_after = sum(1 for r in rows if r["above_floor_at_2643"])
    n_sign_flip = sum(1 for r in rows if not r["still_positive_with_tail"])

    print()
    print("control: worst low-band reproduction rel diff = %.3e (%s)"
          % (worst_repro["reproduction_rel_diff"], worst_repro["row"]))
    print("rows above their tail floor: %d/%d at T0=200 -> %d/%d at T0=2643"
          % (n_above_before, len(rows), n_above_after, len(rows)))
    print("rows whose lambda_min went non-positive once the tail was paid: %d" % n_sign_flip)
    print("max high-band quadrature dt-halving difference: %.3e"
          % max(q["max_abs_high_band_dt_diff"] for q in quad_checks))

    out = {
        "id": "EXP-C043-RETAIL-36-38-AT-T0-2643",
        "cycle": 43,
        "packet": "RH-CONTINUUM-PRICE",
        "type": "reassembly_with_archimedean_tail_paid",
        "authority_effect": "None",
        "discharges": "CP-01 of RH_CONTINUUM_WORK_ORDER_20260905.md",
        "method": (
            "Low band [0,200] at n_t=100000 is bit-identical to cycles 36-38 and is "
            "reproduced as a control. High band [200,2643] at dt=%g is added. Both "
            "use c030.hatg_cos, which gives the origin generator half weight."
            % HIGH_DT
        ),
        "low_band": {"T0": LOW_T0, "n_t": LOW_NT},
        "high_band": {"from": LOW_T0, "to": NEW_T0, "dt": HIGH_DT,
                      "convergence_check_dt": HIGH_DT_CHECK},
        "still_unpaid": (
            "The tail beyond T0=2643, bounded by R8(h, 2643). That is "
            "tail_floor_at_T0_2643 and every row is scored against it."
        ),
        "rows": rows,
        "high_band_quadrature_checks": quad_checks,
        "vectorised_phi_equivalence": phi_equiv,
        "summary": {
            "rows": len(rows),
            "worst_low_band_reproduction_rel_diff": worst_repro["reproduction_rel_diff"],
            "worst_low_band_reproduction_row": worst_repro["row"],
            "rows_above_floor_at_T0_200": n_above_before,
            "rows_above_floor_at_T0_2643": n_above_after,
            "rows_going_non_positive_with_tail": n_sign_flip,
        },
        "fence": (
            "Positivity of a finite Gram at one N is not continuum RH, with or "
            "without the tail. This experiment changes what the numbers mean, not "
            "what they imply. CLAIM-RH remains OPEN."
        ),
    }
    dest = ROOT / "experiments" / "exp_c043_retail_36_38_at_T0_2643_result.json"
    dest.write_text(json.dumps(out, indent=1), encoding="utf-8")
    print("\nwrote %s" % dest.relative_to(ROOT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
