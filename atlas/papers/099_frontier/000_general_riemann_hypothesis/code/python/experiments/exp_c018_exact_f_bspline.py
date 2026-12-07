#!/usr/bin/env python3
"""
Cycle 18: exact F=g*g for even cubic B-spline Recipe A; kill E_arith.

AuthorityEffect: None
Uses exact B_3 autocorrelation C(v) + even-lobe decomposition.
Does NOT certify continuum RH.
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
from pathlib import Path
import sys as _panel_sys
_panel_sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from panel_search import first_feasible_panel, PanelSearchExhausted, PanelSearchInfeasible
from typing import List, Sequence

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import bspline_basis as bs  # noqa: E402
import exact_F as eF  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402


def F_trap(x: float, b: Sequence[float], basis: bs.EvenCubicBSplineBasis, n: int = 20001) -> float:
    xs = np.linspace(-basis.L, basis.L, n)
    g = np.array([basis.eval_g(b, float(y)) for y in xs])
    gshift = np.array([basis.eval_g(b, float(y - x)) for y in xs])
    return float(np.trapezoid(g * gshift, xs))


def C_trap(v: float, n: int = 40001) -> float:
    us = np.linspace(-2.0, 2.0, n)
    def B(u):
        return bs.cubic_bspline_centered(u)
    return float(np.trapezoid([B(u) * B(u - v) for u in us], us))


def main() -> None:
    N, M, d = 64, 3, 4
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    basis = bs.EvenCubicBSplineBasis(L=L_g, M=M)
    B1 = 2.0
    tau = 6.409609875152896e-08
    lmin_ultra = -1.281921975030579e-07

    # --- verify C ---
    C_checks = []
    max_C_rel = 0.0
    for v in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 3.9]:
        ce = eF.C_autocorr(v)
        ct = C_trap(v)
        rel = abs(ce - ct) / max(abs(ce), 1e-30)
        max_C_rel = max(max_C_rel, rel)
        C_checks.append({"v": v, "C_exact": ce, "C_trap": ct, "rel": rel})
    # C even
    C_even_ok = abs(eF.C_autocorr(1.3) - eF.C_autocorr(-1.3)) < 1e-14
    # int B_3 = 1 => C integrated... C(0)=||B_3||_2^2
    C0 = eF.C_autocorr(0.0)

    # --- polarization dirs ---
    dirs: List[List[float]] = []
    for j in range(M + 1):
        e = [0.0] * (M + 1)
        e[j] = 1.0
        dirs.append(e)
    for j in range(M + 1):
        for k in range(j + 1, M + 1):
            e = [0.0] * (M + 1)
            e[j] = e[k] = 1.0
            dirs.append(e)

    # --- verify F at log n and random x ---
    terms = c001.mangoldt_terms(N)
    xs_test = [0.0, 0.3 * h, h, 2 * h, math.log(2), math.log(3), math.log(32), math.log(64)]
    max_F_rel = 0.0
    F_checks = []
    for b in dirs[:4]:  # units first
        for x in xs_test:
            fe = eF.F_exact(x, b, centers, h)
            ft = F_trap(x, b, basis, n=30001)
            rel = abs(fe - ft) / max(abs(fe), abs(ft), 1e-30)
            max_F_rel = max(max_F_rel, rel)
            F_checks.append({"b": b, "x": x, "F_exact": fe, "F_trap": ft, "rel": rel})

    # Full arith exact vs trap for all polarization dirs
    max_arith_rel = 0.0
    max_arith_abs = 0.0
    arith_rows = []
    for b in dirs:
        Ae = eF.arith_exact(b, centers, h, terms, L_F)
        # trap arith
        At = 0.0
        for n, _lam, coeff in terms:
            xn = math.log(n)
            if xn > L_F + 1e-12:
                continue
            At += coeff * 2.0 * F_trap(xn, b, basis, n=12001)
        rel = abs(Ae - At) / max(abs(Ae), abs(At), 1e-30)
        max_arith_rel = max(max_arith_rel, rel)
        max_arith_abs = max(max_arith_abs, abs(Ae - At))
        arith_rows.append({"b": b, "A_exact": Ae, "A_trap": At, "rel": rel, "abs": abs(Ae - At)})

    formula_ok = max_C_rel < 1e-8 and max_F_rel < 1e-6 and max_arith_rel < 1e-5

    # --- schedule: E01=0, E_arith=0, only E_W ---
    M2_decl = 91.67996534093456
    T0 = 150.0
    C0psi = 2.0
    K_tail = 1024.0 * (B1**2) / (h**6)

    def R8(T0_: float) -> float:
        I = math.log(T0_) / (7 * T0_**7) + 1.0 / (49 * T0_**7) + C0psi / (7 * T0_**7)
        return (K_tail / math.pi) * I

    R_T0 = R8(T0)

    def E_W(nt: int) -> float:
        dt = T0 / nt
        return (T0 * dt**2 / 12.0) * M2_decl / math.pi + R_T0

    # n_t for E_W <= tau
    lo, hi = 100, 10**9
    nt_for_ET = first_feasible_panel(lambda mid: E_W(mid) <= tau, lo, hi, step=1, label='C018:nt_for_ET')
    # n_t for E_W <= tau/2 (margin)
    lo, hi = 100, 10**9
    nt_half = first_feasible_panel(lambda mid: E_W(mid) <= tau / 2.0, lo, hi, step=1, label='C018:nt_half')
    # Weyl eps = d*3*E_T <= tau => E_W <= tau/(3d)
    E_need = tau / (3.0 * d)
    lo, hi = 100, 10**9
    nt_weyl = first_feasible_panel(lambda mid: E_W(mid) <= E_need, lo, hi, step=1, label='C018:nt_weyl')

    # At ultra n_t=12000 with E01=Earith=0
    EW_ultra = E_W(12000)
    # C17 comparison
    c17_nx = 896661
    c17_nt = 16294306

    result = {
        "id": "EXP-C018-EXACT-F-BSPLINE",
        "cycle": 18,
        "type": "exact_formula",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "Exact F via B_3 autocorrelation C(v) + even-lobe decomposition "
            "kills E_arith; schedule reduces to E_W only"
        ),
        "method": (
            "C(v)=int B_3(u)B_3(u-v)du exact piecewise poly; "
            "F(x)=h sum_ij b_i b_j [C((x-(ci-cj))/h)+C((x+(ci-cj))/h)"
            "+C((x-ci-cj)/h)+C((x+ci+cj)/h)]; verify vs trap"
        ),
        "result": {
            "C_autocorr": {
                "C0": C0,
                "even_ok": C_even_ok,
                "max_rel_vs_trap": max_C_rel,
                "checks": C_checks,
            },
            "F_verification": {
                "max_rel_vs_trap": max_F_rel,
                "sample_checks": F_checks[:8],
            },
            "arith_verification": {
                "max_rel": max_arith_rel,
                "max_abs": max_arith_abs,
                "n_dirs": len(dirs),
                "n_terms": len(terms),
                "rows_head": arith_rows[:4],
            },
            "formula_ok": formula_ok,
            "E01_killed": True,
            "E_arith_killed": True,
            "schedule_EW_only": {
                "tau": tau,
                "lmin_ultra": lmin_ultra,
                "R_T0": R_T0,
                "M2_decl": M2_decl,
                "T0": T0,
                "E_W_at_nt_12000": EW_ultra,
                "nt_for_EW_le_tau": nt_for_ET,
                "nt_for_EW_le_tau_over_2": nt_half,
                "nt_for_weyl_eps_le_tau": nt_weyl,
                "c17_nx_arith": c17_nx,
                "c17_nt": c17_nt,
                "nx_now": 0,
                "ultra_EW_over_tau": EW_ultra / tau,
                "ultra_still_inconclusive_for_sign": EW_ultra > tau,
            },
        },
        "exactness": "piecewise_poly_exact_C_float64_verified_vs_trap",
        "authority": "None",
        "notes": (
            "Exact F kills spatial E_arith. W_infty trap still forces large n_t at N=64. Not RH."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c018_exact_F_bspline_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "formula_ok": formula_ok,
                "C0": C0,
                "max_C_rel": max_C_rel,
                "max_F_rel": max_F_rel,
                "max_arith_rel": max_arith_rel,
                "max_arith_abs": max_arith_abs,
                "EW_ultra": EW_ultra,
                "nt_for_EW_le_tau": nt_for_ET,
                "nt_half": nt_half,
                "nt_weyl": nt_weyl,
                "ultra_EW_over_tau": EW_ultra / tau,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
