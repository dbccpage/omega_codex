#!/usr/bin/env python3
"""
Cycle 19: Practical numerical margin (conditional majorants) for Recipe A G_5 with exact poles + exact F.

AuthorityEffect: None
E01 = E_arith = 0. Only W_infty split trap + t^{-8} tail. Not continuum RH.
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
from typing import List, Sequence, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402
import bspline_basis as bs  # noqa: E402
import exact_F as eF  # noqa: E402
import exact_poles as ep  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402


def sinc4(z: float) -> float:
    if abs(z) < 1e-15:
        return 1.0
    return (math.sin(z) / z) ** 4


def hatg_cos(t: float, b: Sequence[float], centers: Sequence[float], h: float) -> float:
    s = 0.0
    for bk, c in zip(b, centers):
        s += bk * 2.0 * h * math.cos(t * c) * sinc4(t * h / 2.0)
    return s


def phi(t: float, b: Sequence[float], centers: Sequence[float], h: float) -> float:
    v = hatg_cos(t, b, centers, h)
    return v * v


def W_infty_trap(
    b: Sequence[float],
    centers: Sequence[float],
    h: float,
    T: float,
    n_t: int,
) -> float:
    """(1/pi) int_0^T Psi(t) phi(t) dt composite trap."""
    ts = np.linspace(0.0, T, n_t + 1)
    f = np.array(
        [arch.psi_density(float(t)) * phi(float(t), b, centers, h) for t in ts]
    )
    return float(np.trapezoid(f, ts) / math.pi)


def W_N_exact_arith_poles(
    b: Sequence[float],
    centers: Sequence[float],
    h: float,
    terms: list,
    L_F: float,
    T_arch: float,
    n_t: int,
) -> dict:
    poles = ep.poles_even(b, centers, h)
    Ar = eF.arith_exact(b, centers, h, terms, L_F)
    W = W_infty_trap(b, centers, h, T_arch, n_t)
    return {"T": poles - Ar + W, "poles": poles, "arith": Ar, "W_infty": W}


def assemble_G(
    centers: Sequence[float],
    h: float,
    dim: int,
    terms: list,
    L_F: float,
    T_arch: float,
    n_t: int,
) -> Tuple[List[List[float]], List[float]]:
    e = [[1.0 if i == j else 0.0 for i in range(dim)] for j in range(dim)]
    We = []
    for j in range(dim):
        We.append(W_N_exact_arith_poles(e[j], centers, h, terms, L_F, T_arch, n_t)["T"])
    G = [[0.0] * dim for _ in range(dim)]
    for j in range(dim):
        G[j][j] = We[j]
    for j in range(dim):
        for k in range(j + 1, dim):
            b = [e[j][i] + e[k][i] for i in range(dim)]
            Tjk = W_N_exact_arith_poles(b, centers, h, terms, L_F, T_arch, n_t)["T"]
            val = 0.5 * (Tjk - We[j] - We[k])
            G[j][k] = G[k][j] = val
    return G, We


def main() -> None:
    N, M, d = 5, 2, 3
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    basis = bs.EvenCubicBSplineBasis(L=L_g, M=M)
    assert abs(basis.h - h) < 1e-15
    B1 = 2.0
    terms = c001.mangoldt_terms(N)
    t_star = 2.0 / h
    C0 = 2.0
    T0 = 120.0
    assert T0 >= t_star

    # Polarization dirs for M2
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

    def max_fpp(b, T0_: float, n: int = 40000) -> float:
        ts = np.linspace(0.0, T0_, n)
        f = np.array(
            [arch.psi_density(float(t)) * phi(float(t), b, centers, h) for t in ts]
        )
        dt = ts[1] - ts[0]
        fp = np.gradient(f, dt)
        fpp = np.gradient(fp, dt)
        return float(np.max(np.abs(fpp)))

    print("Measuring M2 on [0,T0] ...", flush=True)
    measured = {str(b): max_fpp(b, T0) for b in dirs}
    max_meas = max(measured.values())
    M2 = 1.25 * max_meas
    print(f"  max_meas={max_meas:.6e} M2={M2:.6e}", flush=True)

    K_tail = 1024.0 * (B1**2) / (h**6)

    def R8(T0_: float) -> float:
        I = (
            math.log(T0_) / (7 * T0_**7)
            + 1.0 / (49 * T0_**7)
            + C0 / (7 * T0_**7)
        )
        return (K_tail / math.pi) * I

    R_T0 = R8(T0)

    def E_W(nt: int) -> float:
        dt = T0 / nt
        return (T0 * dt**2 / 12.0) * M2 / math.pi + R_T0

    def eps_weyl(nt: int) -> float:
        # E01=E_arith=0; E_T = E_W; delta_entry <= 3 E_T; eps <= d * delta
        return d * 3.0 * E_W(nt)

    # Assemble float G with exact poles/F and high n_t for float lambda_min
    n_t_float = 50000
    T_float = 400.0  # integrate further for float value (budget uses split)
    print(f"Assembling G_5 exact poles+F, n_t={n_t_float} T={T_float} ...", flush=True)
    G, We = assemble_G(centers, h, d, terms, L_F, T_float, n_t_float)
    evals = sorted(c001.symmetric_eigenvalues(G))
    lmin = evals[0]
    target = lmin / 2.0
    print(f"  lambda_min_float={lmin:.12e} evals={evals}", flush=True)

    # n_t* for eps < lmin/2 and for lower bound > 0
    lo, hi = 1000, 5_000_000
    nt_star = first_feasible_panel(lambda mid: eps_weyl(mid) <= target, lo, hi, step=1, label='C019:nt_star')
    lo2, hi2 = 1000, 5_000_000
    nt_pos = first_feasible_panel(lambda mid: lmin - eps_weyl(mid) > 0, lo2, hi2, step=1, label='C019:nt_pos')

    # Practical budgets
    practical = {}
    for nt in [5000, 50000, 100000, 200000, 336586, 500000, 1000000, 2000000, nt_star, nt_pos]:
        eW = E_W(nt)
        epw = eps_weyl(nt)
        practical[str(nt)] = {
            "n_t": nt,
            "E_W": eW,
            "eps_weyl": epw,
            "lower": lmin - epw,
            "upper": lmin + epw,
            "numerical_positivity_conditional_on_declared_m4": (lmin - epw) > 0,
            "eps_lt_lmin_over_2": epw <= target,
        }

    # Compare C10 (had poles/arith error)
    c10_nt = 336586
    replay_positive_under_declared_m4_at_5e5 = practical.get("500000", {}).get("numerical_positivity_conditional_on_declared_m4", False)
    replay_positive_under_declared_m4_at_2e6 = practical.get("2000000", {}).get("numerical_positivity_conditional_on_declared_m4", False)
    replay_positive_under_declared_m4_at_nt_star = practical[str(nt_star)]["numerical_positivity_conditional_on_declared_m4"]

    # Also assemble at n_t covering [0,T0] only for consistency check of W on split
    # Use T_float assembly as float witness.

    if replay_positive_under_declared_m4_at_5e5:
        verdict = "NUMERICAL_POSITIVITY_AT_N_T_5E5_CONDITIONAL"
    elif replay_positive_under_declared_m4_at_2e6:
        verdict = "NUMERICAL_POSITIVITY_CONDITIONAL_AT_N_T_LE_2E6"
    elif nt_pos <= 2_000_000:
        verdict = "REPLAY_MARGIN_WITH_NT_STAR_LE_2E6"
    elif nt_star <= 2_000_000:
        verdict = "EPS_LT_LMIN_HALF_AT_NT_STAR_LE_2E6"
    else:
        verdict = "NT_STAR_EXCEEDS_2E6"

    # Sanity: poles exact vs trap
    b0 = [1.0, 0.0, 0.0]
    p_ex = ep.poles_even(b0, centers, h)
    xs = np.linspace(-L_g, L_g, 20001)
    g = np.array([basis.eval_g(b0, float(x)) for x in xs])
    h0 = float(np.trapezoid(g * np.exp(-0.5 * xs), xs))
    h1 = float(np.trapezoid(g * np.exp(0.5 * xs), xs))
    p_tr = 2.0 * h0 * h1
    A_ex = eF.arith_exact(b0, centers, h, terms, L_F)

    result = {
        "id": "EXP-C019-G5-EXACT-APRIORI-REPLAY_CONDITIONAL",
        "cycle": 19,
        "type": "numerical_replay_conditional_majorant",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "With E01=E_arith=0 (exact poles+F), W_infty split majorant (if true) would bound "
            "lambda_min(G_5)>0 at practical n_t"
        ),
        "method": (
            "Exact poles (sinhc4); exact F/C(v); W_infty exact sinc4 phi; "
            "M2=1.25*max|(Psi phi)''|; R8 t^{-8} tail; Weyl eps=d*3*E_W"
        ),
        "result": {
            "geometry": {
                "L_g": L_g,
                "L_F": L_F,
                "h": h,
                "centers": centers,
                "d": d,
                "t_star": t_star,
                "T0": T0,
            },
            "M2_measured_max": max_meas,
            "M2_declared": M2,
            "measured_fpp": measured,
            "K_tail": K_tail,
            "R_T0": R_T0,
            "float_assembly": {
                "T_arch": T_float,
                "n_t": n_t_float,
                "G": G,
                "W_units": We,
                "eigenvalues": evals,
                "lambda_min": lmin,
            },
            "target_eps_lmin_over_2": target,
            "nt_star_eps_lt_target": nt_star,
            "nt_star_lower_bound_positive": nt_pos,
            "E_W_at_nt_star": E_W(nt_star),
            "eps_at_nt_star": eps_weyl(nt_star),
            "enclosure_at_nt_star": {
                "lower": lmin - eps_weyl(nt_star),
                "upper": lmin + eps_weyl(nt_star),
            },
            "practical_table": practical,
            "compare_c10_nt": c10_nt,
            "improvement_vs_c10": c10_nt / nt_star if nt_star else None,
            "sanity_poles_trap_diff": abs(p_ex - p_tr),
            "sanity_arith_e0": A_ex,
            "E01": 0.0,
            "E_arith": 0.0,
            "verdict": verdict,
            "numerical_positivity_conditional_on_declared_m4": bool(
                replay_positive_under_declared_m4_at_nt_star or replay_positive_under_declared_m4_at_5e5 or replay_positive_under_declared_m4_at_2e6
            ),
        },
        "exactness": (
            "exact_poles_exact_F_declared_M2_envelope_analytic_t8_tail_"
            "float_lambda_min_witness"
        ),
        "authority": "None",
        "notes": (
            "Finite G_5 a priori enclosure only. Certified PSD at N=5 is NOT RH. "
            "M2 is 1.25x measured numerical envelope (declared majorant)."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c019_g5_exact_apriori_cert_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "lmin": lmin,
                "target": target,
                "M2": M2,
                "R_T0": R_T0,
                "nt_star": nt_star,
                "nt_pos": nt_pos,
                "eps_star": eps_weyl(nt_star),
                "lower_star": lmin - eps_weyl(nt_star),
                "at_5e5": practical["500000"],
                "at_2e6": practical["2000000"],
                "c10_nt": c10_nt,
                "improvement": c10_nt / nt_star,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
