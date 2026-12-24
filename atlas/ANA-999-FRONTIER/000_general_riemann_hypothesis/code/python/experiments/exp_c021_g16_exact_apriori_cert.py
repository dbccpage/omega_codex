#!/usr/bin/env python3
"""
Cycle 21: A priori cert attempt for Recipe A G_16 (M=3) with exact poles + F.

AuthorityEffect: None
E01=E_arith=0. W_infty split + measured M2 (1.25x) envelope. Not continuum RH.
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
    b: Sequence[float], centers: Sequence[float], h: float, T: float, n_t: int
) -> float:
    ts = np.linspace(0.0, T, n_t + 1)
    f = np.array(
        [arch.psi_density(float(t)) * phi(float(t), b, centers, h) for t in ts]
    )
    return float(np.trapezoid(f, ts) / math.pi)


def W_N(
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
        We.append(W_N(e[j], centers, h, terms, L_F, T_arch, n_t)["T"])
    G = [[0.0] * dim for _ in range(dim)]
    for j in range(dim):
        G[j][j] = We[j]
    for j in range(dim):
        for k in range(j + 1, dim):
            b = [e[j][i] + e[k][i] for i in range(dim)]
            Tjk = W_N(b, centers, h, terms, L_F, T_arch, n_t)["T"]
            G[j][k] = G[k][j] = 0.5 * (Tjk - We[j] - We[k])
    return G, We


def main() -> None:
    N, M, d = 16, 3, 4
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    B1 = 2.0
    terms = c001.mangoldt_terms(N)
    t_star = 2.0 / h
    C0 = 2.0
    T0 = 150.0
    assert T0 >= t_star

    # Polarization dirs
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

    def max_fpp(b, T0_: float, n: int = 30000) -> float:
        ts = np.linspace(0.0, T0_, n)
        f = np.array(
            [arch.psi_density(float(t)) * phi(float(t), b, centers, h) for t in ts]
        )
        dt = ts[1] - ts[0]
        fp = np.gradient(f, dt)
        fpp = np.gradient(fp, dt)
        return float(np.max(np.abs(fpp)))

    print(f"N={N} M={M} L_g={L_g:.6f} h={h:.6f} t_star={t_star:.4f}", flush=True)
    print(f"Measuring M2 on [0,{T0}] over {len(dirs)} dirs ...", flush=True)
    measured = {str(i): max_fpp(b, T0) for i, b in enumerate(dirs)}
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

    def E_W(nt: int, M2_: float = M2) -> float:
        dt = T0 / nt
        return (T0 * dt**2 / 12.0) * M2_ / math.pi + R_T0

    def eps_weyl(nt: int, M2_: float = M2) -> float:
        return d * 3.0 * E_W(nt, M2_)

    # Float G assembly
    n_t_float = 30000
    T_float = 500.0
    print(f"Assembling G_16 exact poles+F n_t={n_t_float} T={T_float} ...", flush=True)
    G, We = assemble_G(centers, h, d, terms, L_F, T_float, n_t_float)
    evals = sorted(c001.symmetric_eigenvalues(G))
    lmin = evals[0]
    target = abs(lmin) / 2.0 if lmin != 0 else 1e-20
    print(f"  lambda_min={lmin:.12e} evals={evals}", flush=True)
    print(f"  W_units={We}", flush=True)

    sign = (
        "negative"
        if lmin < -1e-12
        else ("positive" if lmin > 1e-12 else "near_zero")
    )

    # n_t schedules
    def nt_for(pred, hi0=50_000_000):
        lo, hi = 1000, hi0
        return first_feasible_panel(lambda mid: pred(mid), lo, hi, step=1, label='C021:nt_for')

    if lmin > 0:
        nt_star = nt_for(lambda nt: eps_weyl(nt) <= target)
        nt_pos = nt_for(lambda nt: lmin - eps_weyl(nt) > 0)
    else:
        # cannot certify positivity if float lmin <= 0
        nt_star = None
        nt_pos = None

    practical = {}
    for nt in [5_000, 50_000, 100_000, 500_000, 1_000_000, 2_000_000, 5_000_000, 10_000_000]:
        epw = eps_weyl(nt)
        lower = lmin - epw
        practical[str(nt)] = {
            "n_t": nt,
            "E_W": E_W(nt),
            "eps_weyl": epw,
            "lower": lower,
            "upper": lmin + epw,
            "numerical_positivity_conditional_on_declared_m4": lower > 0 and lmin > 0,
            "eps_lt_abs_lmin_over_2": epw <= target,
        }

    if nt_star is not None:
        practical[str(nt_star)] = {
            "n_t": nt_star,
            "E_W": E_W(nt_star),
            "eps_weyl": eps_weyl(nt_star),
            "lower": lmin - eps_weyl(nt_star),
            "upper": lmin + eps_weyl(nt_star),
            "numerical_positivity_conditional_on_declared_m4": lmin - eps_weyl(nt_star) > 0,
            "eps_lt_abs_lmin_over_2": True,
        }

    margin_ok_2e6_under_declared_m4 = lmin > 0 and (lmin - eps_weyl(2_000_000)) > 0
    margin_ok_5e5_under_declared_m4 = lmin > 0 and (lmin - eps_weyl(500_000)) > 0

    if lmin <= 0:
        verdict = "FLOAT_LMIN_NONPOSITIVE_NO_PSD_CERT"
    elif margin_ok_5e5_under_declared_m4:
        verdict = "NUMERICAL_POSITIVITY_AT_N_T_5E5_CONDITIONAL"
    elif margin_ok_2e6_under_declared_m4:
        verdict = "NUMERICAL_POSITIVITY_CONDITIONAL_AT_N_T_LE_2E6"
    elif nt_star is not None and nt_star <= 2_000_000:
        verdict = "REPLAY_MARGIN_NT_STAR_LE_2E6"
    elif nt_star is not None:
        verdict = f"NT_STAR_EXCEEDS_2E6_NT_STAR_{nt_star}"
    else:
        verdict = "INCONCLUSIVE"

    # Compare C6 float
    c6_lmin = 7.314768680464152e-08

    result = {
        "id": "EXP-C021-G16-EXACT-APRIORI-REPLAY_CONDITIONAL",
        "cycle": 21,
        "type": "numerical_replay_conditional_majorant",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "Exact poles+F + W_infty split M2 envelope gives enclosure of "
            "lambda_min(G_16) or forces nt schedule"
        ),
        "method": (
            "Exact poles (sinhc4); exact F; exact sinc4 phi; "
            "M2=1.25*max|(Psi phi)''|; R8 tail; Weyl eps=d*3*E_W; E01=Earith=0"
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
                "B1": B1,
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
                "sign": sign,
            },
            "compare_c6_float_lmin": c6_lmin,
            "target_eps_abs_lmin_over_2": target,
            "nt_star_eps_lt_target": nt_star,
            "nt_star_lower_positive": nt_pos,
            "practical_table": practical,
            "replay_positive_under_declared_m4_at_5e5": margin_ok_5e5_under_declared_m4,
            "replay_positive_under_declared_m4_at_2e6": margin_ok_2e6_under_declared_m4,
            "E01": 0.0,
            "E_arith": 0.0,
            "verdict": verdict,
        },
        "exactness": "exact_poles_F_declared_M2_1p25x_measured_t8_tail",
        "authority": "None",
        "notes": (
            "Finite G_16 enclosure attempt only. Not RH. "
            "Small lambda_min forces large nt under present M2."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c021_g16_exact_apriori_cert_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "lmin": lmin,
                "sign": sign,
                "target": target,
                "M2": M2,
                "R_T0": R_T0,
                "nt_star": nt_star,
                "nt_pos": nt_pos,
                "at_5e5": practical.get("500000"),
                "at_2e6": practical.get("2000000"),
                "at_1e7": practical.get("10000000"),
                "c6_lmin": c6_lmin,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
