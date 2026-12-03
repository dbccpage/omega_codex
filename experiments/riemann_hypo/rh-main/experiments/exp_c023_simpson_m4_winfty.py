#!/usr/bin/env python3
"""
Cycle 23 (QA-16): Composite Simpson W_infty under M4 envelope + c*=5.5.

AuthorityEffect: None
G16 C21 lambda_min + R8 tail; declared M4=1.25*max|f^{(4)}|. Not continuum RH.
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

import archimedean as arch  # noqa: E402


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


def max_f_deriv(
    b: Sequence[float],
    centers: Sequence[float],
    h: float,
    T0: float,
    order: int,
    n: int,
) -> float:
    """Max |d^order/dt^order (Psi phi)| on [0,T0] via successive np.gradient."""
    ts = np.linspace(0.0, T0, n)
    f = np.array(
        [arch.psi_density(float(t)) * phi(float(t), b, centers, h) for t in ts]
    )
    dt = float(ts[1] - ts[0])
    g = f
    for _ in range(order):
        g = np.gradient(g, dt)
    # drop edge contamination from finite differences
    m = max(order * 4, 20)
    return float(np.max(np.abs(g[m:-m])))


def main() -> None:
    N, M, d = 16, 3, 4
    L_g = 0.5 * math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    B1 = 2.0
    t_star = 2.0 / h
    C0 = 2.0
    T0 = 200.0
    assert T0 >= t_star

    # C21 float witness + C22 Weyl
    lmin = 1.881e-07
    tau = 0.5 * lmin
    c_star = 0.5 * (3 * d - 1)  # 5.5
    c_old_trap = 12.0  # historical crude (for comparison only)
    M2_c21 = 32.03  # declared C21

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

    n_samp = 80000
    print(
        f"N={N} M={M} h={h:.6f} t*={t_star:.4f} T0={T0} dirs={len(dirs)} n_samp={n_samp}",
        flush=True,
    )
    print("Measuring M2 and M4 on pol. dirs ...", flush=True)
    m2_by = {}
    m4_by = {}
    for i, b in enumerate(dirs):
        m2_by[str(i)] = max_f_deriv(b, centers, h, T0, order=2, n=n_samp)
        m4_by[str(i)] = max_f_deriv(b, centers, h, T0, order=4, n=n_samp)
        print(
            f"  dir {i}: M2_samp={m2_by[str(i)]:.6e} M4_samp={m4_by[str(i)]:.6e}",
            flush=True,
        )

    max_m2 = max(m2_by.values())
    max_m4 = max(m4_by.values())
    M2_decl = 1.25 * max_m2
    M4_decl = 1.25 * max_m4
    print(f"max M2_samp={max_m2:.6e} M2_decl={M2_decl:.6e}", flush=True)
    print(f"max M4_samp={max_m4:.6e} M4_decl={M4_decl:.6e}", flush=True)

    K_tail = 1024.0 * (B1**2) / (h**6)

    def R8(T0_: float) -> float:
        I = (
            math.log(T0_) / (7 * T0_**7)
            + 1.0 / (49 * T0_**7)
            + C0 / (7 * T0_**7)
        )
        return (K_tail / math.pi) * I

    R_T0 = R8(T0)

    def E_W_trap(nt: int, M2: float = M2_decl) -> float:
        # composite trapezoid: |E| <= T0 * h^2 / 12 * M2, h=T0/nt
        dt = T0 / nt
        return (T0 * dt * dt / 12.0) * M2 / math.pi + R_T0

    def E_W_simp(nt: int, M4: float = M4_decl) -> float:
        # composite Simpson, nt even panels: |E| <= T0 * h^4 / 180 * M4
        # use even nt (round up if odd)
        n = nt if nt % 2 == 0 else nt + 1
        dt = T0 / n
        return (T0 * (dt**4) / 180.0) * M4 / math.pi + R_T0

    def eps(nt: int, c: float, mode: str) -> float:
        if mode == "trap":
            return c * E_W_trap(nt)
        return c * E_W_simp(nt)

    def nt_for(c: float, mode: str, target: float, hi0: int = 200_000_000) -> int:
        # Search integer grid indices; rounded Simpson midpoints can stall.
        if mode == "simp":
            return first_feasible_panel(
                lambda nt: eps(nt, c, mode) <= target, 2, hi0,
                step=2, label="C023:nt_for:simp",
            )
        lo, hi = 2, hi0
        return first_feasible_panel(lambda mid: eps(mid, c, mode) <= target, lo, hi, step=1, label='C023:nt_for')

    # Schedules under c*
    nt_trap_cstar = nt_for(c_star, "trap", tau)
    nt_simp_cstar = nt_for(c_star, "simp", tau)
    nt_trap_cold = nt_for(c_old_trap, "trap", tau)  # historical c=12 + trap
    # Also with C21 M2 for trap comparability
    nt_trap_c21M2 = None

    def E_W_trap_c21(nt: int) -> float:
        dt = T0 / nt
        return (T0 * dt * dt / 12.0) * M2_c21 / math.pi + R_T0

    def nt_for_c21():
        lo, hi = 2, 200_000_000
        return first_feasible_panel(lambda mid: c_star * E_W_trap_c21(mid) <= tau, lo, hi, step=1, label='C023:nt_for_c21')

    nt_trap_c21M2 = nt_for_c21()

    bar = 2_000_000
    practical = {}
    for nt in [
        10_000,
        50_000,
        100_000,
        200_000,
        500_000,
        1_000_000,
        2_000_000,
        5_000_000,
        nt_simp_cstar,
        nt_trap_cstar,
    ]:
        nt = int(nt)
        if nt % 2 == 1:
            nt += 1
        e_s = E_W_simp(nt)
        e_t = E_W_trap(nt)
        practical[str(nt)] = {
            "n_t": nt,
            "E_W_simp": e_s,
            "E_W_trap": e_t,
            "eps_simp_cstar": c_star * e_s,
            "eps_trap_cstar": c_star * e_t,
            "lower_simp": lmin - c_star * e_s,
            "lower_trap": lmin - c_star * e_t,
            "cert_simp": (lmin - c_star * e_s) > 0,
            "cert_trap": (lmin - c_star * e_t) > 0,
        }

    margin_ok_2e6_under_declared_m4_simp = (lmin - c_star * E_W_simp(bar)) > 0
    margin_ok_5e5_under_declared_m4_simp = (lmin - c_star * E_W_simp(500_000)) > 0

    # asymptotic: when R negligible, n ~ (const * M4 / (tau/c))^{1/4}
    # check R vs trap at n_t*
    ew_star = E_W_simp(nt_simp_cstar)
    trap_part_star = ew_star - R_T0

    if margin_ok_5e5_under_declared_m4_simp:
        verdict = "SIMPSON_CERT_AT_N_T_5E5"
    elif margin_ok_2e6_under_declared_m4_simp:
        verdict = "SIMPSON_CERT_AT_N_T_LE_2E6"
    elif nt_simp_cstar <= bar:
        verdict = f"SIMPSON_NT_STAR_{nt_simp_cstar}_LE_2E6"
    else:
        over = nt_simp_cstar / bar
        verdict = f"SIMPSON_NT_STAR_{nt_simp_cstar}_OVER_2E6_BY_{over:.2f}X"

    # Compare improvement vs C22 trap+c*
    ratio_vs_c22 = nt_simp_cstar / 21070281.0

    result = {
        "id": "EXP-C023-SIMPSON-M4-WINFTY",
        "cycle": 23,
        "type": "quadrature_order_upgrade",
        "N": N,
        "M": M,
        "d": d,
        "hypothesis": (
            "Composite Simpson O(n_t^{-4}) with declared M4 envelope "
            "reduces n_t* under c*=5.5 for G16 residual-floor lambda_min"
        ),
        "method": (
            "Measure max|f^(4)| via 4x gradient on pol. dirs; M4=1.25*max; "
            "E_simp=T0 h^4 M4/180; E_W=E_simp/pi+R8; eps=c* E_W; binary search n_t*"
        ),
        "result": {
            "geometry": {
                "h": h,
                "centers": centers,
                "t_star": t_star,
                "T0": T0,
                "B1": B1,
            },
            "M2_samp_max": max_m2,
            "M2_declared": M2_decl,
            "M2_c21": M2_c21,
            "M4_samp_max": max_m4,
            "M4_declared": M4_decl,
            "m2_by_dir": m2_by,
            "m4_by_dir": m4_by,
            "n_samp": n_samp,
            "R_T0": R_T0,
            "c_star": c_star,
            "lambda_min": lmin,
            "tau": tau,
            "nt_star_simp_cstar": nt_simp_cstar,
            "nt_star_trap_cstar_this_M2": nt_trap_cstar,
            "nt_star_trap_cstar_c21_M2": nt_trap_c21M2,
            "nt_star_trap_c12_this_M2": nt_trap_cold,
            "ratio_simp_over_c22_trap": ratio_vs_c22,
            "E_W_at_nt_star_simp": ew_star,
            "trap_part_at_nt_star": trap_part_star,
            "R_share_at_nt_star": R_T0 / ew_star if ew_star else None,
            "replay_positive_under_declared_m4_at_5e5_simp": margin_ok_5e5_under_declared_m4_simp,
            "replay_positive_under_declared_m4_at_2e6_simp": margin_ok_2e6_under_declared_m4_simp,
            "lower_at_2e6_simp": lmin - c_star * E_W_simp(bar),
            "lower_at_5e5_simp": lmin - c_star * E_W_simp(500_000),
            "practical_table": practical,
            "verdict": verdict,
        },
        "exactness": "declared_M4_1p25x_measured_fourth_deriv_R8_tail",
        "authority": "None",
        "notes": (
            "Finite G16 schedule only. Simpson formula classical. "
            "M4 from float finite differences + 1.25 safety. Not RH."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c023_simpson_m4_winfty_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    summary = {
        "verdict": verdict,
        "M2_decl": M2_decl,
        "M4_decl": M4_decl,
        "R_T0": R_T0,
        "nt_simp": nt_simp_cstar,
        "nt_trap_cstar": nt_trap_cstar,
        "nt_trap_c21M2_cstar": nt_trap_c21M2,
        "margin_ok_2e6_under_declared_m4": margin_ok_2e6_under_declared_m4_simp,
        "margin_ok_5e5_under_declared_m4": margin_ok_5e5_under_declared_m4_simp,
        "lower_2e6": lmin - c_star * E_W_simp(bar),
        "ratio_vs_c22": ratio_vs_c22,
        "out": str(out),
    }
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
