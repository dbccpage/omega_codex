#!/usr/bin/env python3
"""
Cycle 16: a priori assembly error majorant for Recipe A W_N at N=64, M=3.

AuthorityEffect: None
Exact sinc^4 phi (spatial FT exact); trap poles/arith; W_infty split + t^{-8} tail;
measured M2 envelope * 1.25 for low-band trap. Does NOT certify continuum RH.

QA-11: compare total E (and Weyl eps on Gram) to |lambda_min_ultra|/2.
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

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402


def sinc4(z: float) -> float:
    if abs(z) < 1e-15:
        return 1.0
    return (math.sin(z) / z) ** 4


def main() -> None:
    N, M, d = 64, 3, 4
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    B1 = 2.0  # polarization ||b||_1 max for e_j, e_j+e_k
    t_star = 2.0 / h
    C0 = 2.0

    # Ultra float assembly (Cycle 15)
    n_x_ultra = 5000  # panels ~ n_g-1 with n_g=5001
    n_g_ultra = 5001
    T_ultra = 800.0
    n_t_ultra = 12000
    Delta_x = 2.0 * L_g / n_x_ultra
    lmin_ultra = -1.281921975030579e-07
    target = abs(lmin_ultra) / 2.0

    # --- spline majorants (same as C9) ---
    g_inf = (2.0 / 3.0) * B1
    gp_inf = (2.0 / 3.0) * B1 / h
    gpp_inf = 2.0 * B1 / (h * h)

    # --- poles E01 ---
    M2_pole = math.exp(L_g / 2.0) * (gpp_inf + 1.0 * gp_inf + 0.25 * g_inf)
    E_pole = (L_g * Delta_x**2 / 6.0) * M2_pole
    hatg_bound = (4.0 / 3.0) * B1 * L_g
    E01 = (16.0 / 3.0) * B1 * L_g * E_pole + 2.0 * E_pole**2

    # --- arith: exact Sigma_Lambda for n<=64 ---
    terms = c001.mangoldt_terms(N)
    Sigma_Lam = 0.0
    for n, _lam, coeff in terms:
        # coeff is Lambda(n)/sqrt(n) * (sign convention in c001)
        # c001 returns (n, Lambda(n), Lambda(n)/sqrt(n)) typically
        Sigma_Lam += abs(coeff)
    M2_F = 32.0 * B1**2 / (9.0 * h * h)
    E_F_one = (L_g * Delta_x**2 / 6.0) * M2_F
    E_arith = 2.0 * Sigma_Lam * E_F_one

    # --- exact phi structure ---
    def hatg_cos(t: float, b) -> float:
        return sum(
            bk * 2.0 * h * math.cos(t * c) * sinc4(t * h / 2.0)
            for bk, c in zip(b, centers)
        )

    def phi(t: float, b) -> float:
        v = hatg_cos(t, b)
        return v * v

    # Polarization directions
    dirs = []
    for j in range(M + 1):
        e = [0.0] * (M + 1)
        e[j] = 1.0
        dirs.append(e)
    for j in range(M + 1):
        for k in range(j + 1, M + 1):
            e = [0.0] * (M + 1)
            e[j] = e[k] = 1.0
            dirs.append(e)

    # --- W_infty sharp split: K for t^{-8} phi ---
    # |hatg| <= 32 B1 / (t^4 h^3) for t >= t_star = 2/h
    # phi <= K / t^8 with K = 1024 B1^2 / h^6
    K_tail = 1024.0 * (B1**2) / (h**6)

    def R8(T0: float) -> float:
        I = math.log(T0) / (7 * T0**7) + 1.0 / (49 * T0**7) + C0 / (7 * T0**7)
        return (K_tail / math.pi) * I

    # Choose T0 for low-band trap: max(t_star, 120) or min(T_ultra, ...)
    T0_candidates = [120.0, 150.0, 200.0, 250.0, max(t_star, 120.0)]
    T0 = 150.0
    if T0 < t_star:
        T0 = t_star

    # Measure M2 = ||(Psi phi)''|| on [0,T0] over polarization dirs
    def max_fpp(b, T0_: float, n: int = 30000) -> float:
        ts = np.linspace(0.0, T0_, n)
        f = np.array([arch.psi_density(float(t)) * phi(float(t), b) for t in ts])
        dt = ts[1] - ts[0]
        fp = np.gradient(f, dt)
        fpp = np.gradient(fp, dt)
        return float(np.max(np.abs(fpp)))

    print(f"Measuring M2 on [0,{T0}] over {len(dirs)} dirs ...", flush=True)
    measured = {str(i): max_fpp(b, T0) for i, b in enumerate(dirs)}
    max_meas = max(measured.values())
    M2 = 1.25 * max_meas  # declared envelope
    print(f"  max_meas={max_meas:.6e} M2_decl={M2:.6e}", flush=True)

    R_T0 = R8(T0)

    def E_W_trap_at(nt: int, T0_: float = T0, M2_: float = M2) -> float:
        dt = T0_ / nt
        E_trap = (T0_ * dt**2 / 12.0) * M2_
        return E_trap / math.pi

    def E_T_at(nx: int, nt: int, T0_: float = T0) -> dict:
        Dx = 2.0 * L_g / nx
        Ep = (L_g * Dx**2 / 6.0) * M2_pole
        E01_ = (16.0 / 3.0) * B1 * L_g * Ep + 2.0 * Ep**2
        EF1 = (L_g * Dx**2 / 6.0) * M2_F
        Ea = 2.0 * Sigma_Lam * EF1
        # If numerical W_infty integrates to T_ultra > T0, account:
        # ultra code integrates [0, T_ultra] fully by trap (no analytic tail split).
        # Majorant for full trap on [0,T_ultra] would need M2 on full band — worse.
        # For a priori on *split method*, E_W = E_W_trap([0,T0]) + R8(T0).
        # For budget of *existing ultra float* (trap to T_ultra without split):
        # use E_W_trap_full with M2 measured on [0,T_ultra] *or* split majorant
        # as an upper bound only if we re-ran with split. Report both.
        Ew_split = E_W_trap_at(nt, T0_, M2) + R8(T0_)
        E_tot_split = E01_ + Ea + Ew_split
        return {
            "n_x": nx,
            "n_t": nt,
            "E01": E01_,
            "E_arith": Ea,
            "E_W_split": Ew_split,
            "E_T_split": E_tot_split,
            "delta_entry": 3.0 * E_tot_split,
            "eps_weyl": d * 3.0 * E_tot_split,
        }

    # Budget at ultra spatial grid + various n_t on split method
    at_ultra_spatial = E_T_at(n_x_ultra, n_t_ultra, T0)
    # Also budget if we used trap n_t only on [0,T0] with enough panels
    schedules = {}
    for nt in [12000, 50000, 100000, 200000, 500000, 1_000_000]:
        schedules[str(nt)] = E_T_at(n_x_ultra, nt, T0)

    # n_t need for E_T_split < target (with fixed ultra n_x)
    def et_nt(nt: int) -> float:
        return E_T_at(n_x_ultra, nt, T0)["E_T_split"]

    lo, hi = 1000, 20_000_000
    nt_for_ET = first_feasible_panel(lambda mid: et_nt(mid) <= target, lo, hi, step=1, label='C016:nt_for_ET')
    # n_t for eps_weyl < target (certify lambda_min of Gram)
    lo2, hi2 = 1000, 50_000_000
    nt_for_eps = first_feasible_panel(lambda mid: E_T_at(n_x_ultra, mid, T0)['eps_weyl'] <= target, lo2, hi2, step=1, label='C016:nt_for_eps')

    # Also: can poles/arith alone exceed target at ultra n_x?
    E_spatial = E01 + E_arith
    spatial_ok = E_spatial < target

    # Refine n_x so E_spatial < target/4, then n_t for rest
    nx_need = n_x_ultra
    while True:
        b = E_T_at(nx_need, 10_000_000, T0)
        if b["E01"] + b["E_arith"] < target / 4.0:
            break
        next_nx = int(nx_need * 1.5) + 1
        if next_nx > 50_000_000:
            raise PanelSearchExhausted(
                "C016:nx_need:growth_sequence", n_x_ultra, 50_000_000, 1, nx_need,
            )
        nx_need = next_nx

    # Full trap majorant on [0, T_ultra] for the *actual* C15 ultra assembly
    # (no split): measure M2_full
    print(f"Measuring M2_full on [0,{T_ultra}] (coarse sample) ...", flush=True)
    # Use fewer points for cost; sample a few dirs only for envelope
    sample_dirs = dirs[:d] + dirs[d : d + 2]  # units + a few sums
    max_meas_full = max(max_fpp(b, T_ultra, n=20000) for b in sample_dirs)
    M2_full = 1.25 * max_meas_full
    dt_u = T_ultra / n_t_ultra
    E_W_full_trap = (T_ultra * dt_u**2 / 12.0) * M2_full / math.pi
    # tail beyond T_ultra via R8 if T_ultra >= t_star
    R_ultra = R8(T_ultra) if T_ultra >= t_star else float("inf")
    E_T_full_ultra = E01 + E_arith + E_W_full_trap + R_ultra
    eps_full_ultra = d * 3.0 * E_T_full_ultra

    certified_sign_split = at_ultra_spatial["E_T_split"] < target
    certified_sign_full = E_T_full_ultra < target
    certified_weyl_split = at_ultra_spatial["eps_weyl"] < target

    if certified_sign_full or certified_sign_split:
        verdict = "SIGN_INDICATED_BY_MAJORANT_CONDITIONAL"
    elif E_T_full_ultra < abs(lmin_ultra) * 10:
        verdict = "NEAR_THRESHOLD_SCHEDULE"
    else:
        verdict = "INCONCLUSIVE_FORCES_LARGER_NT_NX"

    R_table = {str(T): R8(float(T)) for T in [120, 150, 200, 250, 400, 800]}

    result = {
        "id": "EXP-C016-ASSEMBLY-MAJORANT-N64",
        "cycle": 16,
        "type": "a_priori_assembly_majorant",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "A priori E_poles+E_arith+E_W_infty majorant at N=64 M=3 "
            "either indicates (under declared majorants) ultra lambda_min sign or forces n_t/n_x schedule"
        ),
        "method": (
            "Exact sinc4 phi; trap (T) poles/arith; W_infty split T0 trap + t^{-8} tail (R8); "
            "M2 envelope 1.25*measured; Weyl eps=d*3*E_T; compare to |lmin_ultra|/2"
        ),
        "result": {
            "geometry": {
                "L_g": L_g,
                "L_F": L_F,
                "h": h,
                "centers": centers,
                "B1": B1,
                "t_star": t_star,
                "d": d,
                "n_x_ultra": n_x_ultra,
                "n_g_ultra": n_g_ultra,
                "T_ultra": T_ultra,
                "n_t_ultra": n_t_ultra,
                "Delta_x_ultra": Delta_x,
            },
            "lmin_ultra": lmin_ultra,
            "target_half_abs_lmin": target,
            "Sigma_Lam": Sigma_Lam,
            "K_tail": K_tail,
            "T0_split": T0,
            "M2_measured_max": max_meas,
            "M2_declared": M2,
            "M2_full_measured_max": max_meas_full,
            "M2_full_declared": M2_full,
            "R8_table": R_table,
            "R_T0": R_T0,
            "E_spatial_ultra": {
                "E_pole": E_pole,
                "E01": E01,
                "E_arith": E_arith,
                "E01_plus_Earith": E_spatial,
                "spatial_below_target": spatial_ok,
            },
            "budget_split_at_ultra_grids": at_ultra_spatial,
            "budget_full_trap_at_ultra": {
                "E_W_full_trap": E_W_full_trap,
                "R_ultra": R_ultra,
                "E_T_full": E_T_full_ultra,
                "eps_weyl": eps_full_ultra,
            },
            "schedules_split_fixed_nx_ultra": schedules,
            "n_t_for_E_T_split_lt_target": nt_for_ET,
            "n_t_for_eps_weyl_lt_target": nt_for_eps,
            "n_x_need_spatial_quarter_target": nx_need,
            "certified_sign_by_split_budget": certified_sign_split,
            "certified_sign_by_full_budget": certified_sign_full,
            "certified_weyl_by_split_budget": certified_weyl_split,
            "verdict": verdict,
            "mangoldt_term_count": len(terms),
        },
        "exactness": (
            "a_priori_trap_declared_M2_envelopes_exact_sinc4_phi_"
            "analytic_t8_tail_float_evaluated"
        ),
        "authority": "None",
        "notes": (
            "Finite assembly budget only. Certifying lambda_min sign is NOT RH. "
            "M2 envelopes are 1.25x measured numerical maxima (declared majorants)."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c016_assembly_majorant_n64_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "lmin_ultra": lmin_ultra,
                "target": target,
                "E01": E01,
                "E_arith": E_arith,
                "E_spatial": E_spatial,
                "E_T_split_ultra": at_ultra_spatial["E_T_split"],
                "eps_weyl_split": at_ultra_spatial["eps_weyl"],
                "E_T_full_ultra": E_T_full_ultra,
                "eps_full_ultra": eps_full_ultra,
                "R_T0": R_T0,
                "M2": M2,
                "M2_full": M2_full,
                "nt_for_ET": nt_for_ET,
                "nt_for_eps": nt_for_eps,
                "nx_need": nx_need,
                "Sigma_Lam": Sigma_Lam,
                "t_star": t_star,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
