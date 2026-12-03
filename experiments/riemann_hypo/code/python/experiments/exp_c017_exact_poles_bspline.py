#!/usr/bin/env python3
"""
Cycle 17: exact hatg(0), hatg(1) for even cubic B-spline Recipe A basis.

AuthorityEffect: None
Kills E_01 spatial trap in assembly majorant (E_01 ≡ 0 when poles use closed form).
Does NOT certify continuum RH.

Formula (a = s - 1/2):
  hat psi_k(s) = 2 h cosh(a c_k) * sinhc(a h / 2)^4
  sinhc(z) = sinh(z)/z (1 at 0)

Even g => hatg(0) = hatg(1) = sum b_k * 2 h cosh(c_k/2) * sinhc(h/4)^4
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
import exp_c001_finite_wn as c001  # noqa: E402


def sinhc(z: float) -> float:
    if abs(z) < 1e-14:
        return 1.0
    return math.sinh(z) / z


def sinhc4(z: float) -> float:
    s = sinhc(z)
    return s * s * s * s


def hat_psi_exact(s: float, c: float, h: float) -> float:
    """Exact hat psi for one even cubic B-spline lobe-pair (full margin)."""
    a = s - 0.5
    return 2.0 * h * math.cosh(a * c) * sinhc4(a * h / 2.0)


def hatg_exact(s: float, b: Sequence[float], centers: Sequence[float], h: float) -> float:
    return sum(bk * hat_psi_exact(s, c, h) for bk, c in zip(b, centers))


def hatg_trap(
    s: float,
    b: Sequence[float],
    basis: bs.EvenCubicBSplineBasis,
    n_x: int = 20001,
) -> float:
    a = s - 0.5
    xs = np.linspace(-basis.L, basis.L, n_x)
    g = np.array([basis.eval_g(b, float(x)) for x in xs], dtype=float)
    return float(np.trapezoid(g * np.exp(a * xs), xs))


def main() -> None:
    # --- N=64 M=3 geometry ---
    N, M, d = 64, 3, 4
    L_g = 0.5 * math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    basis = bs.EvenCubicBSplineBasis(L=L_g, M=M)
    B1 = 2.0
    tau = 6.409609875152896e-08  # |lmin_ultra|/2 from C15/C16
    lmin_ultra = -1.281921975030579e-07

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

    # Verify exact vs high-res trap
    max_rel_0 = 0.0
    max_rel_1 = 0.0
    max_abs_diff_0 = 0.0
    max_abs_diff_1 = 0.0
    max_abs_01_diff = 0.0  # |hatg(0)-hatg(1)| exact
    samples = []
    for b in dirs:
        e0 = hatg_exact(0.0, b, centers, h)
        e1 = hatg_exact(1.0, b, centers, h)
        t0 = hatg_trap(0.0, b, basis, n_x=50001)
        t1 = hatg_trap(1.0, b, basis, n_x=50001)
        d0 = abs(e0 - t0)
        d1 = abs(e1 - t1)
        max_abs_diff_0 = max(max_abs_diff_0, d0)
        max_abs_diff_1 = max(max_abs_diff_1, d1)
        max_rel_0 = max(max_rel_0, d0 / max(abs(e0), 1e-30))
        max_rel_1 = max(max_rel_1, d1 / max(abs(e1), 1e-30))
        max_abs_01_diff = max(max_abs_01_diff, abs(e0 - e1))
        samples.append(
            {
                "b": b,
                "hatg0_exact": e0,
                "hatg1_exact": e1,
                "hatg0_trap": t0,
                "hatg1_trap": t1,
                "poles_exact": 2.0 * e0 * e1,
            }
        )

    formula_ok = max_rel_0 < 1e-10 and max_rel_1 < 1e-10 and max_abs_01_diff < 1e-14

    # Closed-form factor for a=±1/2:
    # hatg(0)=hatg(1)= sinhc(h/4)^4 * sum b_k * 2 h cosh(c_k/2)
    factor = sinhc4(h / 4.0)
    # Check unit vectors
    unit_check = []
    for j, c in enumerate(centers):
        pred = 2.0 * h * math.cosh(c / 2.0) * factor
        got = hatg_exact(0.0, [1.0 if i == j else 0.0 for i in range(M + 1)], centers, h)
        unit_check.append({"k": j, "pred": pred, "got": got, "absdiff": abs(pred - got)})

    # --- Update MAJ-N64 schedule with E01=0 ---
    # Reuse C16 spatial arith majorant only
    Sigma_Lam = 13.335482937820126  # from C16
    M2_F = 32.0 * B1**2 / (9.0 * h * h)
    M2_decl = 91.67996534093456  # C16 W_infty M2
    T0 = 150.0
    C0 = 2.0
    K_tail = 1024.0 * (B1**2) / (h**6)

    def R8(T0_: float) -> float:
        I = math.log(T0_) / (7 * T0_**7) + 1.0 / (49 * T0_**7) + C0 / (7 * T0_**7)
        return (K_tail / math.pi) * I

    R_T0 = R8(T0)

    def E_arith(nx: int) -> float:
        Dx = 2.0 * L_g / nx
        EF1 = (L_g * Dx**2 / 6.0) * M2_F
        return 2.0 * Sigma_Lam * EF1

    def E_W_trap(nt: int) -> float:
        dt = T0 / nt
        return (T0 * dt**2 / 12.0) * M2_decl / math.pi

    def E_T(nx: int, nt: int) -> float:
        return 0.0 + E_arith(nx) + E_W_trap(nt) + R_T0  # E01=0

    # C16 ultra n_x
    nx_ultra = 5000
    nt_ultra = 12000
    ET_ultra_E01_zero = E_T(nx_ultra, nt_ultra)
    Ea_ultra = E_arith(nx_ultra)

    # n_x for E_arith <= tau/2
    lo, hi = 100, 10**9
    nx_for_Ea = first_feasible_panel(lambda mid: E_arith(mid) <= tau / 2.0, lo, hi, step=1, label='C017:nx_for_Ea')

    # n_t for E_W + R <= tau/2
    need = tau / 2.0 - R_T0
    if need <= 0:
        raise PanelSearchInfeasible(
            "C017:nt_for_EW: INFEASIBLE: fixed tail exhausts the error target"
        )
    else:
        dt2 = need * math.pi * 12.0 / (T0 * M2_decl)
        nt_for_EW = int(math.ceil(T0 / math.sqrt(dt2)))

    # Compare C16 (with E01) vs new
    # C16: nx for Esp <= tau/2 was ~1.18e6; nt ~1.63e7
    c16_nx = 1180035
    c16_nt = 16294306

    # Weyl: eps = d * 3 * E_T <= tau => E_T <= tau/(3d)
    E_need_weyl = tau / (3.0 * d)
    lo, hi = 100, 10**9
    nx_weyl = first_feasible_panel(lambda mid: E_arith(mid) <= E_need_weyl / 2.0, lo, hi, step=1, label='C017:nx_weyl')
    needw = E_need_weyl / 2.0 - R_T0
    if needw <= 0:
        raise PanelSearchInfeasible(
            "C017:nt_weyl: INFEASIBLE: fixed tail exhausts the error target"
        )
    nt_weyl = int(math.ceil(T0 / math.sqrt(needw * math.pi * 12.0 / (T0 * M2_decl))))

    # Optional: exact F for cubic B-splines is possible but out of this cycle's required success
    # Report E_arith still bottleneck

    result = {
        "id": "EXP-C017-EXACT-POLES-BSPLINE",
        "cycle": 17,
        "type": "exact_formula",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "Closed-form hatg(0)=hatg(1) via 2h cosh(c/2) sinhc(h/4)^4 kills E_01; "
            "update MAJ-N64 schedule"
        ),
        "method": (
            "Analytic continuation of FT(B_3)=sinc^4 to cosh/sinhc; "
            "even extension => 2h cosh(a c) sinhc(a h/2)^4; verify vs trap 5e4 panels"
        ),
        "result": {
            "formula": {
                "hat_psi_s": "2*h*cosh((s-1/2)*c)*sinhc((s-1/2)*h/2)^4",
                "hatg_0_eq_hatg_1": True,
                "sinhc": "sinh(z)/z",
                "poles": "2*hatg(0)*hatg(1) = 2*hatg(0)^2 for even g",
            },
            "geometry": {
                "L_g": L_g,
                "h": h,
                "centers": centers,
                "sinhc4_h_over_4": factor,
            },
            "verification": {
                "max_abs_diff_hatg0_vs_trap": max_abs_diff_0,
                "max_abs_diff_hatg1_vs_trap": max_abs_diff_1,
                "max_rel_diff_hatg0": max_rel_0,
                "max_rel_diff_hatg1": max_rel_1,
                "max_abs_hatg0_minus_hatg1_exact": max_abs_01_diff,
                "formula_ok_rel_lt_1e-10": formula_ok,
                "n_x_trap": 50001,
                "unit_check": unit_check,
                "sample_count": len(samples),
            },
            "E01_killed": True,
            "schedule_update_vs_tau": {
                "tau": tau,
                "lmin_ultra": lmin_ultra,
                "E_arith_at_nx_ultra_5000": Ea_ultra,
                "E_T_at_ultra_with_E01_zero": ET_ultra_E01_zero,
                "nx_for_E_arith_le_tau_over_2": nx_for_Ea,
                "nt_for_EW_le_tau_over_2": nt_for_EW,
                "nx_for_weyl_eps_le_tau": nx_weyl,
                "nt_for_weyl_eps_le_tau": nt_weyl,
                "c16_nx_with_E01": c16_nx,
                "c16_nt_with_E01": c16_nt,
                "nx_reduction_factor": c16_nx / nx_for_Ea if nx_for_Ea else None,
                "still_E_arith_dominates_at_ultra": Ea_ultra > tau,
                "ultra_still_inconclusive": ET_ultra_E01_zero > tau,
            },
            "samples_head": samples[:3],
        },
        "exactness": "closed_form_sinhc4_analytic_continuation_float_verified",
        "authority": "None",
        "notes": (
            "Exact poles kill E_01 only. E_arith and E_W still force large grids at N=64. Not RH."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c017_exact_poles_bspline_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "formula_ok": formula_ok,
                "max_rel_0": max_rel_0,
                "max_rel_1": max_rel_1,
                "max_abs_01_diff": max_abs_01_diff,
                "factor_sinhc4": factor,
                "Ea_ultra": Ea_ultra,
                "ET_ultra_E01_0": ET_ultra_E01_zero,
                "nx_for_Ea": nx_for_Ea,
                "nt_for_EW": nt_for_EW,
                "nx_weyl": nx_weyl,
                "nt_weyl": nt_weyl,
                "c16_nx": c16_nx,
                "nx_reduction": c16_nx / nx_for_Ea,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
