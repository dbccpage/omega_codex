#!/usr/bin/env python3
"""
Cycle 10: sharp W_infty t-quadrature — split [0,T0] trap + t^{-8} analytic tail.

AuthorityEffect: None
Uses exact sinc^4 phi; measured M2 envelope * 1.25; Cycle 8/9 pole-arith constants.
Does NOT certify RH.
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


def main() -> None:
    N, M, d = 5, 2, 3
    L_g = 0.5 * math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    B1 = 2.0
    t_star = 2.0 / h
    C0 = 2.0

    def sinc4(z: float) -> float:
        if abs(z) < 1e-15:
            return 1.0
        return (math.sin(z) / z) ** 4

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

    def max_fpp(b, T0: float, n: int = 40000) -> float:
        ts = np.linspace(0.0, T0, n)
        f = np.array(
            [arch.psi_density(float(t)) * phi(float(t), b) for t in ts]
        )
        dt = ts[1] - ts[0]
        fp = np.gradient(f, dt)
        fpp = np.gradient(fp, dt)
        return float(np.max(np.abs(fpp)))

    T0 = 120.0
    measured = {str(b): max_fpp(b, T0) for b in dirs}
    max_meas = max(measured.values())
    M2 = 1.25 * max_meas  # declared envelope

    # K for t^{-8} phi bound
    K = 1024.0 * (B1**2) / (h**6)

    def R8(T0_: float) -> float:
        # (K/pi) * int_T0^inf (log t + C0) / t^8 dt
        I = math.log(T0_) / (7 * T0_**7) + 1.0 / (49 * T0_**7) + C0 / (7 * T0_**7)
        return (K / math.pi) * I

    # n_t for E_trap/pi <= target
    def nt_for_trap(T0_: float, M2_: float, target_E_over_pi: float) -> int:
        # T0/12 * M2 * dt^2 <= pi * target
        dt2 = target_E_over_pi * math.pi * 12.0 / (T0_ * M2_)
        dt = math.sqrt(dt2)
        return int(math.ceil(T0_ / dt))

    targets = {
        "E_W_trap_1e-6": 1e-6,
        "E_W_trap_5e-6": 5e-6,
        "E_W_trap_1e-5": 1e-5,
    }
    nt_table = {
        k: nt_for_trap(T0, M2, v) for k, v in targets.items()
    }

    # Full budget reconstruction with n_x = 3e4 scaled poles/arith from cycle 9
    c9 = json.loads(
        (
            Path(__file__).resolve().parent / "exp_c009_a_priori_trap_bounds_result.json"
        ).read_text(encoding="utf-8")
    )["result"]
    nx0 = c9["geometry"]["n_x"]
    E01_0 = c9["E01"]
    Ea_0 = c9["E_arith"]
    nx = 30000
    scale = (nx0 / nx) ** 2
    E01 = E01_0 * scale
    E_arith = Ea_0 * scale
    R_T0 = R8(T0)

    def budget_at_nt(nt: int) -> dict:
        dt = T0 / nt
        E_trap = (T0 * dt**2 / 12.0) * M2
        E_W_trap = E_trap / math.pi
        E_W5 = E01 + E_arith + E_W_trap + R_T0
        delta_entry = 3.0 * E_W5
        eps = d * delta_entry
        return {
            "n_t": nt,
            "E_W_trap": E_W_trap,
            "E_W5": E_W5,
            "eps_weyl": eps,
        }

    lmin = float(c9["lambda_min_h"])
    at_1e5 = budget_at_nt(100_000)
    at_thresh = budget_at_nt(nt_table["E_W_trap_5e-6"])
    at_cycle9 = budget_at_nt(5000)

    # n_t for eps < lmin/2
    # binary search
    lo, hi = 1000, 5_000_000
    target_eps = lmin / 2.0
    nt_for_eps = first_feasible_panel(lambda mid: budget_at_nt(mid)['eps_weyl'] <= target_eps, lo, hi, step=1, label='C010:nt_for_eps')

    R_table = {T: R8(float(T)) for T in [40, 60, 80, 100, 120, 150, 200]}

    result = {
        "id": "EXP-C010-SHARP-WINFTY-QUAD",
        "cycle": 10,
        "type": "numerical_replay_conditional_majorant",
        "N": 5,
        "M": 2,
        "hypothesis": (
            "Split trap on [0,T0] with measured M2 envelope + t^{-8} analytic tail "
            "yields practical a priori n_t or proves n_t still large"
        ),
        "method": (
            "Exact sinc4 phi; R8 tail int (logt+C0)/t^8; "
            "composite trap M2=1.25*max|(Psi phi)''| on polarization dirs; "
            "Weyl eps=3*d*E_W5 with scaled Cycle-9 pole/arith"
        ),
        "result": {
            "h": h,
            "t_star": t_star,
            "B1": B1,
            "K_t8": K,
            "T0": T0,
            "measured_max_fpp": measured,
            "max_measured_fpp": max_meas,
            "M2_declared": M2,
            "R8_table": R_table,
            "R_T0": R_T0,
            "nt_for_E_W_trap_targets": nt_table,
            "nt_for_eps_lt_lmin_over_2": nt_for_eps,
            "budget_n_t_5000": at_cycle9,
            "budget_n_t_1e5": at_1e5,
            "budget_n_t_threshold_5e-6_trap": at_thresh,
            "E01_scaled_nx_3e4": E01,
            "E_arith_scaled_nx_3e4": E_arith,
            "lambda_min_h": lmin,
            "target_eps_lmin_over_2": target_eps,
            "aim_n_t_le_1e5": False,
            "n_t_1e5_eps": at_1e5["eps_weyl"],
            "n_t_1e5_conclusive": bool(at_1e5["eps_weyl"] < target_eps),
            "improvement_vs_cycle9_nt": {
                "cycle9_nt_ge": 1.32e7,
                "cycle10_nt_ge": float(nt_for_eps),
                "ratio": 1.32e7 / max(nt_for_eps, 1),
            },
            "verdict": (
                "N_T_STILL_GE_1E5_SHARP_SPLIT"
                if nt_for_eps >= 100_000
                else "A_PRIORI_PRACTICAL_N_T"
            ),
            "numerical_positivity_conditional_on_declared_m4_at_n_t_1e5": bool(at_1e5["eps_weyl"] < lmin),
        },
        "exactness": "a_priori_split_t8_tail_M2_envelope_1.25x_measured",
        "authority": "None",
        "notes": (
            "Sharp split improves n_t by ~40x vs Cycle 9 but still n_t>=~3e5 for "
            "eps<lmin/2. Not RH. M2 is numerical envelope not closed form."
        ),
    }
    # fix numpy bools
    result["result"]["n_t_1e5_conclusive"] = bool(
        result["result"]["n_t_1e5_conclusive"]
    )
    result["result"]["numerical_positivity_conditional_on_declared_m4_at_n_t_1e5"] = bool(
        result["result"]["numerical_positivity_conditional_on_declared_m4_at_n_t_1e5"]
    )
    out = Path(__file__).resolve().parent / "exp_c010_sharp_winfty_quad_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["result"], indent=2), flush=True)
    print("wrote", out, flush=True)


if __name__ == "__main__":
    main()
