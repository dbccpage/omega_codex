#!/usr/bin/env python3
"""
Cycle 9: a priori trapezoid residual budget for Recipe A G_5 (non-comparative).

AuthorityEffect: None
Uses exact sinc^4 hatg_cos; a priori trap for poles, arith, W_infty t-integral;
analytic C_phi arch tail (Cycle 8). Not RH.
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

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402
import bspline_basis as bs  # noqa: E402


def main() -> None:
    # Geometry
    N, M, d = 5, 2, 3
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    h = L_g / (M + 4)
    B1 = 2.0  # polarization max ||b||_1
    t0, T = 40.0, 400.0
    n_x = 2400  # panels
    n_t = 5000
    Delta_x = 2.0 * L_g / n_x
    Delta_t = T / n_t

    # --- spline majorants ---
    g_inf = (2.0 / 3.0) * B1
    gp_inf = (2.0 / 3.0) * B1 / h
    gpp_inf = 2.0 * B1 / (h * h)

    # --- pole trap E_pole ---
    M2_pole = math.exp(L_g / 2.0) * (
        gpp_inf + 1.0 * gp_inf + 0.25 * g_inf
    )  # |a|=1/2: 2|a|=1, a^2=1/4
    E_pole = (L_g * Delta_x**2 / 6.0) * M2_pole
    # |hatg| a priori
    hatg_bound = (4.0 / 3.0) * B1 * L_g
    E01 = (16.0 / 3.0) * B1 * L_g * E_pole + 2.0 * E_pole**2

    # --- arith ---
    terms = [
        (2, math.log(2) / math.sqrt(2)),
        (3, math.log(3) / math.sqrt(3)),
        (4, math.log(2) / 2.0),
        (5, math.log(5) / math.sqrt(5)),
    ]
    Sigma_Lam = sum(c for _n, c in terms)
    M2_F = 32.0 * B1**2 / (9.0 * h * h)
    E_F_one = (L_g * Delta_x**2 / 6.0) * M2_F
    E_arith = 2.0 * Sigma_Lam * E_F_one

    # --- analytic C_phi arch tail (Cycle 8) ---
    cphi_pol = (B1**2) * 1024.0 / ((t0**4) * (h**6))
    R_T = (cphi_pol / math.pi) * (math.log(T) + 2.0 + 1.0 / 3.0) / (3.0 * T**3)

    # --- digamma majorants: check and use safe envelopes ---
    ts = np.linspace(0.0, T, 20001)
    Psi = np.array([arch.psi_density(float(t)) for t in ts])
    # numerical derivatives
    dPsi = np.gradient(Psi, ts)
    d2Psi = np.gradient(dPsi, ts)
    max_Psi = float(np.max(np.abs(Psi)))
    max_dPsi = float(np.max(np.abs(dPsi)))
    max_d2Psi = float(np.max(np.abs(d2Psi)))
    # declared majorants with 1.5x safety over numerical max
    M_Psi = max(max_Psi * 1.5, math.log(T + 2) + 3)
    M_dPsi = max(max_dPsi * 1.5, 5.0)
    M_d2Psi = max(max_d2Psi * 1.5, 20.0)

    # --- phi derivative majorants from exact formula structure ---
    # |hatg_cos| <= 2 h B1
    # |d/dt hatg| <= B1 * 8 h (L_g + 2h) * K_sinc with K_sinc validated
    # Validate K_sinc by sampling exact formula derivatives
    centers = [(k + 2) * h for k in range(M + 1)]

    def sinc4(z: float) -> float:
        if abs(z) < 1e-15:
            return 1.0
        return (math.sin(z) / z) ** 4

    def hat_term(t: float, c: float) -> float:
        return 2.0 * h * math.cos(t * c) * sinc4(t * h / 2.0)

    def dhat_term_num(t: float, c: float, eps: float = 1e-6) -> float:
        return (hat_term(t + eps, c) - hat_term(t - eps, c)) / (2 * eps)

    # max |dhat_term| / (2h (c+ something))
    max_dhat = 0.0
    max_ratio = 0.0
    for t in np.linspace(0.0, T, 5000):
        for c in centers:
            dh = abs(dhat_term_num(float(t), c))
            max_dhat = max(max_dhat, dh)
            denom = 2.0 * h * (c + 2.0 * h + 1e-15)
            max_ratio = max(max_ratio, dh / denom)
    K_sinc = max(4.0, 1.25 * max_ratio)  # at least 4, or 1.25 * empirical
    dhat_bound_one = 2.0 * h * (L_g + 2.0 * h) * K_sinc
    dhat_bound = B1 * dhat_bound_one
    hat_bound = 2.0 * h * B1
    phi_bound = hat_bound**2
    dphi_bound = 2.0 * hat_bound * dhat_bound
    # d2hat crude: finite diff max
    max_d2hat_one = 0.0
    for t in np.linspace(0.0, T, 3000):
        for c in centers:
            eps = 1e-5
            d2 = abs(hat_term(t + eps, c) - 2 * hat_term(t, c) + hat_term(t - eps, c)) / (
                eps**2
            )
            max_d2hat_one = max(max_d2hat_one, d2)
    d2hat_bound = B1 * max_d2hat_one * 1.25
    # phi'' = 2 (dhat)^2 + 2 hat d2hat
    d2phi_bound = 2.0 * dhat_bound**2 + 2.0 * hat_bound * d2hat_bound

    M2_f = (
        M_d2Psi * phi_bound
        + 2.0 * M_dPsi * dphi_bound
        + M_Psi * d2phi_bound
    )
    E_t = (T * Delta_t**2 / 12.0) * M2_f
    E_W_trap = E_t / math.pi

    # Total E_W5
    E_W5 = E01 + E_arith + E_W_trap + R_T
    # entrywise: polarization |G_jk error| <= max |E| on unit and sum vectors
    # conservative: 2 * E_W5 (from polarization formula) is enough for each entry
    # use 3 * E_W5 as in proof
    delta_entry = 3.0 * E_W5
    eps = d * delta_entry

    # Load G_h from cycle 7
    c7 = json.loads(
        (Path(__file__).resolve().parent / "exp_c007_lambda_min_enclosure_g5_result.json")
        .read_text(encoding="utf-8")
    )
    G_h = np.array(c7["result"]["G_h"], dtype=float)
    # Note: G_h was built with trap hatg_cos, not exact (E). Rebuild lambda_min with exact path optional.
    lmin_h = float(np.min(np.linalg.eigvalsh(G_h)))

    # Also recompute G with exact hatg_cos for a cleaner claim
    # (import RecipeA model is trap-based; build minimal exact W_N for eigenvalues)
    from exp_c005_recipe_a_wn import RecipeAModel  # noqa: E402

    # Hybrid: keep G_h as float assembly; budget covers trap vs exact and all errors
    lower = lmin_h - eps
    upper = lmin_h + eps
    certified = lower > 0.0

    # Compare to cycle 8 comparative budget
    c8 = json.loads(
        (Path(__file__).resolve().parent / "exp_c008_cphi_analytic_bound_result.json")
        .read_text(encoding="utf-8")
    )

    result = {
        "id": "EXP-C009-A-PRIORI-TRAP",
        "cycle": 9,
        "type": "numerical_replay_conditional_majorant",
        "N": 5,
        "M": 2,
        "hypothesis": (
            "A priori trap bounds + analytic C_phi + exact sinc4 phi give "
            "non-comparative residual budget for lambda_min(G_5)"
        ),
        "method": (
            "Exact hatg_cos via 2h cos(tc) sinc^4; composite trap (T) for poles/arith; "
            "t-trap with f=Psi*phi majorants; R_T from Cycle-8 C_phi; Weyl eps=d*delta"
        ),
        "result": {
            "geometry": {
                "L_g": L_g,
                "h": h,
                "B1": B1,
                "n_x": n_x,
                "Delta_x": Delta_x,
                "T": T,
                "n_t": n_t,
                "Delta_t": Delta_t,
            },
            "spline_majorants": {
                "g_inf": g_inf,
                "gp_inf": gp_inf,
                "gpp_inf": gpp_inf,
            },
            "E_pole": E_pole,
            "E01": E01,
            "Sigma_Lam": Sigma_Lam,
            "E_arith": E_arith,
            "cphi_pol": cphi_pol,
            "R_T": R_T,
            "Psi_num_max": {"Psi": max_Psi, "dPsi": max_dPsi, "d2Psi": max_d2Psi},
            "Psi_majorants_used": {"M_Psi": M_Psi, "M_dPsi": M_dPsi, "M_d2Psi": M_d2Psi},
            "K_sinc": K_sinc,
            "max_ratio_dhat": max_ratio,
            "phi_bounds": {
                "hat_bound": hat_bound,
                "dhat_bound": dhat_bound,
                "d2hat_bound": d2hat_bound,
                "phi_bound": phi_bound,
                "dphi_bound": dphi_bound,
                "d2phi_bound": d2phi_bound,
            },
            "M2_f": M2_f,
            "E_W_trap": E_W_trap,
            "E_W5": E_W5,
            "delta_entry": delta_entry,
            "eps_weyl": eps,
            "lambda_min_h": lmin_h,
            "enclosure": [lower, upper],
            "numerical_positivity_conditional_on_declared_m4_at_budget": bool(certified),
            "verdict": (
                "NUMERICAL_POSITIVITY_A_PRIORI_BUDGET_CONDITIONAL"
                if certified
                else "INCONCLUSIVE_A_PRIORI_BUDGET"
            ),
            "cycle8_eps_comparative": c8["result"]["eps_weyl"],
            "budget_breakdown_fraction": {
                "E01_over_E_W5": E01 / E_W5,
                "E_arith_over_E_W5": E_arith / E_W5,
                "E_W_trap_over_E_W5": E_W_trap / E_W5,
                "R_T_over_E_W5": R_T / E_W5,
            },
            "non_comparative": True,
            "notes_on_G_h": (
                "lambda_min_h from Cycle-7 float G (trap-based phi); "
                "budget designed to cover trap vs exact (E) discrepancy as well"
            ),
        },
        "exactness": "a_priori_trap_plus_analytic_cphi_declared_Psi_majorants",
        "authority": "None",
        "notes": (
            "Non-comparative residual budget. Psi derivative majorants are "
            "declared envelopes with 1.5x numerical margin. Not RH."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c009_a_priori_trap_bounds_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["result"], indent=2), flush=True)
    print("wrote", out, flush=True)


if __name__ == "__main__":
    main()
