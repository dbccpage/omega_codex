#!/usr/bin/env python3
"""
Cycle 14: Recipe A float probe at N=64, M=3 (dim 4), exact sinc^4 phi.

AuthorityEffect: None
Exactness: float64; not interval-certified. Does NOT certify continuum RH.

QA-10: sign(lambda_min) + zero-side residual + coarse/fine grid sensitivity.
Obstruction only if lambda_min<0, residual << |lambda_min|, and grid-stable sign.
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
sys.path.insert(0, str(ROOT / "experiments"))
sys.path.insert(0, str(ROOT / "src"))

import exp_c001_finite_wn as c001  # noqa: E402
from exp_c011_recipe_a_n32 import RecipeAExactPhi  # noqa: E402


def main() -> None:
    N, M = 64, 3
    print(f"Recipe A N={N} M={M} exact sinc4 phi ...", flush=True)

    # Fine (match C11 primary; slightly denser n_t for larger L_g)
    model = RecipeAExactPhi(N=N, M=M, n_g=2501, T_arch=500.0, n_t=6000)
    print(
        f"L_g={model.L_g:.6f} L_F={model.L_F:.6f} h={model.h:.6f} dim={model.dim}",
        flush=True,
    )
    print("Assembling G (fine)...", flush=True)
    G, We, meta = model.assemble_G()
    evals = sorted(c001.symmetric_eigenvalues(G))
    min_ev = evals[0]
    sign = (
        "negative"
        if min_ev < -1e-9
        else ("positive" if min_ev > 1e-9 else "near_zero")
    )
    A = np.array(G, dtype=float)
    w, v = np.linalg.eigh(A)
    bmin = v[:, int(np.argmin(w))]
    if bmin[np.argmax(np.abs(bmin))] < 0:
        bmin = -bmin

    print("Zero-side checks (K=50)...", flush=True)
    z_e0 = model.zero_side([1.0] + [0.0] * (model.dim - 1), K=50)
    z_min = model.zero_side(bmin.tolist(), K=50)
    z_ones = model.zero_side([1.0] * model.dim, K=50)

    print("Assembling G (coarse)...", flush=True)
    model_c = RecipeAExactPhi(N=N, M=M, n_g=1201, T_arch=300.0, n_t=2500)
    G_c, We_c, _ = model_c.assemble_G()
    evals_c = sorted(c001.symmetric_eigenvalues(G_c))
    min_c = evals_c[0]
    sign_c = (
        "negative"
        if min_c < -1e-9
        else ("positive" if min_c > 1e-9 else "near_zero")
    )
    delta_G = float(np.max(np.abs(np.array(G) - np.array(G_c))))
    residual_floor = max(
        abs(z_e0["residual"]), abs(z_min["residual"]), abs(z_ones["residual"])
    )
    res_ratio = abs(z_min["residual"]) / max(abs(min_ev), 1e-30)
    sign_stable = sign == sign_c
    obstruction = (
        min_ev < -1e-9
        and abs(z_min["residual"]) < 0.1 * abs(min_ev)
        and sign_stable
        and sign == "negative"
    )
    # Residual-floor noise flag (C13 gate pattern)
    residual_floor_noise = (
        abs(min_ev) <= residual_floor
        or res_ratio >= 0.5
        or (not sign_stable)
    )

    result = {
        "id": "EXP-C014-RECIPE-A-W64-M3",
        "cycle": 14,
        "type": "finite_W_N",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "Recipe A W_64 Gram (M=3 dim=4, exact sinc4 phi) "
            "experimental sign(lambda_min) with residual floor + grid stability"
        ),
        "method": (
            "Recipe A L_g=log(64)/2; B-spline M=3; hatg product poles; "
            "arith n<=64; W_infty via exact 2h cos(tc) sinc^4 phi * Psi trap"
        ),
        "result": {
            "meta": meta,
            "G": G,
            "eigenvalues": evals,
            "min_eigenvalue": min_ev,
            "sign": sign,
            "min_eigenvector": bmin.tolist(),
            "W_unit_vectors": We,
            "zero_side_e0": z_e0,
            "zero_side_min_eigen": z_min,
            "zero_side_all_ones": z_ones,
            "residual_floor": residual_floor,
            "residual_over_abs_lmin": res_ratio,
            "grid_sensitivity": {
                "coarse_n_g": 1201,
                "coarse_T_arch": 300.0,
                "coarse_n_t": 2500,
                "coarse_min_eigenvalue": min_c,
                "coarse_sign": sign_c,
                "coarse_eigenvalues": evals_c,
                "max_abs_G_diff": delta_G,
                "min_eigen_fine_minus_coarse": min_ev - min_c,
                "sign_stable": sign_stable,
            },
            "scale_ladder_mins": {
                "N5": 0.00014703455284389066,
                "N16": 7.314768680464152e-08,
                "N32_M3": 2.500817697502834e-07,
                "N32_M5_ultra": 9.28841537402257e-09,
            },
            "finite_obstruction_candidate": bool(obstruction),
            "residual_floor_noise_flag": bool(residual_floor_noise),
            "recipe_A_compliance": {
                "L_g_equals_half_log_N": abs(model.L_g - 0.5 * math.log(N)) < 1e-14,
                "arith_cutoff_N": N,
                "hatF_via_hatg_product": True,
                "phi_exact_sinc4": True,
                "dim_ge_4": model.dim >= 4,
            },
        },
        "exactness": "float64_exact_sinc4_phi_trap_poles_arith_no_interval_cert",
        "authority": "None",
        "notes": (
            "Finite W_64 probe only. Positive lambda_min is NOT RH. "
            "Obstruction only if neg + residual << |lmin| + grid-stable."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c014_recipe_a_n64_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "min_eigenvalue": min_ev,
                "sign": sign,
                "evals": evals,
                "W_units": We,
                "zero_e0": z_e0,
                "zero_min": z_min,
                "zero_ones": z_ones,
                "coarse_min": min_c,
                "coarse_sign": sign_c,
                "delta_G": delta_G,
                "res_ratio": res_ratio,
                "residual_floor": residual_floor,
                "sign_stable": sign_stable,
                "obstruction": obstruction,
                "residual_floor_noise": residual_floor_noise,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
