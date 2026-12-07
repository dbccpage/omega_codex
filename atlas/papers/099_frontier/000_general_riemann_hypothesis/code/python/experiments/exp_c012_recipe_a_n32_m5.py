#!/usr/bin/env python3
"""
Cycle 12: Recipe A denser basis at N=32, M=5 (dim 6), exact sinc^4 phi.

AuthorityEffect: None
Exactness: float64; not interval-certified. Does NOT certify continuum RH.

QA-09: compare sign(lambda_min) and zero-side residual floor vs Cycle-11 M=3.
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
    N, M = 32, 5
    print(f"Recipe A N={N} M={M} (dim={M+1}) exact sinc4 phi ...", flush=True)

    model = RecipeAExactPhi(N=N, M=M, n_g=2501, T_arch=500.0, n_t=5000)
    print(
        f"L_g={model.L_g:.6f} L_F={model.L_F:.6f} h={model.h:.6f} dim={model.dim}",
        flush=True,
    )
    print(f"centers={model.centers}", flush=True)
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
    # G sizes match; compare max entrywise abs diff
    delta_G = float(np.max(np.abs(np.array(G) - np.array(G_c))))
    residual_floor = max(
        abs(z_e0["residual"]), abs(z_min["residual"]), abs(z_ones["residual"])
    )
    obstruction = (min_ev < -1e-9) and (abs(z_min["residual"]) < 0.1 * abs(min_ev))

    # Cycle-11 M=3 reference
    c11_min = 2.50e-7
    c11_min_residual = -4.8e-8

    result = {
        "id": "EXP-C012-RECIPE-A-W32-M5",
        "cycle": 12,
        "type": "finite_W_N",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "Recipe A W_32 denser Gram (M=5, dim=6, exact sinc4 phi) "
            "experimental sign(lambda_min) vs Cycle-11 M=3"
        ),
        "method": (
            "Recipe A L_g=log(32)/2; even cubic B-spline M=5; hatg product poles; "
            "arith n<=32; W_infty via exact 2h cos(tc) sinc^4 phi * Psi trap"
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
            "grid_sensitivity": {
                "coarse_n_g": 1201,
                "coarse_T_arch": 300.0,
                "coarse_n_t": 2500,
                "coarse_min_eigenvalue": min_c,
                "coarse_eigenvalues": evals_c,
                "max_abs_G_diff": delta_G,
                "min_eigen_fine_minus_coarse": min_ev - min_c,
            },
            "compare_cycle11_M3": {
                "M": 3,
                "dim": 4,
                "min_eigenvalue": c11_min,
                "min_eigen_residual": c11_min_residual,
                "min_M5_over_M3": min_ev / c11_min if c11_min != 0 else None,
            },
            "finite_obstruction_candidate": bool(obstruction),
            "recipe_A_compliance": {
                "L_g_equals_half_log_N": abs(model.L_g - 0.5 * math.log(N)) < 1e-14,
                "arith_cutoff_N": N,
                "hatF_via_hatg_product": True,
                "phi_exact_sinc4": True,
                "dim_ge_6": model.dim >= 6,
                "M_ge_5": M >= 5,
            },
        },
        "exactness": "float64_exact_sinc4_phi_trap_poles_arith_no_interval_cert",
        "authority": "None",
        "notes": (
            "Finite W_32 denser-basis probe only. Positive lambda_min is NOT RH. "
            "Obstruction only if negative with residual << |lambda_min|."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c012_recipe_a_n32_m5_result.json"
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
                "delta_G": delta_G,
                "obstruction": obstruction,
                "residual_floor": residual_floor,
                "c11_compare_ratio": min_ev / c11_min if c11_min else None,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
