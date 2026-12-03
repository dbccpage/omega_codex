#!/usr/bin/env python3
"""
Cycle 15: Resolve Recipe A G_64^{M=3} float lambda_min sign with finer grids.

AuthorityEffect: None
Exactness: float64; not interval-certified. Does NOT certify continuum RH.

QA-10b: C13 protocol — n_g>=5001, T_arch>=800, n_t>=12000; K>=100 zeros.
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
import sys
from pathlib import Path
from typing import List, Sequence

import numpy as np
from mpmath import zetazero

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
sys.path.insert(0, str(ROOT / "src"))

import exp_c001_finite_wn as c001  # noqa: E402
from exp_c011_recipe_a_n32 import RecipeAExactPhi  # noqa: E402


def first_gammas(K: int) -> List[float]:
    out: List[float] = []
    for n in range(1, K + 1):
        out.append(float(zetazero(n).imag))
    return out


def zero_side_ext(
    model: RecipeAExactPhi, b: Sequence[float], gammas: Sequence[float]
) -> dict:
    Tval = model.W_N(b)["T"]
    phis = [model.hatg_cos_exact(b, float(g)) ** 2 for g in gammas]
    zsum = 2.0 * sum(phis)
    ts = np.linspace(0.0, 250.0, 1500)
    pmin = min(model.hatg_cos_exact(b, float(t)) ** 2 for t in ts)
    return {
        "T": Tval,
        "zero_sum_K": zsum,
        "K": len(gammas),
        "residual": Tval - zsum,
        "phi_min": pmin,
        "rel_residual": (Tval - zsum) / max(abs(Tval), 1e-30),
        "sum_phi": sum(phis),
    }


def assemble_and_eigs(model: RecipeAExactPhi):
    G, We, meta = model.assemble_G()
    evals = sorted(c001.symmetric_eigenvalues(G))
    A = np.array(G, dtype=float)
    w, v = np.linalg.eigh(A)
    bmin = v[:, int(np.argmin(w))]
    if bmin[np.argmax(np.abs(bmin))] < 0:
        bmin = -bmin
    return G, We, meta, evals, bmin


def main() -> None:
    N, M = 64, 3
    K = 100
    print(f"Loading first {K} zeta zeros via mpmath...", flush=True)
    gammas = first_gammas(K)
    print(f"gamma_1={gammas[0]:.6f} gamma_{K}={gammas[-1]:.6f}", flush=True)

    # C14 fine used n_t=6000; include that + mid + ultra
    grids = {
        "c14_fine": dict(n_g=2501, T_arch=500.0, n_t=6000),
        "mid": dict(n_g=4001, T_arch=650.0, n_t=8000),
        "ultra": dict(n_g=5001, T_arch=800.0, n_t=12000),
    }

    results_by_grid = {}
    G_mats = {}

    for name, kw in grids.items():
        print(
            f"Assembling G [{name}] n_g={kw['n_g']} T={kw['T_arch']} n_t={kw['n_t']} ...",
            flush=True,
        )
        model = RecipeAExactPhi(N=N, M=M, **kw)
        print(
            f"  L_g={model.L_g:.6f} L_F={model.L_F:.6f} h={model.h:.6f} dim={model.dim}",
            flush=True,
        )
        G, We, meta, evals, bmin = assemble_and_eigs(model)
        G_mats[name] = np.array(G, dtype=float)
        min_ev = evals[0]
        z_e0 = zero_side_ext(model, [1.0] + [0.0] * (model.dim - 1), gammas)
        z_min = zero_side_ext(model, bmin.tolist(), gammas)
        z_ones = zero_side_ext(model, [1.0] * model.dim, gammas)
        residual_floor = max(
            abs(z_e0["residual"]), abs(z_min["residual"]), abs(z_ones["residual"])
        )
        sign = (
            "negative"
            if min_ev < -1e-9
            else ("positive" if min_ev > 1e-9 else "near_zero")
        )
        entry = {
            "grid": kw,
            "meta": {
                "L_g": meta["L_g"],
                "L_F": meta["L_F"],
                "h": meta["h"],
                "dim": meta["dim"],
                "centers": meta["centers"],
            },
            "eigenvalues": evals,
            "min_eigenvalue": min_ev,
            "sign": sign,
            "min_eigenvector": bmin.tolist(),
            "W_unit_vectors": We,
            "zero_side_e0": z_e0,
            "zero_side_min_eigen": z_min,
            "zero_side_all_ones": z_ones,
            "residual_floor": residual_floor,
            "residual_over_abs_lmin": abs(z_min["residual"]) / max(abs(min_ev), 1e-30),
        }
        results_by_grid[name] = entry
        print(
            f"  [{name}] min={min_ev:.6e} sign={sign} "
            f"res_min={z_min['residual']:.6e} ratio={entry['residual_over_abs_lmin']:.3f}",
            flush=True,
        )

    G_ultra = G_mats["ultra"]
    G_c14 = G_mats["c14_fine"]
    G_mid = G_mats["mid"]
    delta_ultra_c14 = float(np.max(np.abs(G_ultra - G_c14)))
    delta_ultra_mid = float(np.max(np.abs(G_ultra - G_mid)))

    mins = {k: v["min_eigenvalue"] for k, v in results_by_grid.items()}
    signs = {k: v["sign"] for k, v in results_by_grid.items()}
    sign_stable = len(set(signs.values())) == 1
    ultra = results_by_grid["ultra"]
    res_ll = ultra["residual_over_abs_lmin"] < 0.1
    obstruction = (
        ultra["min_eigenvalue"] < -1e-9
        and res_ll
        and sign_stable
        and signs["ultra"] == "negative"
    )
    cleared_as_noise = (not sign_stable) or (
        ultra["residual_over_abs_lmin"] >= 0.5
        and abs(ultra["min_eigenvalue"]) < 10 * ultra["residual_floor"]
    )
    if abs(ultra["min_eigenvalue"]) <= ultra["residual_floor"]:
        cleared_as_noise = True

    verdict = (
        "FINITE_OBSTRUCTION_CANDIDATE"
        if obstruction
        else (
            "CLEARED_AS_RESIDUAL_FLOOR_NOISE"
            if cleared_as_noise
            else "UNRESOLVED_NEEDS_STILL_FINER_OR_INTERVAL"
        )
    )

    result = {
        "id": "EXP-C015-RESOLVE-G64-M3-SIGN",
        "cycle": 15,
        "type": "finite_W_N_sign_resolution",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "Finer grids resolve whether C14 float lambda_min(G_64^{M=3})<0 "
            "is a finite obstruction or residual-floor noise"
        ),
        "method": (
            "Recipe A exact sinc4 phi; grids c14_fine/mid/ultra; "
            "zero residual K=100 via mpmath zetazero"
        ),
        "result": {
            "grids": results_by_grid,
            "grid_sensitivity": {
                "max_abs_G_ultra_minus_c14_fine": delta_ultra_c14,
                "max_abs_G_ultra_minus_mid": delta_ultra_mid,
                "min_eigenvalues": mins,
                "signs": signs,
                "sign_stable_across_grids": sign_stable,
            },
            "ultra_residual_over_abs_lmin": ultra["residual_over_abs_lmin"],
            "finite_obstruction_candidate": bool(obstruction),
            "cleared_as_residual_floor_noise": bool(cleared_as_noise),
            "verdict": verdict,
            "compare_cycle14": {
                "c14_reported_min": -6.125613661491731e-07,
                "c14_reported_residual_min": -6.428677920147353e-07,
                "c14_reported_delta_G": 4.967755838469756e-06,
            },
            "recipe_A_compliance": {
                "L_g_equals_half_log_N": True,
                "arith_cutoff_N": N,
                "phi_exact_sinc4": True,
                "M": M,
                "dim": 4,
                "K_zeros": K,
            },
        },
        "exactness": "float64_exact_sinc4_phi_trap_poles_arith_no_interval_cert",
        "authority": "None",
        "notes": (
            "Finite W_64 sign audit only. Not RH. "
            "Obstruction only if neg + residual << |lmin| + grid-stable."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c015_resolve_g64_m3_sign_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "mins": mins,
                "signs": signs,
                "sign_stable": sign_stable,
                "ultra_min": ultra["min_eigenvalue"],
                "ultra_res_ratio": ultra["residual_over_abs_lmin"],
                "delta_G_ultra_c14": delta_ultra_c14,
                "delta_G_ultra_mid": delta_ultra_mid,
                "obstruction": obstruction,
                "cleared": cleared_as_noise,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
