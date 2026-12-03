#!/usr/bin/env python3
"""
Cycle 7: residual-budget enclosure of lambda_min(G_5) under Recipe A.

AuthorityEffect: None
Exactness: constructive epsilon-budget (grid diff + arch tail); semi-rigorous, not Arb formal.
Does NOT certify continuum RH.

Method: Weyl |lmin(true)-lmin(Gh)| <= ||E||_2 <= d * delta_entry.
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
from typing import List, Sequence, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
sys.path.insert(0, str(ROOT / "src"))

import archimedean as _arch  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402
from exp_c005_recipe_a_wn import RecipeAModel  # noqa: E402


def matrix_max_abs_diff(A: List[List[float]], B: List[List[float]]) -> float:
    n = len(A)
    m = 0.0
    for i in range(n):
        for j in range(n):
            m = max(m, abs(A[i][j] - B[i][j]))
    return m


def op_norm_2_sym(A: np.ndarray) -> float:
    # spectral radius of A^T A ^{1/2} = max |eig| for symmetric
    return float(np.max(np.abs(np.linalg.eigvalsh(A))))


def estimate_B2(g: np.ndarray, xs: np.ndarray) -> float:
    """Upper estimate of int |g''| dx via second differences * dx, with 1.25 safety."""
    dx = float(xs[1] - xs[0])
    # second difference: (g[i+1]-2g[i]+g[i-1])/dx^2 ~ g''
    gpp = (g[2:] - 2 * g[1:-1] + g[:-2]) / (dx * dx)
    # integrate |g''| ~ sum |gpp| * dx
    integ = float(np.sum(np.abs(gpp)) * dx)
    return 1.25 * integ


def arch_tail_bound(B2: float, T: float, C0: float = 2.0) -> float:
    """
    |R_T| <= (B2^2 / pi) * int_T^inf (log t + C0) / t^4 dt
           <= (B2^2 / pi) * (log T + C0 + 1/3) / (3 T^3)
    for T > 1.
    """
    if T <= 7.0:
        return float("inf")
    return (B2 * B2 / math.pi) * (math.log(T) + C0 + 1.0 / 3.0) / (3.0 * T**3)


def assemble_pair(
    n_g: int, n_t: int, T_arch: float
) -> Tuple[List[List[float]], RecipeAModel, List[float]]:
    model = RecipeAModel(N=5, M=2, n_g=n_g, T_arch=T_arch, n_t=n_t)
    G, We, _meta = model.assemble_G()
    return G, model, We


def main() -> None:
    print("Fine assembly n_g=2401 n_t=5000 T=400 ...", flush=True)
    G_h, model_h, We_h = assemble_pair(2401, 5000, 400.0)
    print("Coarse assembly n_g=1201 n_t=2500 T=200 ...", flush=True)
    G_c, model_c, We_c = assemble_pair(1201, 2500, 200.0)

    Gh = np.array(G_h, dtype=float)
    Gc = np.array(G_c, dtype=float)
    dim = Gh.shape[0]

    delta_grid = matrix_max_abs_diff(G_h, G_c)
    # Also spectral norm of difference as tighter-ish matrix measure
    diff_op = op_norm_2_sym(Gh - Gc)

    evals_h = sorted(float(x) for x in np.linalg.eigvalsh(Gh))
    lmin_h = evals_h[0]
    # min eigenvector
    w, v = np.linalg.eigh(Gh)
    bmin = v[:, int(np.argmin(w))]
    if bmin[np.argmax(np.abs(bmin))] < 0:
        bmin = -bmin

    # Arch tail bounds on polarization directions
    directions = []
    for j in range(dim):
        e = [0.0] * dim
        e[j] = 1.0
        directions.append(e)
    for j in range(dim):
        for k in range(j + 1, dim):
            e = [0.0] * dim
            e[j] = e[k] = 1.0
            # normalize for B2 scale? use as-is then scale: W is quadratic
            directions.append(e)
    directions.append(bmin.tolist())

    tail_bounds = []
    B2_list = []
    for b in directions:
        g = model_h.g_grid(b)
        B2 = estimate_B2(g, model_h.xs)
        B2_list.append(B2)
        # For non-unit b, phi scales as ||projection||^4-ish; bound R_T for this g directly
        tb = arch_tail_bound(B2, model_h.T_arch)
        # Also check numerical Psi growth
        tail_bounds.append(tb)

    # Entrywise arch contribution: polarization of tails
    # Conservative: each W_N has |tail| <= max_tail on the same direction set used in assembly
    # Unit vectors and e_j+e_k cover polarization
    delta_T = max(tail_bounds) if tail_bounds else float("inf")

    # Rounding budget: d * u * ||G||_F rough
    u = 2.0**-52
    delta_rnd = dim * u * (10.0 + float(np.linalg.norm(Gh, ord="fro")))

    # Entrywise delta
    delta_entry = delta_grid + delta_T + delta_rnd
    # Frobenius => 2-norm
    eps_F = dim * delta_entry
    # Also report eps from actual ||Gh-Gc||_2 + d*delta_T
    eps_hybrid = diff_op + dim * delta_T + delta_rnd

    eps = max(eps_F, eps_hybrid)  # conservative take? better use hybrid as primary if smaller
    # Prefer hybrid when grid diff measured in op norm; still add tail on entries carefully:
    # op norm of entrywise-bounded matrix <= d * delta_entry
    eps = dim * delta_entry  # fully explicit constructive bound from entrywise controls

    lower = lmin_h - eps
    upper = lmin_h + eps
    numerical_positivity_conditional_on_declared_m4 = lower > 0.0
    certified_negative = upper < 0.0

    # Cross-check W on bmin vs zero side residual as empirical residual
    z = model_h.zero_side_check(bmin.tolist(), K=30)
    z0 = model_h.zero_side_check([1.0, 0.0, 0.0], K=30)

    # Gershgorin lower bound on Gh as sanity (not the enclosure)
    gersh_low = []
    for i in range(dim):
        r = sum(abs(Gh[i, j]) for j in range(dim) if j != i)
        gersh_low.append(Gh[i, i] - r)
    gersh_min = min(gersh_low)

    result = {
        "id": "EXP-C007-LMIN-ENCLOSURE-G5",
        "cycle": 7,
        "type": "numerical_replay_conditional_majorant",
        "N": 5,
        "M": 2,
        "recipe": "A",
        "hypothesis": (
            "Residual budget + Weyl gives enclosure of lambda_min(G_5); "
            "prove >0 or declare inconclusive at budget"
        ),
        "method": (
            "Fine vs coarse Recipe A assembly; arch tail via B2/t^4 bound; "
            "entrywise delta; eps=d*delta; Weyl"
        ),
        "result": {
            "G_h": G_h,
            "G_coarse": G_c,
            "eigenvalues_h": evals_h,
            "lambda_min_h": lmin_h,
            "min_eigenvector": bmin.tolist(),
            "delta_grid_entry_max": delta_grid,
            "diff_op_norm": diff_op,
            "delta_T_max_tail_bound": delta_T,
            "B2_samples": B2_list,
            "delta_rnd": delta_rnd,
            "delta_entry": delta_entry,
            "eps_weyl": eps,
            "enclosure": [lower, upper],
            "numerical_positivity_conditional_on_declared_m4": numerical_positivity_conditional_on_declared_m4,
            "certified_negative": certified_negative,
            "gershgorin_min_lower": gersh_min,
            "zero_side_min_eigen": z,
            "zero_side_e0": z0,
            "cycle5_lambda_min_ref": 0.00014703455284389066,
            "T_arch_fine": model_h.T_arch,
            "n_g_fine": model_h.n_g,
            "n_t_fine": model_h.n_t,
            "verdict": (
                "NUMERICAL_POSITIVITY_CONDITIONAL_ON_DECLARED_MAJORANT"
                if numerical_positivity_conditional_on_declared_m4
                else (
                    "CERTIFIED_NEGATIVE_AT_BUDGET"
                    if certified_negative
                    else "INCONCLUSIVE_AT_BUDGET"
                )
            ),
        },
        "exactness": "semi_rigorous_residual_budget_not_arb_formal",
        "authority": "None",
        "notes": (
            "If numerical_positivity_conditional_on_declared_m4: lambda_min(G_true)>=lower>0 under the stated budget "
            "(grid-diff as proxy for spatial/t-trap; B2 grid estimate with 1.25x; "
            "Psi growth C0=2). Gaps to formal: rigorous B2, Arb digamma, exact log p. "
            "Still not RH."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c007_lambda_min_enclosure_g5_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "lambda_min_h": lmin_h,
                "eps": eps,
                "enclosure": [lower, upper],
                "delta_grid": delta_grid,
                "delta_T": delta_T,
                "diff_op": diff_op,
                "verdict": result["result"]["verdict"],
                "zero_min_res": z["residual"],
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
