#!/usr/bin/env python3
"""
Cycle 37 (QA-24): Nested dyadic even cubic model for N=5, levels j=0,1,2.

AuthorityEffect: None
Grammar change: NestedDyadicEvenBasis (not Recipe A M-mesh). Not RH.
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
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import bspline_basis as bs  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402
import exp_c024_simpson_g16_assembly as c024  # noqa: E402
import exp_c030_origin_mode_g5_cert as c030  # noqa: E402


def sample_matrix(basis: bs.NestedDyadicEvenBasis, xs: np.ndarray) -> np.ndarray:
    """Columns = basis functions on grid xs (length n x dim)."""
    n = len(xs)
    d = basis.dim
    A = np.zeros((n, d))
    for k in range(d):
        A[:, k] = [basis.psi(k, float(x)) for x in xs]
    return A


def inclusion_ls(
    coarse: bs.NestedDyadicEvenBasis,
    fine: bs.NestedDyadicEvenBasis,
    n_grid: int = 4001,
) -> Dict:
    """
    For each coarse generator, least-squares coeffs in fine basis on [-L,L].
    Returns inclusion matrix I (d_fine x d_coarse) approx and residual norms.
    """
    assert abs(coarse.L - fine.L) < 1e-15
    assert abs(fine.h * 2 - coarse.h) < 1e-12 * max(coarse.h, 1.0)
    xs = np.linspace(-coarse.L, coarse.L, n_grid)
    Af = sample_matrix(fine, xs)
    Ac = sample_matrix(coarse, xs)
    # Solve Af @ I ≈ Ac  => I is d_f x d_c
    # lstsq per column
    I = np.zeros((fine.dim, coarse.dim))
    rel_res = []
    for k in range(coarse.dim):
        b, *_ = np.linalg.lstsq(Af, Ac[:, k], rcond=None)
        I[:, k] = b
        recon = Af @ b
        num = float(np.linalg.norm(recon - Ac[:, k]))
        den = float(np.linalg.norm(Ac[:, k])) + 1e-30
        rel_res.append(num / den)
    return {
        "I": I,
        "rel_residuals": rel_res,
        "max_rel_residual": max(rel_res),
        "mean_rel_residual": float(np.mean(rel_res)),
        "n_grid": n_grid,
        "nested_numerically": max(rel_res) < 1e-8,
    }


def assemble_level(
    basis: bs.NestedDyadicEvenBasis,
    terms: list,
    L_F: float,
    ts: np.ndarray,
    psi: np.ndarray,
    ht: float,
) -> Tuple[np.ndarray, List[float], List[float]]:
    G, We = c030.assemble_G(basis.centers, basis.h, basis.dim, terms, L_F, ts, psi, ht)
    evals = sorted(float(x) for x in np.linalg.eigvalsh(G))
    return G, We, evals


def main() -> None:
    N = 5
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    terms = c001.mangoldt_terms(N)
    T0 = 200.0
    n_t = 100_000
    levels = [0, 1, 2]

    print(f"N={N} L_g={L_g:.6f} nested dyadic j={levels}", flush=True)
    bases = {j: bs.NestedDyadicEvenBasis(L=L_g, j=j) for j in levels}
    for j, b in bases.items():
        print(
            f"  j={j}: h={b.h:.6f} dim={b.dim} K={b.K} "
            f"centers[0..2]={b.centers[:3]} ... max_c={b.centers[-1]:.6f} "
            f"max|psi0|={b.max_abs_at_0():.4f}",
            flush=True,
        )

    # Nesting checks j -> j+1
    nest = {}
    for j in levels[:-1]:
        print(f"Inclusion V_{j} -> V_{j+1} ...", flush=True)
        inc = inclusion_ls(bases[j], bases[j + 1])
        nest[f"{j}->{j+1}"] = {
            "max_rel_residual": inc["max_rel_residual"],
            "mean_rel_residual": inc["mean_rel_residual"],
            "rel_residuals": inc["rel_residuals"],
            "nested_numerically": inc["nested_numerically"],
            "I_shape": list(inc["I"].shape),
        }
        print(
            f"  max_rel_res={inc['max_rel_residual']:.3e} "
            f"nested={inc['nested_numerically']}",
            flush=True,
        )
        # stash I for Gram pullback
        nest[f"{j}->{j+1}"]["_I"] = inc["I"]

    print(f"precompute psi T0={T0} n_t={n_t}", flush=True)
    ts, psi_grid, ht = c024.precompute_psi(T0, n_t)

    grams = {}
    for j in levels:
        print(f"Assemble G j={j} dim={bases[j].dim} ...", flush=True)
        t0 = time.time()
        G, We, evals = assemble_level(bases[j], terms, L_F, ts, psi_grid, ht)
        lmin, lmax = evals[0], evals[-1]
        cond = (lmax / lmin) if lmin > 0 else float("inf")
        grams[str(j)] = {
            "j": j,
            "dim": bases[j].dim,
            "h": bases[j].h,
            "centers": bases[j].centers,
            "lambda_min": lmin,
            "lambda_max": lmax,
            "cond": cond,
            "eigenvalues": evals,
            "W_units": We,
            "G": G.tolist(),
            "elapsed_s": time.time() - t0,
            "float_psd": lmin > 0,
        }
        print(
            f"  lmin={lmin:.6e} lmax={lmax:.6e} cond={cond:.3e} "
            f"psd={lmin>0} ({grams[str(j)]['elapsed_s']:.1f}s)",
            flush=True,
        )

    # Pullback consistency: G_coarse ≈ I^T G_fine I
    pullback = {}
    for j in levels[:-1]:
        key = f"{j}->{j+1}"
        I = nest[key]["_I"]
        Gc = np.array(grams[str(j)]["G"])
        Gf = np.array(grams[str(j + 1)]["G"])
        Gp = I.T @ Gf @ I
        err = float(np.max(np.abs(Gp - Gc)))
        rel = err / (float(np.max(np.abs(Gc))) + 1e-30)
        # Rayleigh: min over coarse unit coeffs of b^T Gf-related
        # If Gf PSD and nesting exact, Gc should be PSD
        evals_p = sorted(float(x) for x in np.linalg.eigvalsh(Gp))
        pullback[key] = {
            "max_abs_G_err": err,
            "rel_max_abs_G_err": rel,
            "pullback_lambda_min": evals_p[0],
            "coarse_lambda_min": grams[str(j)]["lambda_min"],
            "fine_lambda_min": grams[str(j + 1)]["lambda_min"],
            "psd_restriction_consistent": (
                grams[str(j + 1)]["float_psd"] and evals_p[0] > -1e-12
            ),
            # If fine PSD, pullback must be PSD (numerical)
            "fine_psd_implies_pullback_psd": (
                (not grams[str(j + 1)]["float_psd"]) or evals_p[0] > -1e-10
            ),
        }
        print(
            f"Pullback {key}: G_err={err:.3e} rel={rel:.3e} "
            f"lmin_p={evals_p[0]:.6e} lmin_c={grams[str(j)]['lambda_min']:.6e}",
            flush=True,
        )

    # Clean nest for JSON (drop I matrices)
    nest_out = {
        k: {kk: vv for kk, vv in v.items() if not kk.startswith("_")}
        for k, v in nest.items()
    }

    all_nested = all(nest_out[k]["nested_numerically"] for k in nest_out)
    all_psd = all(grams[str(j)]["float_psd"] for j in levels)
    pull_ok = all(pullback[k]["fine_psd_implies_pullback_psd"] for k in pullback)
    # Gram identity holds only if nesting exact enough
    pull_G_ok = all(pullback[k]["rel_max_abs_G_err"] < 1e-4 for k in pullback)

    if all_nested and all_psd and pull_ok:
        verdict = "NESTED_DYADIC_OK"
    elif not all_nested:
        verdict = "NESTED_DYADIC_FAIL"
        fail_reason = "inclusion residual too large (even-lobe model not nested)"
    else:
        verdict = "NESTED_DYADIC_FAIL"
        fail_reason = "PSD or pullback inconsistency"
    if verdict == "NESTED_DYADIC_OK":
        fail_reason = None

    # Grammar note
    grammar = {
        "change": "NestedDyadicEvenBasis replaces Recipe A M-coupled mesh",
        "allopoiesis": True,
        "declared": True,
        "h_j": "L / 2^{j+2}",
        "centers": "k * h_j for k=0..2^{j+2}-2",
    }

    result = {
        "id": "EXP-C037-NESTED-DYADIC-G5",
        "cycle": 37,
        "type": "nested_model_and_gram",
        "N": N,
        "hypothesis": (
            "Dyadic even cubic V_j subset V_{j+1}; float Gram PSD at j=0,1,2; "
            "pullback consistent"
        ),
        "method": (
            "NestedDyadicEvenBasis; LS inclusion; exact poles+F; Simpson W_infty; "
            f"T0={T0}, n_t={n_t}"
        ),
        "result": {
            "grammar": grammar,
            "levels": {
                str(j): {
                    "j": j,
                    "h": bases[j].h,
                    "dim": bases[j].dim,
                    "K": bases[j].K,
                    "max_abs_psi0": bases[j].max_abs_at_0(),
                }
                for j in levels
            },
            "nesting": nest_out,
            "grams": {
                k: {kk: vv for kk, vv in g.items() if kk != "G"}
                for k, g in grams.items()
            },
            # keep G only for j=0 (small) to limit file size
            "G_j0": grams["0"]["G"],
            "pullback": pullback,
            "all_nested_numerically": all_nested,
            "all_float_psd": all_psd,
            "pullback_psd_ok": pull_ok,
            "pullback_G_identity_ok": pull_G_ok,
            "verdict": verdict,
            "fail_reason": fail_reason,
        },
        "exactness": "float64_exact_poles_F_simpson_LS_inclusion",
        "authority": "None",
        "notes": (
            "Nested model design + float witness. Not numerical margin (conditional majorants). Not B1a-forall-M. Not RH."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c037_nested_dyadic_g5_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "fail_reason": fail_reason,
                "nesting": {
                    k: nest_out[k]["max_rel_residual"] for k in nest_out
                },
                "lmins": {str(j): grams[str(j)]["lambda_min"] for j in levels},
                "dims": {str(j): bases[j].dim for j in levels},
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
