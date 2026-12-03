#!/usr/bin/env python3
"""
Cycle 38 (QA-25): True even cardinal cubic S_h^even nested model, N=5.

AuthorityEffect: None
Grammar change: EvenCardinalCubicBasis (two-lobe, not abs-lobe). Not RH.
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


def sample_matrix(basis: bs.EvenCardinalCubicBasis, xs: np.ndarray) -> np.ndarray:
    n = len(xs)
    d = basis.dim
    A = np.zeros((n, d))
    for k in range(d):
        A[:, k] = [basis.psi(k, float(x)) for x in xs]
    return A


def inclusion_check(
    coarse: bs.EvenCardinalCubicBasis,
    fine: bs.EvenCardinalCubicBasis,
    n_grid: int = 8001,
) -> Dict:
    xs = np.linspace(-coarse.L, coarse.L, n_grid)
    Af = sample_matrix(fine, xs)
    Ac = sample_matrix(coarse, xs)

    # Analytic refinement matrix
    I_an = np.array(coarse.refinement_matrix_to(fine), dtype=float)
    rel_an = []
    for k in range(coarse.dim):
        recon = Af @ I_an[:, k]
        num = float(np.linalg.norm(recon - Ac[:, k]))
        den = float(np.linalg.norm(Ac[:, k])) + 1e-30
        rel_an.append(num / den)

    # LS numerical (sanity)
    I_ls = np.zeros((fine.dim, coarse.dim))
    rel_ls = []
    for k in range(coarse.dim):
        b, *_ = np.linalg.lstsq(Af, Ac[:, k], rcond=None)
        I_ls[:, k] = b
        recon = Af @ b
        num = float(np.linalg.norm(recon - Ac[:, k]))
        den = float(np.linalg.norm(Ac[:, k])) + 1e-30
        rel_ls.append(num / den)

    return {
        "analytic": {
            "max_rel_residual": max(rel_an),
            "mean_rel_residual": float(np.mean(rel_an)),
            "rel_residuals": rel_an,
            "nested": max(rel_an) < 1e-10,
        },
        "lstsq": {
            "max_rel_residual": max(rel_ls),
            "mean_rel_residual": float(np.mean(rel_ls)),
            "rel_residuals": rel_ls,
            "nested": max(rel_ls) < 1e-8,
        },
        "I_analytic": I_an,
        "n_grid": n_grid,
    }


def assemble_level(
    basis: bs.EvenCardinalCubicBasis,
    terms: list,
    L_F: float,
    ts: np.ndarray,
    psi: np.ndarray,
    ht: float,
) -> Tuple[np.ndarray, List[float], List[float]]:
    # centers/h interface matches exact_poles two-lobe FT for e_m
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

    print(f"N={N} L_g={L_g:.6f} EvenCardinalCubic j={levels}", flush=True)
    bases = {j: bs.EvenCardinalCubicBasis(L=L_g, j=j) for j in levels}
    for j, b in bases.items():
        print(
            f"  j={j}: h={b.h:.6f} dim={b.dim} max|e(0)|={b.max_abs_at_0():.4f} "
            f"e1(0)={b.psi(1,0.0):.4f}",
            flush=True,
        )

    nest = {}
    I_store = {}
    for j in levels[:-1]:
        print(f"Inclusion S_j -> S_{j+1} ...", flush=True)
        inc = inclusion_check(bases[j], bases[j + 1])
        nest[f"{j}->{j+1}"] = {
            "analytic_max_rel": inc["analytic"]["max_rel_residual"],
            "analytic_mean_rel": inc["analytic"]["mean_rel_residual"],
            "analytic_nested": inc["analytic"]["nested"],
            "lstsq_max_rel": inc["lstsq"]["max_rel_residual"],
            "lstsq_nested": inc["lstsq"]["nested"],
            "analytic_residuals": inc["analytic"]["rel_residuals"],
        }
        I_store[f"{j}->{j+1}"] = inc["I_analytic"]
        print(
            f"  analytic max_rel={inc['analytic']['max_rel_residual']:.3e} "
            f"nested={inc['analytic']['nested']}; "
            f"lstsq max_rel={inc['lstsq']['max_rel_residual']:.3e}",
            flush=True,
        )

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
            f"  lmin={lmin:.6e} cond={cond:.3e} psd={lmin>0} "
            f"({grams[str(j)]['elapsed_s']:.1f}s)",
            flush=True,
        )

    pullback = {}
    for j in levels[:-1]:
        key = f"{j}->{j+1}"
        I = I_store[key]
        Gc = np.array(grams[str(j)]["G"])
        Gf = np.array(grams[str(j + 1)]["G"])
        Gp = I.T @ Gf @ I
        err = float(np.max(np.abs(Gp - Gc)))
        rel = err / (float(np.max(np.abs(Gc))) + 1e-30)
        evals_p = sorted(float(x) for x in np.linalg.eigvalsh(Gp))
        pullback[key] = {
            "max_abs_G_err": err,
            "rel_max_abs_G_err": rel,
            "pullback_lambda_min": evals_p[0],
            "coarse_lambda_min": grams[str(j)]["lambda_min"],
            "fine_lambda_min": grams[str(j + 1)]["lambda_min"],
            "fine_psd_implies_pullback_psd": (
                (not grams[str(j + 1)]["float_psd"]) or evals_p[0] > -1e-10
            ),
        }
        print(
            f"Pullback {key}: G_err={err:.3e} rel={rel:.3e} "
            f"lmin_p={evals_p[0]:.6e}",
            flush=True,
        )

    all_nested = all(nest[k]["analytic_nested"] for k in nest)
    all_psd = all(grams[str(j)]["float_psd"] for j in levels)
    pull_ok = all(pullback[k]["fine_psd_implies_pullback_psd"] for k in pullback)
    # With exact nesting, G pullback should match closely (float W assembly noise)
    pull_G_ok = all(pullback[k]["rel_max_abs_G_err"] < 1e-6 for k in pullback)

    if all_nested and all_psd and pull_ok:
        verdict = "EVEN_SPLINE_NESTED_OK"
        fail_reason = None
    elif not all_nested:
        verdict = "EVEN_SPLINE_NESTED_FAIL"
        fail_reason = "analytic/spatial inclusion residual too large"
    else:
        verdict = "EVEN_SPLINE_NESTED_FAIL"
        fail_reason = "PSD or pullback issue"

    lmins = [grams[str(j)]["lambda_min"] for j in levels]
    recommend_a3 = all_nested and (lmins[-1] < 1e-10 or lmins[-1] / lmins[0] < 1e-3)

    result = {
        "id": "EXP-C038-EVEN-CARDINAL-NESTED-G5",
        "cycle": 38,
        "type": "even_cardinal_nested_model",
        "N": N,
        "hypothesis": (
            "True even cardinal cubic S_h^even is nested under dyadic refinement; "
            "float Gram PSD at j=0,1,2"
        ),
        "method": (
            "EvenCardinalCubicBasis two-lobe; analytic two-scale inclusion; "
            f"exact poles+F; Simpson W_infty T0={T0} n_t={n_t}"
        ),
        "result": {
            "grammar": {
                "change": "EvenCardinalCubicBasis (two-lobe even cardinal)",
                "allopoiesis": True,
                "vs_C37": "abs-lobe NestedDyadicEvenBasis failed nesting; two-lobe should nest",
            },
            "levels": {
                str(j): {
                    "j": j,
                    "h": bases[j].h,
                    "dim": bases[j].dim,
                    "max_abs_e0": bases[j].max_abs_at_0(),
                }
                for j in levels
            },
            "nesting": nest,
            "grams": {
                k: {kk: vv for kk, vv in g.items() if kk != "G"}
                for k, g in grams.items()
            },
            "pullback": pullback,
            "all_nested_analytic": all_nested,
            "all_float_psd": all_psd,
            "pullback_psd_ok": pull_ok,
            "pullback_G_identity_tight": pull_G_ok,
            "compare_C37_lobe_res": 0.0193,
            "compare_C36_recipeA_lmin_M12": 5.2e-10,
            "recommend_A3_pivot": recommend_a3,
            "verdict": verdict,
            "fail_reason": fail_reason,
        },
        "exactness": "float64_exact_poles_F_simpson_analytic_two_scale",
        "authority": "None",
        "notes": (
            "Nested true even space. Not numerical margin (conditional majorants). Not B1a-forall-M. Not RH. "
            "If lmin collapses, A3 pivot recommended."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c038_even_cardinal_nested_g5_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "fail_reason": fail_reason,
                "nesting": {k: nest[k]["analytic_max_rel"] for k in nest},
                "lmins": {str(j): grams[str(j)]["lambda_min"] for j in levels},
                "recommend_A3": recommend_a3,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
