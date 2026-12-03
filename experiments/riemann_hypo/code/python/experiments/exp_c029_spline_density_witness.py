#!/usr/bin/env python3
"""
Cycle 29 (SL-02): Spline density witness + Recipe A g(0)=0 structural check.

AuthorityEffect: None
Not a proof of density; not RH; not Gram PSD for all M.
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

from bspline_basis import EvenCubicBSplineBasis  # noqa: E402


def g_star_vanish0(x: float, Lg: float) -> float:
    """Even C2 target with g(0)=0; margin-only C2 reachability is refuted."""
    ax = abs(x)
    if ax >= Lg:
        return 0.0
    return (ax**2) * (Lg * Lg - ax * ax) ** 3


def g_star_nonzero0(x: float, Lg: float) -> float:
    """Even C^2 bump with g(0)=Lg^6 ≠ 0 — outside closed span of current basis."""
    ax = abs(x)
    if ax >= Lg:
        return 0.0
    return (Lg * Lg - ax * ax) ** 3


def project_errors(basis: EvenCubicBSplineBasis, Lg: float, target, n: int = 6001) -> dict:
    xs = np.linspace(-Lg, Lg, n)
    w = np.full_like(xs, xs[1] - xs[0])
    w[0] *= 0.5
    w[-1] *= 0.5
    dim = basis.dim
    Psi = np.zeros((n, dim))
    for k in range(dim):
        Psi[:, k] = [basis.psi(k, float(x)) for x in xs]
    gs = np.array([target(float(x), Lg) for x in xs])
    Gmat = Psi.T @ (Psi * w[:, None])
    rhs = Psi.T @ (gs * w)
    coef = np.linalg.lstsq(Gmat, rhs, rcond=None)[0]
    err = gs - Psi @ coef
    l2e = float(np.sqrt(np.sum(w * err * err)))
    l2g = float(np.sqrt(np.sum(w * gs * gs))) + 1e-30
    linf_e = float(np.max(np.abs(err)))
    linf_g = float(np.max(np.abs(gs))) + 1e-30
    g0_basis = [basis.psi(k, 0.0) for k in range(dim)]
    return {
        "L2": l2e,
        "L2_rel": l2e / l2g,
        "Linf": linf_e,
        "Linf_rel": linf_e / linf_g,
        "basis_psi_at_0": g0_basis,
        "max_abs_psi_at_0": float(max(abs(v) for v in g0_basis)),
        "approx_at_0": float(sum(coef[k] * basis.psi(k, 0.0) for k in range(dim))),
        "target_at_0": float(target(0.0, Lg)),
    }


def main() -> None:
    N = 5
    Lg = 0.5 * math.log(N)

    # Structural: all psi_k(0)=0 for current Recipe A centers
    structural = {}
    for M in [2, 8, 16]:
        b = EvenCubicBSplineBasis(L=Lg, M=M)
        vals = [b.psi(k, 0.0) for k in range(b.dim)]
        structural[str(M)] = {
            "dim": b.dim,
            "centers": b.centers,
            "psi_k_at_0": vals,
            "all_zero_at_0": all(abs(v) < 1e-15 for v in vals),
        }
    print("structural g(0):", json.dumps(structural, indent=2), flush=True)

    rows_v0 = []
    rows_nz = []
    for M in [1, 2, 4, 8, 16, 32, 48]:
        b = EvenCubicBSplineBasis(L=Lg, M=M)
        r0 = project_errors(b, Lg, g_star_vanish0)
        rnz = project_errors(b, Lg, g_star_nonzero0)
        rows_v0.append({"M": M, "h": b.h, **{k: r0[k] for k in ("L2_rel", "Linf_rel", "L2", "Linf")}})
        rows_nz.append(
            {
                "M": M,
                "h": b.h,
                "L2_rel": rnz["L2_rel"],
                "Linf_rel": rnz["Linf_rel"],
                "target_at_0": rnz["target_at_0"],
                "approx_at_0": rnz["approx_at_0"],
            }
        )
        print(
            f"M={M:2d} vanish0: L2_rel={r0['L2_rel']:.4e} Linf_rel={r0['Linf_rel']:.4e} | "
            f"nonzero0: L2_rel={rnz['L2_rel']:.4e} Linf_rel={rnz['Linf_rel']:.4e} "
            f"approx0={rnz['approx_at_0']:.2e} tgt0={rnz['target_at_0']:.2e}",
            flush=True,
        )

    v0_L2 = [r["L2_rel"] for r in rows_v0]
    nz_Linf = [r["Linf_rel"] for r in rows_nz]
    vanish_decreases = v0_L2[-1] < v0_L2[0] and v0_L2[-1] < 0.01
    nonzero_Linf_stuck = all(abs(x - 1.0) < 1e-9 or x >= 0.99 for x in nz_Linf[:3]) or (
        nz_Linf[-1] > 0.5
    )

    if vanish_decreases and structural["8"]["all_zero_at_0"]:
        verdict = "SL02_DENSITY_ON_G0_WITNESS_OK_BASIS_FORCES_G0"
    elif vanish_decreases:
        verdict = "SL02_DENSITY_WITNESS_PARTIAL"
    else:
        verdict = "SL02_DENSITY_WITNESS_FAIL"

    result = {
        "id": "EXP-C029-SPLINE-DENSITY-WITNESS",
        "cycle": 29,
        "type": "bridge_audit",
        "N": N,
        "Lg": Lg,
        "hypothesis": (
            "Recipe A basis has psi_k(0)=0; L2 density on {g(0)=0}; "
            "cannot approximate g(0)≠0 in L^∞"
        ),
        "method": "EvenCubicBSplineBasis; mass-matrix L2 projection; two targets",
        "result": {
            "structural_psi_at_0": structural,
            "rows_target_g0_eq_0": rows_v0,
            "rows_target_g0_neq_0": rows_nz,
            "vanish0_L2_rel_sequence": v0_L2,
            "nonzero0_Linf_rel_sequence": nz_Linf,
            "vanish0_errors_decrease": vanish_decreases,
            "nonzero0_blocked_at_origin": nonzero_Linf_stuck,
            "verdict": verdict,
        },
        "exactness": "float_l2_projection",
        "authority": "None",
        "notes": (
            "Structural: current Recipe A centers force g(0)=0. "
            "Density claim restricted to G_N^0. Not RH."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c029_spline_density_witness_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps({"verdict": verdict, "v0_L2": v0_L2, "out": str(out)}, indent=2), flush=True)


if __name__ == "__main__":
    main()
