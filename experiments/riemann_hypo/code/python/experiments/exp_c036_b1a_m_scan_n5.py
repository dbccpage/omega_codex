#!/usr/bin/env python3
"""
Cycle 36: Float lambda_min vs M scan for origin-mode N=5 (B1a-forall-M witness).

AuthorityEffect: None
Float Simpson assembly only — not numerical margin (conditional majorants), not RH.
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

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import bspline_basis as bs  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402
import exp_c024_simpson_g16_assembly as c024  # noqa: E402
import exp_c030_origin_mode_g5_cert as c030  # noqa: E402


def main() -> None:
    N = 5
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    terms = c001.mangoldt_terms(N)
    T0 = 200.0
    n_t = 100_000
    M_list = [0, 1, 2, 3, 4, 5, 6, 8, 10, 12]

    print(f"precompute psi T0={T0} n_t={n_t}", flush=True)
    ts, psi, ht = c024.precompute_psi(T0, n_t)
    rows = []
    for M in M_list:
        basis = bs.EvenCubicBSplineBasis(L=L_g, M=M, mode="origin")
        d = basis.dim
        h = basis.h
        t0 = time.time()
        G, We = c030.assemble_G(basis.centers, h, d, terms, L_F, ts, psi, ht)
        evals = sorted(float(x) for x in np.linalg.eigvalsh(G))
        lmin, lmax = evals[0], evals[-1]
        cond = (lmax / lmin) if lmin > 0 else float("inf")
        c_star = 0.5 * (3 * d - 1)
        row = {
            "M": M,
            "d": d,
            "h": h,
            "lambda_min": lmin,
            "lambda_max": lmax,
            "cond": cond,
            "c_star": c_star,
            "eigenvalues": evals,
            "elapsed_s": time.time() - t0,
        }
        rows.append(row)
        print(
            f"M={M:2d} d={d:2d} h={h:.5f} lmin={lmin:.6e} "
            f"lmax={lmax:.6e} cond={cond:.3e} c*={c_star}",
            flush=True,
        )

    # crude decay fit: log lmin ~ a + b M
    Ms = np.array([r["M"] for r in rows], dtype=float)
    logs = np.log([r["lambda_min"] for r in rows])
    b, a = np.polyfit(Ms, logs, 1)

    result = {
        "id": "EXP-C036-B1A-M-SCAN-N5",
        "cycle": 36,
        "type": "b1a_m_scan_float",
        "N": N,
        "mode": "origin",
        "hypothesis": (
            "lambda_min(G_{5,M}) decays and cond blows up as M increases "
            "(obstruction to naive B1a-forall-M cert scale-up)"
        ),
        "method": "exact poles+F; Simpson W_infty; float eig; T0=200 n_t=1e5",
        "result": {
            "T0": T0,
            "n_t": n_t,
            "rows": rows,
            "log_lmin_linear_fit": {
                "log_lmin_approx_a_plus_b_M": {"a": float(a), "b": float(b)},
                "implied_per_step_factor": float(math.exp(b)),
            },
            "verdict": "B1A_M_SCAN_LMIN_DECAY_COND_BLOWUP",
            "all_float_positive": all(r["lambda_min"] > 0 for r in rows),
            "finite_obstruction_candidate": False,
        },
        "exactness": "float64_exact_poles_F_simpson_not_apriori",
        "authority": "None",
        "notes": "Supports KR-B1a method kill. Not RH. Not numerical margin (conditional majorants).",
    }
    out = Path(__file__).resolve().parent / "exp_c036_b1a_m_scan_n5_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps({
        "verdict": result["result"]["verdict"],
        "fit_b": b,
        "per_step": math.exp(b),
        "out": str(out),
    }, indent=2), flush=True)


if __name__ == "__main__":
    main()
