#!/usr/bin/env python3
"""
Cycle 31 (QA-21): Origin-mode Recipe A G_16 a priori Simpson cert.

AuthorityEffect: None
mode=origin (C30); exact poles+F; M4; c*=(3d-1)/2. Not continuum RH.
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
import sys as _panel_sys
_panel_sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from panel_search import first_feasible_panel, PanelSearchExhausted, PanelSearchInfeasible

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402
import bspline_basis as bs  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402
import exp_c024_simpson_g16_assembly as c024  # noqa: E402
import exp_c030_origin_mode_g5_cert as c030  # noqa: E402


def main() -> None:
    N, M_param = 16, 3
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    terms = c001.mangoldt_terms(N)
    basis = bs.EvenCubicBSplineBasis(L=L_g, M=M_param, mode="origin")
    h = basis.h
    centers = basis.centers
    d = basis.dim
    c_star = 0.5 * (3 * d - 1)
    t_star = 2.0 / h
    B1 = 2.0
    C0 = 2.0
    K_tail = 1024.0 * (B1**2) / (h**6)

    def R8(T0_: float) -> float:
        I = (
            math.log(T0_) / (7 * T0_**7)
            + 1.0 / (49 * T0_**7)
            + C0 / (7 * T0_**7)
        )
        return (K_tail / math.pi) * I

    print(
        f"N={N} M={M_param} origin dim={d} h={h:.6f} t*={t_star:.4f} c*={c_star}",
        flush=True,
    )
    print(f"centers={centers}", flush=True)
    print(f"max|psi(0)|={basis.max_abs_at_0():.6f}", flush=True)

    # First assemble float at high T0 to get lmin, then set T0 so c*R < tau
    T0_probe = 300.0
    assert T0_probe >= t_star
    print(f"Measuring M4 on [0,{T0_probe}] ...", flush=True)
    maj = c030.measure_M4(centers, h, d, T0_probe, n_samp=30000)
    M4 = maj["M4_declared"]
    print(f"M4_decl={M4:.6e}", flush=True)

    # Probe assembly at n_t=1e5, T0=300 for lambda_min
    n_probe = 100_000
    print(f"Probe assemble n_t={n_probe} T0={T0_probe} ...", flush=True)
    ts, psi, ht = c024.precompute_psi(T0_probe, n_probe)
    G_p, We_p = c030.assemble_G(centers, h, d, terms, L_F, ts, psi, ht)
    evals_p = sorted(float(x) for x in np.linalg.eigvalsh(G_p))
    lmin_p = evals_p[0]
    print(f"  probe lmin={lmin_p:.12e} evals={evals_p}", flush=True)

    if lmin_p <= 0:
        verdict = "ORIGIN_G16_FLOAT_NONPOS"
        result = {
            "id": "EXP-C031-ORIGIN-G16-REPLAY_CONDITIONAL_M4",
            "cycle": 31,
            "type": "numerical_replay_assembly_conditional_m4",
            "result": {
                "verdict": verdict,
                "probe": {
                    "T0": T0_probe,
                    "n_t": n_probe,
                    "lambda_min": lmin_p,
                    "eigenvalues": evals_p,
                },
                "majorant": maj,
                "geometry": {
                    "h": h,
                    "centers": centers,
                    "d": d,
                    "c_star": c_star,
                },
            },
            "authority": "None",
        }
        out = Path(__file__).resolve().parent / "exp_c031_origin_g16_cert_result.json"
        out.write_text(json.dumps(result, indent=2), encoding="utf-8")
        print(json.dumps({"verdict": verdict, "lmin": lmin_p, "out": str(out)}, indent=2))
        return

    tau = 0.5 * lmin_p
    # Choose T0 so c* R(T0) < tau/2 (leave room for trap)
    T0 = T0_probe
    for T_try in [200.0, 250.0, 300.0, 400.0, 500.0, 600.0]:
        if T_try < t_star:
            continue
        if c_star * R8(T_try) < 0.5 * tau:
            T0 = T_try
            break
    # Prefer larger T0 if still tight
    while c_star * R8(T0) >= 0.5 * tau and T0 < 2000:
        T0 += 50.0
    print(
        f"Selected T0={T0} R={R8(T0):.3e} c*R={c_star*R8(T0):.3e} tau={tau:.3e}",
        flush=True,
    )

    # Re-measure M4 on selected T0 if different
    if abs(T0 - T0_probe) > 1e-9:
        print(f"Re-measure M4 on [0,{T0}] ...", flush=True)
        maj = c030.measure_M4(centers, h, d, T0, n_samp=30000)
        M4 = maj["M4_declared"]
        print(f"M4_decl={M4:.6e}", flush=True)

    R_T0 = R8(T0)

    def E_W(nt: int) -> float:
        n = nt if nt % 2 == 0 else nt + 1
        dt = T0 / n
        return (T0 * (dt**4) / 180.0) * M4 / math.pi + R_T0

    def eps(nt: int) -> float:
        return c_star * E_W(nt)

    assemblies = {}
    for n_t in [100_000, 500_000]:
        print(f"Assemble origin G16 n_t={n_t} T0={T0} ...", flush=True)
        t0 = time.time()
        ts, psi, ht = c024.precompute_psi(T0, n_t)
        G, We = c030.assemble_G(centers, h, d, terms, L_F, ts, psi, ht)
        evals = sorted(float(x) for x in np.linalg.eigvalsh(G))
        lmin = evals[0]
        epw = eps(n_t)
        lower = lmin - epw
        print(
            f"  lmin={lmin:.12e} eps={epw:.3e} lower={lower:.3e} cert={lower>0} "
            f"({time.time()-t0:.1f}s)",
            flush=True,
        )
        assemblies[str(n_t)] = {
            "n_t": n_t,
            "lambda_min": lmin,
            "eigenvalues": evals,
            "E_W": E_W(n_t),
            "eps_weyl": epw,
            "lower": lower,
            "upper": lmin + epw,
            "numerical_positivity_conditional_on_declared_m4": lower > 0 and lmin > 0,
            "W_units": We,
            "G": G.tolist(),
        }

    fine = assemblies["500000"]
    lmin = fine["lambda_min"]
    tau = 0.5 * abs(lmin) if lmin != 0 else 1e-20
    nt_star = None
    if lmin > 0:
        for n in range(2, 5_000_001, 2):
            if eps(n) <= tau:
                nt_star = n
                break
        if nt_star is None:
            # binary above 5e6
            lo, hi = 5_000_000, 200_000_000
            nt_star = first_feasible_panel(lambda mid: eps(mid) <= tau, lo, hi, step=2, label='C031:nt_star')

    bar = 2_000_000
    margin_ok_5e5_under_declared_m4 = fine["numerical_positivity_conditional_on_declared_m4"]
    margin_ok_2e6_under_declared_m4 = lmin > 0 and (lmin - eps(bar)) > 0
    margin_ok_1e5_under_declared_m4 = assemblies["100000"]["numerical_positivity_conditional_on_declared_m4"]

    if lmin <= 0:
        verdict = "ORIGIN_G16_FLOAT_NONPOS"
    elif margin_ok_5e5_under_declared_m4 or margin_ok_2e6_under_declared_m4:
        verdict = "ORIGIN_G16_REPLAY_OK_CONDITIONAL_M4"
    elif nt_star is not None and nt_star <= bar:
        verdict = "ORIGIN_G16_REPLAY_OK_CONDITIONAL_M4"  # certifiable within bar
    elif nt_star is not None:
        verdict = "ORIGIN_G16_CERT_FAIL"
    else:
        verdict = "ORIGIN_G16_CERT_FAIL"

    # margin C24 reference
    c24_lmin = 1.881e-07

    result = {
        "id": "EXP-C031-ORIGIN-G16-REPLAY_CONDITIONAL_M4",
        "cycle": 31,
        "type": "numerical_replay_assembly_conditional_m4",
        "N": N,
        "M": M_param,
        "mode": "origin",
        "hypothesis": (
            "Origin-mode G16 remains numerical PSD margin (conditional majorants) under Simpson+c* with suitable T0"
        ),
        "method": (
            "EvenCubicBSplineBasis(origin); exact poles+F lobe-aware; "
            "Simpson W_infty; M4=1.25*max|f4|; c*=(3d-1)/2"
        ),
        "result": {
            "geometry": {
                "L_g": L_g,
                "L_F": L_F,
                "h": h,
                "centers": centers,
                "d": d,
                "t_star": t_star,
                "T0": T0,
            },
            "c_star": c_star,
            "max_abs_psi_at_0": basis.max_abs_at_0(),
            "majorant": maj,
            "R_T0": R_T0,
            "probe": {
                "T0": T0_probe,
                "n_t": n_probe,
                "lambda_min": lmin_p,
                "eigenvalues": evals_p,
            },
            "assemblies": assemblies,
            "lambda_min_5e5": lmin,
            "tau": tau,
            "nt_star": nt_star,
            "replay_positive_under_declared_m4_at_1e5": margin_ok_1e5_under_declared_m4,
            "replay_positive_under_declared_m4_at_5e5": margin_ok_5e5_under_declared_m4,
            "replay_positive_under_declared_m4_at_2e6": margin_ok_2e6_under_declared_m4,
            "lower_at_2e6": (lmin - eps(bar)) if lmin > 0 else None,
            "compare_margin_c24_lmin": c24_lmin,
            "verdict": verdict,
        },
        "exactness": "exact_poles_F_origin_simpson_declared_M4",
        "authority": "None",
        "notes": "Origin-mode G16 only. Not RH.",
    }
    out = Path(__file__).resolve().parent / "exp_c031_origin_g16_cert_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "lmin": lmin,
                "T0": T0,
                "M4": M4,
                "c_star": c_star,
                "nt_star": nt_star,
                "margin_ok_5e5_under_declared_m4": margin_ok_5e5_under_declared_m4,
                "margin_ok_2e6_under_declared_m4": margin_ok_2e6_under_declared_m4,
                "lower_5e5": fine["lower"],
                "evals": fine["eigenvalues"],
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
