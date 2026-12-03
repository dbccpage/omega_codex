#!/usr/bin/env python3
"""
Cycle 25 (QA-18): Scale Simpson+c* Simpson replay stack to Recipe A G_32.

AuthorityEffect: None
Exact poles+F, Simpson W_infty, declared M4, c*=(3d-1)/2. Not continuum RH.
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
from typing import Dict, List, Sequence, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402
import exact_F as eF  # noqa: E402
import exact_poles as ep  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402
import exp_c024_simpson_g16_assembly as c024  # noqa: E402


def pol_dirs(dim: int) -> List[List[float]]:
    dirs: List[List[float]] = []
    for j in range(dim):
        e = [0.0] * dim
        e[j] = 1.0
        dirs.append(e)
    for j in range(dim):
        for k in range(j + 1, dim):
            e = [0.0] * dim
            e[j] = e[k] = 1.0
            dirs.append(e)
    return dirs


def max_f_deriv(
    b: Sequence[float],
    centers: Sequence[float],
    h: float,
    T0: float,
    order: int,
    n: int,
) -> float:
    ts = np.linspace(0.0, T0, n)
    f = np.array(
        [arch.psi_density(float(t)) * c024.phi_arr(np.array([t]), b, centers, h)[0] for t in ts]
    )
    # faster vectorized path
    return max_f_deriv_vec(b, centers, h, T0, order, n)


def max_f_deriv_vec(
    b: Sequence[float],
    centers: Sequence[float],
    h: float,
    T0: float,
    order: int,
    n: int,
) -> float:
    """Sampled finite-difference magnitude — NOT a supremum certificate.

    OMC PR #1975: 1.25 * this value is a *declared* majorant for Path B
    numerical replay only. See proof/m4_sampled_not_supremum.md and
    tests/test_m4_sampled_is_not_supremum.py.
    """
    ts = np.linspace(0.0, T0, n)
    # psi may be partially cached from previous calls
    psi = np.array([arch.psi_density(float(t)) for t in ts])
    ph = c024.phi_arr(ts, b, centers, h)
    f = psi * ph
    dt = float(ts[1] - ts[0])
    g = f
    for _ in range(order):
        g = np.gradient(g, dt)
    m = max(order * 4, 20)
    return float(np.max(np.abs(g[m:-m])))


def measure_M4(
    centers: Sequence[float],
    h: float,
    dim: int,
    T0: float,
    n_samp: int = 40000,
) -> Dict:
    dirs = pol_dirs(dim)
    print(f"Measuring M4 on {len(dirs)} dirs, n_samp={n_samp}, T0={T0} ...", flush=True)
    # warm psi cache on sample grid once
    ts = np.linspace(0.0, T0, n_samp)
    t0 = time.time()
    for i, t in enumerate(ts):
        arch.psi_density(float(t))
        if i > 0 and i % 20000 == 0:
            print(f"  psi warm {i}/{n_samp}", flush=True)
    print(f"  psi warm done ({time.time()-t0:.1f}s)", flush=True)

    m2_by, m4_by = {}, {}
    for i, b in enumerate(dirs):
        m2_by[str(i)] = max_f_deriv_vec(b, centers, h, T0, 2, n_samp)
        m4_by[str(i)] = max_f_deriv_vec(b, centers, h, T0, 4, n_samp)
        print(
            f"  dir {i}: M2={m2_by[str(i)]:.4e} M4={m4_by[str(i)]:.4e}",
            flush=True,
        )
    max_m2 = max(m2_by.values())
    max_m4 = max(m4_by.values())
    return {
        "m2_by_dir": m2_by,
        "m4_by_dir": m4_by,
        "M2_samp_max": max_m2,
        "M4_samp_max": max_m4,
        "M2_declared": 1.25 * max_m2,
        "M4_declared": 1.25 * max_m4,
        "M4_status": "DECLARED_FROM_SAMPLED_FD_NOT_SUPREMUM",
        "positivity_status": "NUMERICAL_POSITIVITY_CONDITIONAL_ON_DECLARED_M4",
        "n_samp": n_samp,
        "epistemic_note": (
            "IF M4_declared >= true sup |f^(4)| THEN Simpson remainder arithmetic applies; "
            "sampled FD does not prove the hypothesis of that implication."
        ),
    }


def run_config(N: int, M: int, T0: float = 200.0) -> Dict:
    d = M + 1
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    t_star = 2.0 / h
    assert T0 >= t_star, (T0, t_star)
    terms = c001.mangoldt_terms(N)
    c_star = 0.5 * (3 * d - 1)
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

    R_T0 = R8(T0)
    print(
        f"\n===== N={N} M={M} d={d} h={h:.6f} t*={t_star:.4f} c*={c_star} =====",
        flush=True,
    )

    maj = measure_M4(centers, h, d, T0, n_samp=40000)
    M4 = maj["M4_declared"]
    print(f"M4_decl={M4:.6e} M2_decl={maj['M2_declared']:.6e} R_T0={R_T0:.3e}", flush=True)

    def E_W(nt: int) -> float:
        n = nt if nt % 2 == 0 else nt + 1
        dt = T0 / n
        return (T0 * (dt**4) / 180.0) * M4 / math.pi + R_T0

    def eps(nt: int) -> float:
        return c_star * E_W(nt)

    # Assemble at progressive n_t
    assemblies = {}
    for n_t in [100_000, 500_000]:
        print(f"Assemble Simpson G n_t={n_t} ...", flush=True)
        t0 = time.time()
        ts, psi, ht = c024.precompute_psi(T0, n_t)
        G, We, _meta = c024.assemble_G_simpson(
            centers, h, d, terms, L_F, ts, psi, ht
        )
        evals = sorted(float(x) for x in np.linalg.eigvalsh(G))
        lmin = evals[0]
        epw = eps(n_t)
        lower = lmin - epw
        elapsed = time.time() - t0
        print(
            f"  lmin={lmin:.12e} eps={epw:.3e} lower={lower:.3e} cert={lower>0} ({elapsed:.1f}s)",
            flush=True,
        )
        print(f"  evals={evals}", flush=True)
        assemblies[str(n_t)] = {
            "n_t": n_t,
            "elapsed_s": elapsed,
            "G": G.tolist(),
            "W_units": We,
            "eigenvalues": evals,
            "lambda_min": lmin,
            "E_W": E_W(n_t),
            "eps_weyl": epw,
            "lower": lower,
            "upper": lmin + epw,
            "numerical_positivity_conditional_on_declared_m4": lower > 0 and lmin > 0,
        }

    # Use finest assembly for scheduling
    fine = assemblies["500000"]
    lmin = fine["lambda_min"]
    tau = abs(lmin) / 2.0 if lmin != 0 else 1e-20

    nt_star = None
    if lmin > 0:
        for n in range(2, 2_000_001, 2):
            if eps(n) <= tau:
                nt_star = n
                break
        if nt_star is None:
            # search higher
            lo, hi = 2_000_000, 200_000_000
            # binary with even only
            nt_star = first_feasible_panel(lambda mid: eps(mid) <= tau, lo, hi, step=2, label='C025:nt_star')

    bar = 2_000_000
    margin_ok_2e6_under_declared_m4 = lmin > 0 and (lmin - eps(bar)) > 0
    margin_ok_5e5_under_declared_m4 = fine["numerical_positivity_conditional_on_declared_m4"]
    margin_ok_1e5_under_declared_m4 = assemblies["100000"]["numerical_positivity_conditional_on_declared_m4"]

    if lmin <= 0:
        verdict = "FLOAT_LMIN_NONPOSITIVE"
    elif margin_ok_5e5_under_declared_m4:
        verdict = "SIMPSON_REPLAY_WITH_SAMPLED_M4_G32"
    elif margin_ok_2e6_under_declared_m4:
        verdict = "SIMPSON_REPLAY_WITH_SAMPLED_M4_G32_AT_2E6"
    elif nt_star is not None and nt_star <= bar:
        verdict = f"REPLAY_MARGIN_NT_STAR_{nt_star}_LE_2E6"
    elif nt_star is not None:
        verdict = f"NT_STAR_EXCEEDS_2E6_NT_STAR_{nt_star}"
    else:
        verdict = "INCONCLUSIVE"

    return {
        "N": N,
        "M": M,
        "d": d,
        "geometry": {
            "L_g": L_g,
            "L_F": L_F,
            "h": h,
            "centers": centers,
            "t_star": t_star,
            "T0": T0,
        },
        "c_star": c_star,
        "R_T0": R_T0,
        "K_tail": K_tail,
        "majorant": maj,
        "assemblies": assemblies,
        "lambda_min_5e5": lmin,
        "tau": tau,
        "nt_star": nt_star,
        "replay_positive_under_declared_m4_at_1e5": margin_ok_1e5_under_declared_m4,
        "replay_positive_under_declared_m4_at_5e5": margin_ok_5e5_under_declared_m4,
        "replay_positive_under_declared_m4_at_2e6": margin_ok_2e6_under_declared_m4,
        "lower_at_2e6": (lmin - eps(bar)) if lmin > 0 else None,
        "verdict": verdict,
    }


def main() -> None:
    # Primary: N=32 M=3 (C11 PSD float). Fallback M=5 only if M=3 nonpositive.
    results = {}
    r32m3 = run_config(32, 3, T0=200.0)
    results["N32_M3"] = r32m3

    if r32m3["lambda_min_5e5"] <= 0:
        print("M=3 nonpositive — trying M=5 ...", flush=True)
        results["N32_M5"] = run_config(32, 5, T0=200.0)
        primary = results["N32_M5"]
        primary_key = "N32_M5"
    else:
        primary = r32m3
        primary_key = "N32_M3"

    verdict = primary["verdict"]
    # normalize packet-facing verdict names
    if primary["replay_positive_under_declared_m4_at_5e5"] or primary["replay_positive_under_declared_m4_at_2e6"]:
        if "SIMPSON_REPLAY_WITH_SAMPLED_M4_G32" not in verdict:
            verdict = "SIMPSON_REPLAY_WITH_SAMPLED_M4_G32"

    out_result = {
        "id": "EXP-C025-SIMPSON-G32-REPLAY_CONDITIONAL_M4",
        "cycle": 25,
        "type": "numerical_replay_assembly_scale_conditional_m4",
        "hypothesis": (
            "C23-C24 Simpson+c* stack tests a positive conditional margin under declared M4 for Recipe A G_32 at practical n_t"
        ),
        "method": (
            "Exact poles+F; M4=1.25*max|f^(4)| pol.dirs; Simpson W_infty; "
            "c*=(3d-1)/2; eigvalsh"
        ),
        "result": {
            "configs": results,
            "primary": primary_key,
            "primary_summary": {
                "N": primary["N"],
                "M": primary["M"],
                "d": primary["d"],
                "c_star": primary["c_star"],
                "M4_declared": primary["majorant"]["M4_declared"],
                "lambda_min": primary["lambda_min_5e5"],
                "nt_star": primary["nt_star"],
                "replay_positive_under_declared_m4_at_5e5": primary["replay_positive_under_declared_m4_at_5e5"],
                "replay_positive_under_declared_m4_at_2e6": primary["replay_positive_under_declared_m4_at_2e6"],
                "evals_5e5": primary["assemblies"]["500000"]["eigenvalues"],
                "lower_5e5": primary["assemblies"]["500000"]["lower"],
                "eps_5e5": primary["assemblies"]["500000"]["eps_weyl"],
            },
            "verdict": verdict,
        },
        "exactness": "exact_poles_F_simpson_declared_M4_cstar",
        "authority": "None",
        "notes": "Finite G_32 only. Not RH.",
    }
    out = Path(__file__).resolve().parent / "exp_c025_simpson_g32_cert_result.json"
    out.write_text(json.dumps(out_result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "primary": primary_key,
                "summary": out_result["result"]["primary_summary"],
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
