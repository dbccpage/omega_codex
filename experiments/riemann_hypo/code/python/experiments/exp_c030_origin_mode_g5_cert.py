#!/usr/bin/env python3
"""
Cycle 30 (QA-20): Origin-mode Recipe A basis + G5 Simpson numerical margin (conditional majorants).

AuthorityEffect: None
Repairs g(0)=0 gap; re-checks G5 PSD under c* and declared M4. Not continuum RH.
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
from typing import List, Sequence, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402
import bspline_basis as bs  # noqa: E402
import exact_F as eF  # noqa: E402
import exact_poles as ep  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402
import exp_c024_simpson_g16_assembly as c024  # noqa: E402


def sinc4(z: float) -> float:
    if abs(z) < 1e-15:
        return 1.0
    return (math.sin(z) / z) ** 4


def hatg_cos(t: float, b: Sequence[float], centers: Sequence[float], h: float) -> float:
    """Critical-line cosine transform matching exact_poles.hat_psi for s=1/2+it."""
    s = 0.0
    for bk, c in zip(b, centers):
        sc = sinc4(t * h / 2.0)
        if abs(c) < 1e-14:
            s += bk * h * sc
        else:
            s += bk * 2.0 * h * math.cos(t * c) * sc
    return s


def phi_t(t: float, b: Sequence[float], centers: Sequence[float], h: float) -> float:
    v = hatg_cos(t, b, centers, h)
    return v * v


def phi_arr(
    ts: np.ndarray, b: Sequence[float], centers: Sequence[float], h: float
) -> np.ndarray:
    return np.array([phi_t(float(t), b, centers, h) for t in ts])


def W_infty_simpson(
    b: Sequence[float],
    centers: Sequence[float],
    h: float,
    ts: np.ndarray,
    psi: np.ndarray,
    ht: float,
) -> float:
    ph = phi_arr(ts, b, centers, h)
    return c024.simpson_integral(psi * ph, ht) / math.pi


def assemble_G(
    centers: Sequence[float],
    h: float,
    dim: int,
    terms: list,
    L_F: float,
    ts: np.ndarray,
    psi: np.ndarray,
    ht: float,
) -> Tuple[np.ndarray, List[float]]:
    e = np.eye(dim)
    We = []
    for j in range(dim):
        b = e[j].tolist()
        poles = ep.poles_even(b, centers, h)
        Ar = eF.arith_exact(b, centers, h, terms, L_F)
        W = W_infty_simpson(b, centers, h, ts, psi, ht)
        We.append(poles - Ar + W)
    G = np.zeros((dim, dim))
    for j in range(dim):
        G[j, j] = We[j]
    for j in range(dim):
        for k in range(j + 1, dim):
            b = (e[j] + e[k]).tolist()
            poles = ep.poles_even(b, centers, h)
            Ar = eF.arith_exact(b, centers, h, terms, L_F)
            W = W_infty_simpson(b, centers, h, ts, psi, ht)
            Tjk = poles - Ar + W
            G[j, k] = G[k, j] = 0.5 * (Tjk - We[j] - We[k])
    return G, We


def measure_M4(
    centers: Sequence[float], h: float, dim: int, T0: float, n_samp: int = 30000
) -> dict:
    # pol dirs: units + pairs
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

    ts = np.linspace(0.0, T0, n_samp)
    for t in ts:
        arch.psi_density(float(t))

    def max_f4(b):
        psi = np.array([arch.psi_density(float(t)) for t in ts])
        ph = phi_arr(ts, b, centers, h)
        f = psi * ph
        dt = float(ts[1] - ts[0])
        g = f
        for _ in range(4):
            g = np.gradient(g, dt)
        m = 20
        return float(np.max(np.abs(g[m:-m])))

    m4s = [max_f4(b) for b in dirs]
    max_m4 = max(m4s)
    return {
        "M4_samp_max": max_m4,
        "M4_declared": 1.25 * max_m4,
        "n_dirs": len(dirs),
        "n_samp": n_samp,
    }


def main() -> None:
    N, M_param = 5, 2
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    terms = c001.mangoldt_terms(N)
    T0 = 120.0

    results = {}
    for mode in ("margin", "origin"):
        print(f"\n===== mode={mode} =====", flush=True)
        basis = bs.EvenCubicBSplineBasis(L=L_g, M=M_param, mode=mode)
        h = basis.h
        centers = basis.centers
        d = basis.dim
        c_star = 0.5 * (3 * d - 1)
        t_star = 2.0 / h
        assert T0 >= t_star

        psi0 = [basis.psi(k, 0.0) for k in range(d)]
        max0 = basis.max_abs_at_0()
        print(f"dim={d} h={h:.6f} centers={centers}", flush=True)
        print(f"psi(0)={psi0} max|psi(0)|={max0:.6f}", flush=True)

        # sanity: hat_psi origin vs numerical integral for unit origin vector
        if mode == "origin":
            b0 = [1.0] + [0.0] * (d - 1)
            h0_exact = ep.hatg(0.0, b0, centers, h)
            # numerical trap hatg(0)=int g e^{-x/2}
            xs = np.linspace(-L_g, L_g, 8001)
            gxs = np.array([basis.eval_g(b0, float(x)) for x in xs])
            h0_num = float(np.trapezoid(gxs * np.exp(-0.5 * xs), xs))
            print(f"origin hatg(0) exact={h0_exact:.8f} num={h0_num:.8f}", flush=True)

        maj = measure_M4(centers, h, d, T0)
        M4 = maj["M4_declared"]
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

        def E_W(nt: int) -> float:
            n = nt if nt % 2 == 0 else nt + 1
            dt = T0 / n
            return (T0 * (dt**4) / 180.0) * M4 / math.pi + R_T0

        def eps(nt: int) -> float:
            return c_star * E_W(nt)

        # Assemble at n_t = 5e5 (and 1e5)
        assemblies = {}
        for n_t in [100_000, 500_000]:
            print(f"Assemble Simpson G5 mode={mode} n_t={n_t} ...", flush=True)
            t0 = time.time()
            ts, psi_grid, ht = c024.precompute_psi(T0, n_t)
            G, We = assemble_G(centers, h, d, terms, L_F, ts, psi_grid, ht)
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
                "eps_weyl": epw,
                "lower": lower,
                "upper": lmin + epw,
                "numerical_positivity_conditional_on_declared_m4": lower > 0 and lmin > 0,
                "W_units": We,
                "G": G.tolist(),
            }

        fine = assemblies["500000"]
        lmin = fine["lambda_min"]
        tau = abs(lmin) / 2.0 if lmin != 0 else 1e-20
        nt_star = None
        if lmin > 0:
            for n in range(2, 2_000_001, 2):
                if eps(n) <= tau:
                    nt_star = n
                    break

        results[mode] = {
            "mode": mode,
            "dim": d,
            "h": h,
            "centers": centers,
            "c_star": c_star,
            "psi_at_0": psi0,
            "max_abs_psi_at_0": max0,
            "meets_g0_neq_0": max0 > 1e-12,
            "majorant": maj,
            "R_T0": R_T0,
            "assemblies": assemblies,
            "nt_star": nt_star,
            "replay_positive_under_declared_m4_at_5e5": fine["numerical_positivity_conditional_on_declared_m4"],
            "lambda_min_5e5": lmin,
            "lower_5e5": fine["lower"],
            "eps_5e5": fine["eps_weyl"],
        }

    # Verdict
    origin = results["origin"]
    margin = results["margin"]
    if not origin["meets_g0_neq_0"]:
        verdict = "ORIGIN_MODE_INCOMPLETE"
    elif origin["replay_positive_under_declared_m4_at_5e5"]:
        verdict = "ORIGIN_MODE_G5_REPLAY_OK_CONDITIONAL"
    elif origin["lambda_min_5e5"] > 0:
        verdict = "ORIGIN_MODE_G5_CERT_FAIL"
    else:
        verdict = "ORIGIN_MODE_G5_CERT_FAIL"

    out_result = {
        "id": "EXP-C030-ORIGIN-MODE-G5-REPLAY_CONDITIONAL_M4",
        "cycle": 30,
        "type": "basis_repair_and_cert",
        "N": N,
        "M_param": M_param,
        "hypothesis": (
            "Origin generator repairs g(0)=0 gap; G5 remains numerical PSD margin (conditional majorants) under Simpson+c*"
        ),
        "method": (
            "EvenCubicBSplineBasis(mode=origin); hat_psi/F_exact lobe-aware; "
            "Simpson W_infty; M4=1.25*max|f^(4)|; c*=(3d-1)/2"
        ),
        "result": {
            "margin": {
                k: margin[k]
                for k in (
                    "dim",
                    "max_abs_psi_at_0",
                    "meets_g0_neq_0",
                    "c_star",
                    "M4_declared" if False else "lambda_min_5e5",
                    "lower_5e5",
                    "replay_positive_under_declared_m4_at_5e5",
                    "nt_star",
                )
            },
            "origin": {
                "dim": origin["dim"],
                "max_abs_psi_at_0": origin["max_abs_psi_at_0"],
                "meets_g0_neq_0": origin["meets_g0_neq_0"],
                "c_star": origin["c_star"],
                "M4_declared": origin["majorant"]["M4_declared"],
                "lambda_min_5e5": origin["lambda_min_5e5"],
                "lower_5e5": origin["lower_5e5"],
                "eps_5e5": origin["eps_5e5"],
                "evals_5e5": origin["assemblies"]["500000"]["eigenvalues"],
                "replay_positive_under_declared_m4_at_5e5": origin["replay_positive_under_declared_m4_at_5e5"],
                "nt_star": origin["nt_star"],
            },
            "compare": {
                "margin_lmin": margin["lambda_min_5e5"],
                "origin_lmin": origin["lambda_min_5e5"],
                "margin_dim": margin["dim"],
                "origin_dim": origin["dim"],
            },
            "full": results,
            "verdict": verdict,
        },
        "exactness": "exact_poles_F_origin_lobe_simpson_declared_M4",
        "authority": "None",
        "notes": "Origin mode G5 cert attempt. Not RH. SL-02 full G_N density unblocked structurally.",
    }
    # fix margin summary M4
    out_result["result"]["margin"] = {
        "dim": margin["dim"],
        "max_abs_psi_at_0": margin["max_abs_psi_at_0"],
        "meets_g0_neq_0": margin["meets_g0_neq_0"],
        "c_star": margin["c_star"],
        "M4_declared": margin["majorant"]["M4_declared"],
        "lambda_min_5e5": margin["lambda_min_5e5"],
        "lower_5e5": margin["lower_5e5"],
        "replay_positive_under_declared_m4_at_5e5": margin["replay_positive_under_declared_m4_at_5e5"],
        "nt_star": margin["nt_star"],
        "evals_5e5": margin["assemblies"]["500000"]["eigenvalues"],
    }

    out = Path(__file__).resolve().parent / "exp_c030_origin_mode_g5_cert_result.json"
    out.write_text(json.dumps(out_result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "origin": out_result["result"]["origin"],
                "margin": out_result["result"]["margin"],
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
