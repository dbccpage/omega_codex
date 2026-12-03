#!/usr/bin/env python3
"""
Cycle 24 (QA-17): Assemble G_16 with Simpson W_infty + exact poles/F; check cert.

AuthorityEffect: None
Uses C23 M4/c* budget. Finite N=16 only — not continuum RH.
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
import exact_F as eF  # noqa: E402
import exact_poles as ep  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402


def sinc4_arr(z: np.ndarray) -> np.ndarray:
    out = np.empty_like(z, dtype=float)
    small = np.abs(z) < 1e-15
    out[small] = 1.0
    zs = z[~small]
    out[~small] = (np.sin(zs) / zs) ** 4
    return out


def hatg_cos_arr(
    t: np.ndarray, b: Sequence[float], centers: Sequence[float], h: float
) -> np.ndarray:
    s = np.zeros_like(t, dtype=float)
    for bk, c in zip(b, centers):
        s += bk * 2.0 * h * np.cos(t * c) * sinc4_arr(t * h / 2.0)
    return s


def phi_arr(
    t: np.ndarray, b: Sequence[float], centers: Sequence[float], h: float
) -> np.ndarray:
    v = hatg_cos_arr(t, b, centers, h)
    return v * v


def simpson_integral(y: np.ndarray, h: float) -> float:
    """Composite Simpson; len(y)=n+1 with n even."""
    n = len(y) - 1
    if n < 2 or n % 2 == 1:
        raise ValueError(f"need even panel count, got n={n}")
    # (h/3)*(y0 + 4 sum odd + 2 sum even interior + yn)
    s = y[0] + y[-1]
    s += 4.0 * float(np.sum(y[1:-1:2]))
    s += 2.0 * float(np.sum(y[2:-1:2]))
    return (h / 3.0) * s


def precompute_psi(T0: float, n_t: int) -> Tuple[np.ndarray, np.ndarray, float]:
    ts = np.linspace(0.0, T0, n_t + 1)
    h = T0 / n_t
    psi = np.empty(n_t + 1, dtype=float)
    t0 = time.time()
    for i, t in enumerate(ts):
        psi[i] = arch.psi_density(float(t))
        if i > 0 and i % 50000 == 0:
            print(f"  psi {i}/{n_t} ({time.time()-t0:.1f}s)", flush=True)
    print(f"  psi done n_t={n_t} in {time.time()-t0:.1f}s", flush=True)
    return ts, psi, h


def W_infty_simpson(
    b: Sequence[float],
    centers: Sequence[float],
    h_basis: float,
    ts: np.ndarray,
    psi: np.ndarray,
    ht: float,
) -> float:
    ph = phi_arr(ts, b, centers, h_basis)
    f = psi * ph
    return simpson_integral(f, ht) / math.pi


def assemble_G_simpson(
    centers: Sequence[float],
    h_basis: float,
    dim: int,
    terms: list,
    L_F: float,
    ts: np.ndarray,
    psi: np.ndarray,
    ht: float,
) -> Tuple[np.ndarray, List[float], List[dict]]:
    e = np.eye(dim)
    We = []
    meta = []
    for j in range(dim):
        b = e[j].tolist()
        poles = ep.poles_even(b, centers, h_basis)
        Ar = eF.arith_exact(b, centers, h_basis, terms, L_F)
        W = W_infty_simpson(b, centers, h_basis, ts, psi, ht)
        T = poles - Ar + W
        We.append(T)
        meta.append({"b": b, "poles": poles, "arith": Ar, "W_infty": W, "T": T})
    G = np.zeros((dim, dim))
    for j in range(dim):
        G[j, j] = We[j]
    for j in range(dim):
        for k in range(j + 1, dim):
            b = (e[j] + e[k]).tolist()
            poles = ep.poles_even(b, centers, h_basis)
            Ar = eF.arith_exact(b, centers, h_basis, terms, L_F)
            W = W_infty_simpson(b, centers, h_basis, ts, psi, ht)
            Tjk = poles - Ar + W
            G[j, k] = G[k, j] = 0.5 * (Tjk - We[j] - We[k])
            meta.append(
                {
                    "b": b,
                    "poles": poles,
                    "arith": Ar,
                    "W_infty": W,
                    "T": Tjk,
                    "entry": [j, k],
                }
            )
    return G, We, meta


def main() -> None:
    N, M, d = 16, 3, 4
    L_g = 0.5 * math.log(N)
    L_F = math.log(N)
    h_basis = L_g / (M + 4)
    centers = [(k + 2) * h_basis for k in range(M + 1)]
    terms = c001.mangoldt_terms(N)
    T0 = 200.0
    t_star = 2.0 / h_basis
    assert T0 >= t_star

    # C23 budget constants
    M4_decl = 1.266127e3
    c_star = 0.5 * (3 * d - 1)  # 5.5
    C0 = 2.0
    B1 = 2.0
    K_tail = 1024.0 * (B1**2) / (h_basis**6)

    def R8(T0_: float) -> float:
        I = (
            math.log(T0_) / (7 * T0_**7)
            + 1.0 / (49 * T0_**7)
            + C0 / (7 * T0_**7)
        )
        return (K_tail / math.pi) * I

    R_T0 = R8(T0)

    def E_W_simp(nt: int) -> float:
        n = nt if nt % 2 == 0 else nt + 1
        dt = T0 / n
        return (T0 * (dt**4) / 180.0) * M4_decl / math.pi + R_T0

    def eps_weyl(nt: int) -> float:
        return c_star * E_W_simp(nt)

    c21_lmin = 1.881e-07  # trap float reference

    # Run at certified budgets: nt_star, 1e5, 5e5
    schedules = [82718, 100_000, 500_000]
    assemblies = {}

    for n_t in schedules:
        if n_t % 2 == 1:
            n_t += 1
        print(f"=== Assemble G_16 Simpson n_t={n_t} T0={T0} ===", flush=True)
        t0 = time.time()
        ts, psi, ht = precompute_psi(T0, n_t)
        G, We, meta = assemble_G_simpson(
            centers, h_basis, d, terms, L_F, ts, psi, ht
        )
        evals = sorted(float(x) for x in np.linalg.eigvalsh(G))
        lmin = evals[0]
        epw = eps_weyl(n_t)
        lower = lmin - epw
        upper = lmin + epw
        elapsed = time.time() - t0
        cert = lower > 0
        print(
            f"  lmin={lmin:.12e} eps={epw:.3e} lower={lower:.3e} cert={cert} ({elapsed:.1f}s)",
            flush=True,
        )
        print(f"  evals={evals}", flush=True)
        assemblies[str(n_t)] = {
            "n_t": n_t,
            "T0": T0,
            "elapsed_s": elapsed,
            "G": G.tolist(),
            "W_units": We,
            "eigenvalues": evals,
            "lambda_min": lmin,
            "E_W": E_W_simp(n_t),
            "eps_weyl": epw,
            "lower": lower,
            "upper": upper,
            "numerical_positivity_conditional_on_declared_m4": cert,
            "delta_vs_c21_lmin": lmin - c21_lmin,
            "meta_count": len(meta),
        }

    # Primary verdict from n_t=5e5 (packet preferred), else best certifying
    primary_key = "500000" if "500000" in assemblies else max(assemblies.keys(), key=int)
    prim = assemblies[primary_key]
    if prim["numerical_positivity_conditional_on_declared_m4"]:
        verdict = "SIMPSON_REPLAY_WITH_SAMPLED_M4"
    elif any(a["numerical_positivity_conditional_on_declared_m4"] for a in assemblies.values()):
        verdict = "SIMPSON_REPLAY_WITH_SAMPLED_M4_AT_SUBSET_NT"
    elif prim["lambda_min"] > 0:
        verdict = "FLOAT_PSD_BUT_BUDGET_FAILS"
    else:
        verdict = "FLOAT_LMIN_NONPOSITIVE"

    result = {
        "id": "EXP-C024-SIMPSON-G16-ASSEMBLY",
        "cycle": 24,
        "type": "numerical_replay_assembly_conditional_m4",
        "N": N,
        "M": M,
        "d": d,
        "hypothesis": (
            "Simpson-assembled G_16 at certified n_t has lambda_min - eps > 0 "
            "under C23 M4 and c*=5.5"
        ),
        "method": (
            "Exact poles+F; composite Simpson W_infty on shared Psi grid; "
            "eps=c* E_W(M4); eigvalsh"
        ),
        "result": {
            "geometry": {
                "L_g": L_g,
                "L_F": L_F,
                "h": h_basis,
                "centers": centers,
                "t_star": t_star,
                "T0": T0,
            },
            "M4_declared": M4_decl,
            "c_star": c_star,
            "R_T0": R_T0,
            "c21_trap_lambda_min": c21_lmin,
            "assemblies": assemblies,
            "primary_n_t": int(primary_key),
            "primary": {
                "lambda_min": prim["lambda_min"],
                "eps_weyl": prim["eps_weyl"],
                "lower": prim["lower"],
                "upper": prim["upper"],
                "numerical_positivity_conditional_on_declared_m4": prim["numerical_positivity_conditional_on_declared_m4"],
                "eigenvalues": prim["eigenvalues"],
            },
            "verdict": verdict,
        },
        "exactness": "exact_poles_F_simpson_declared_M4_cstar",
        "authority": "None",
        "notes": (
            "Finite G_16 Simpson assembly + a priori budget. Not RH. "
            "M4 remains declared 1.25x FD envelope from C23."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c024_simpson_g16_assembly_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "primary_n_t": int(primary_key),
                "lmin": prim["lambda_min"],
                "eps": prim["eps_weyl"],
                "lower": prim["lower"],
                "cert": prim["numerical_positivity_conditional_on_declared_m4"],
                "evals": prim["eigenvalues"],
                "delta_c21": prim["delta_vs_c21_lmin"],
                "all_certs": {k: v["numerical_positivity_conditional_on_declared_m4"] for k, v in assemblies.items()},
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
