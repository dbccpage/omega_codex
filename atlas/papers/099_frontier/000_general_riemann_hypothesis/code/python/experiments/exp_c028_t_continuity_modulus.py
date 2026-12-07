#!/usr/bin/env python3
"""
Cycle 28 (SL-01): Numerical checks for T continuity modulus.

AuthorityEffect: None
Verifies Psi majorant (Ψ★) and evaluates C(L) + optional |T|/||F||_C2 ratio.
Not RH; continuity ≠ positivity.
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
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402


def S_of_L(L: float) -> float:
    N = int(math.floor(math.exp(L)))
    s = 0.0
    for n, lam, lam_over_sqrt in c001.mangoldt_terms(max(N, 2)):
        if n > N:
            break
        s += lam_over_sqrt
    return s


def C_of_L(L: float) -> dict:
    I_psi = 4 * math.log(3) - 2 * math.log(2) + 12
    S = S_of_L(L)
    poles = 8 * math.sinh(L / 2)
    arith = 2 * S
    arch_c = (2 * L / math.pi) * I_psi
    return {
        "L": L,
        "S_L": S,
        "I_psi": I_psi,
        "poles": poles,
        "arith": arith,
        "arch": arch_c,
        "C_L": poles + arith + arch_c,
    }


def check_psi_majorant(t_max: float = 50.0, n: int = 20000) -> dict:
    ts = np.linspace(0.0, t_max, n)
    worst = 0.0
    worst_t = 0.0
    max_abs = 0.0
    for t in ts:
        p = arch.psi_density(float(t))
        maj = math.log(t + 2) + 6
        ratio = abs(p) / maj
        if ratio > worst:
            worst = ratio
            worst_t = float(t)
        max_abs = max(max_abs, abs(p))
    return {
        "t_max": t_max,
        "n": n,
        "max_abs_Psi": max_abs,
        "worst_ratio": worst,
        "worst_t": worst_t,
        "majorant_ok": worst < 1.0,
    }


def test_F_bump(L: float, x: float) -> float:
    """Even C^2-like bump ~ ((L^2-x^2)_+)^3  (C^2, not C^3); support in [-L,L]."""
    ax = abs(x)
    if ax >= L:
        return 0.0
    u = L * L - ax * ax
    return u ** 3


def F_C2_norm_bump(L: float, n: int = 20000) -> dict:
    """Crude grid estimate of ||F||_C2 for the bump (for ratio witness only)."""
    xs = np.linspace(-L, L, n)
    h = xs[1] - xs[0]
    F = np.array([test_F_bump(L, float(x)) for x in xs])
    # numerical derivatives
    Fp = np.gradient(F, h)
    Fpp = np.gradient(Fp, h)
    return {
        "F_inf": float(np.max(np.abs(F))),
        "Fp_inf": float(np.max(np.abs(Fp))),
        "Fpp_inf": float(np.max(np.abs(Fpp))),
        "C2": float(np.max(np.abs(F)) + np.max(np.abs(Fp)) + np.max(np.abs(Fpp))),
    }


def T_approx_bump(L: float, n_x: int = 4000, Tcut: float = 200.0, n_t: int = 8000) -> dict:
    """Approximate T(F) for bump F by trap integrals + exact finite Mangoldt."""
    # poles
    xs = np.linspace(-L, L, n_x + 1)
    hx = xs[1] - xs[0]
    Fv = np.array([test_F_bump(L, float(x)) for x in xs])
    hat0 = float(np.trapezoid(Fv * np.exp(-0.5 * xs), xs))
    hat1 = float(np.trapezoid(Fv * np.exp(0.5 * xs), xs))
    # arith
    N = int(math.floor(math.exp(L)))
    arith = 0.0
    for n, lam, los in c001.mangoldt_terms(max(N, 2)):
        if n > N:
            break
        # even: 2 F(log n) * los, los = lam/sqrt(n)
        arith += 2.0 * los * test_F_bump(L, math.log(n))
    # W_infty
    ts = np.linspace(0.0, Tcut, n_t + 1)
    phi = np.array(
        [
            2.0
            * float(
                np.trapezoid(
                    np.array([test_F_bump(L, float(x)) for x in np.linspace(0, L, 2001)])
                    * np.cos(t * np.linspace(0, L, 2001)),
                    np.linspace(0, L, 2001),
                )
            )
            for t in ts
        ]
    )
    psi = np.array([arch.psi_density(float(t)) for t in ts])
    W = float(np.trapezoid(phi * psi, ts) / math.pi)
    T = hat0 + hat1 - arith + W
    return {"hat0": hat0, "hat1": hat1, "arith": arith, "W_infty": W, "T": T, "Tcut": Tcut}


def main() -> None:
    psi_chk = check_psi_majorant()
    print("Psi majorant:", json.dumps(psi_chk, indent=2), flush=True)

    samples = {}
    for L in [math.log(5), math.log(16), math.log(64), 1.0, 2.0, 4.0]:
        samples[f"L={L:.6f}"] = C_of_L(L)
    print("C(L) samples:", json.dumps(samples, indent=2), flush=True)

    # Optional ratio on log5 bump
    L = math.log(5)
    norms = F_C2_norm_bump(L)
    print("Computing T approx for bump L=log5 ...", flush=True)
    Tdat = T_approx_bump(L)
    ratio = abs(Tdat["T"]) / norms["C2"] if norms["C2"] > 0 else None
    C = C_of_L(L)["C_L"]
    witness = {
        "L": L,
        "norms": norms,
        "T_approx": Tdat,
        "ratio_absT_over_C2": ratio,
        "C_L": C,
        "ratio_over_C_L": (ratio / C) if ratio is not None else None,
        "bound_holds_numerically": ratio is not None and ratio <= C,
    }
    print("witness:", json.dumps(witness, indent=2), flush=True)

    result = {
        "id": "EXP-C028-T-CONTINUITY-MODULUS",
        "cycle": 28,
        "type": "bridge_audit",
        "hypothesis": "Explicit C(L) bounds |T(F)| on V_L; Psi majorant holds numerically",
        "method": "Proof note SL-01; grid check Psi; bump T approx vs C(L)",
        "result": {
            "psi_majorant_check": psi_chk,
            "C_L_samples": samples,
            "I_psi_closed": 4 * math.log(3) - 2 * math.log(2) + 12,
            "bump_witness_log5": witness,
            "verdict": (
                "SL01_PROOF_CANDIDATE_PSI_MAJORANT_OK"
                if psi_chk["majorant_ok"]
                else "SL01_PSI_MAJORANT_FAIL"
            ),
        },
        "exactness": "analytic_estimates_plus_float_psi_check",
        "authority": "None",
        "notes": "Continuity modulus only. Not RH. Not positivity.",
    }
    out = Path(__file__).resolve().parent / "exp_c028_t_continuity_modulus_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps({"verdict": result["result"]["verdict"], "out": str(out)}, indent=2))


if __name__ == "__main__":
    main()
