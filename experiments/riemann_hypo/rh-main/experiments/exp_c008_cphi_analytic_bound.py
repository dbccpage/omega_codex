#!/usr/bin/env python3
"""
Cycle 8: analytic C_phi bound for Recipe A cubic B-splines; recompute residual budget.

AuthorityEffect: None
Does NOT certify continuum RH.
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
from typing import List

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import bspline_basis as bs  # noqa: E402


def h_recipe_A(N: int = 5, M: int = 2) -> float:
    L_g = 0.5 * math.log(N)
    return L_g / (M + 4)


def cphi_analytic(b1: float, t0: float, h: float) -> float:
    """
    C_phi <= ||b||_1^2 * 1024 / (t0^4 * h^6)
    from |sinc|<=1/|z| and z0 = t0*h/2.
    """
    return (b1 * b1) * 1024.0 / ((t0**4) * (h**6))


def cphi_sinc_sup_sample(b1: float, t0: float, h: float, n: int = 50000) -> float:
    """Numerical sup of analytic sinc bound (not the g-dependent phi) on [t0, 50*t0]."""
    ts = np.linspace(t0, 50 * t0, n)

    def bound_even(t: float) -> float:
        z = t * h / 2.0
        if abs(z) < 1e-15:
            s = 1.0
        else:
            s = abs(math.sin(z) / z)
        return 2.0 * h * (s**4)

    vals = [(b1 * bound_even(float(t))) ** 2 * (t**4) for t in ts]
    return float(max(vals))


def arch_tail_from_cphi(cphi: float, T: float, C0: float = 2.0) -> float:
    return (cphi / math.pi) * (math.log(T) + C0 + 1.0 / 3.0) / (3.0 * T**3)


def verify_sinc4(n_w: int = 40) -> dict:
    """Check Lemma 1 numerically."""
    us = np.linspace(-2.0, 2.0, 8001)
    B = np.array([bs.cubic_bspline_centered(float(u)) for u in us])
    errs = []
    for w in np.linspace(0.0, 20.0, n_w):
        num = float(np.trapezoid(B * np.cos(w * us), us))
        if abs(w) < 1e-15:
            sinc4 = 1.0
        else:
            z = w / 2.0
            sinc4 = (math.sin(z) / z) ** 4
        errs.append(abs(num - sinc4))
    return {"max_abs_err": max(errs), "mean_abs_err": float(np.mean(errs))}


def main() -> None:
    h = h_recipe_A(5, 2)
    t0 = 40.0
    T = 400.0
    d = 3

    # Load cycle-7 matrices if present
    c7_path = (
        Path(__file__).resolve().parent / "exp_c007_lambda_min_enclosure_g5_result.json"
    )
    c7 = json.loads(c7_path.read_text(encoding="utf-8"))
    G_h = np.array(c7["result"]["G_h"], dtype=float)
    G_c = np.array(c7["result"]["G_coarse"], dtype=float)
    lmin_h = float(np.min(np.linalg.eigvalsh(G_h)))
    delta_grid = float(np.max(np.abs(G_h - G_c)))

    sinc_check = verify_sinc4()

    cphi_b1 = cphi_analytic(1.0, t0, h)
    cphi_pol = cphi_analytic(2.0, t0, h)  # polarization e_j+e_k
    cphi_sinc_sup_b1 = cphi_sinc_sup_sample(1.0, t0, h)
    cphi_sinc_sup_b2 = cphi_sinc_sup_sample(2.0, t0, h)

    delta_T = arch_tail_from_cphi(cphi_pol, T)
    # cycle-7 numerical tight tail for comparison
    delta_T_c7 = float(c7["result"].get("delta_T_tight", float("nan")))

    u = 2.0**-52
    delta_rnd = d * u * (10.0 + float(np.linalg.norm(G_h, ord="fro")))
    delta_entry = delta_grid + delta_T + delta_rnd
    eps = d * delta_entry
    lower = lmin_h - eps
    upper = lmin_h + eps
    certified = lower > 0.0

    result = {
        "id": "EXP-C008-CPHI-ANALYTIC",
        "cycle": 8,
        "type": "numerical_replay_conditional_majorant",
        "N": 5,
        "M": 2,
        "hypothesis": (
            "Analytic C_phi from cubic B-spline sinc^4 FT replaces grid-max; "
            "residual budget still has lower bound >0"
        ),
        "method": (
            "Lemma: FT(B_3)=(sinc(w/2))^4; even psi bound 2h|sinc(th/2)|^4; "
            "C_phi <= ||b||_1^2 * 1024/(t0^4 h^6); arch tail integral"
        ),
        "result": {
            "h": h,
            "L_g": 0.5 * math.log(5),
            "t0": t0,
            "T_arch": T,
            "sinc4_check": sinc_check,
            "cphi_analytic_b1": cphi_b1,
            "cphi_analytic_pol_b1_2": cphi_pol,
            "cphi_sinc_envelope_sup_b1_sampled": cphi_sinc_sup_b1,
            "cphi_sinc_envelope_sup_b2_sampled": cphi_sinc_sup_b2,
            "formula": "C_phi <= ||b||_1^2 * 1024 / (t0^4 * h^6)",
            "delta_grid": delta_grid,
            "delta_T_analytic": delta_T,
            "delta_T_cycle7_grid_cphi": delta_T_c7,
            "delta_rnd": delta_rnd,
            "delta_entry": delta_entry,
            "eps_weyl": eps,
            "lambda_min_h": lmin_h,
            "enclosure": [lower, upper],
            "numerical_positivity_conditional_on_declared_m4_at_budget": certified,
            "verdict": (
                "NUMERICAL_POSITIVITY_WITH_ANALYTIC_CPHI_CONDITIONAL"
                if certified
                else "INCONCLUSIVE_WITH_ANALYTIC_CPHI"
            ),
            "comparison_cycle7_eps": float(c7["result"]["eps_weyl_entrywise"]),
            "comparison_cycle7_enclosure": c7["result"]["enclosure_entrywise"],
        },
        "exactness": "analytic_cphi_plus_comparative_delta_grid_semi_rigorous",
        "authority": "None",
        "notes": (
            "Analytic C_phi closes grid-max gap for arch tail. "
            "delta_grid still comparative. Not RH. Not full Arb formal proof."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c008_cphi_analytic_bound_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["result"], indent=2), flush=True)
    print("wrote", out, flush=True)


if __name__ == "__main__":
    main()
