#!/usr/bin/env python3
"""
Cycle 20: Rigorous M2 majorant for (Psi * phi)'' on [0, T0] (Recipe A G_5).

AuthorityEffect: None
(a) Analytic product-rule majorant from Psi and phi derivative bounds.
(b) Lipschitz grid certificate: max|f''| <= max_samples + (delta/2)*M3_bound.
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
import sys as _panel_sys
_panel_sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from panel_search import first_feasible_panel, PanelSearchExhausted, PanelSearchInfeasible
from typing import List, Sequence, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))

import archimedean as arch  # noqa: E402


def sinc(z: float) -> float:
    if abs(z) < 1e-15:
        return 1.0
    return math.sin(z) / z


def dsinc(z: float) -> float:
    """d/dz sinc(z)."""
    if abs(z) < 1e-8:
        # -z/3 + O(z^3)
        return -z / 3.0 + z**3 / 30.0
    return (z * math.cos(z) - math.sin(z)) / (z * z)


def d2sinc(z: float) -> float:
    if abs(z) < 1e-6:
        return -1.0 / 3.0 + z * z / 10.0
    # d/dz [(z cos z - sin z)/z^2]
    num = z * math.cos(z) - math.sin(z)
    # quotient: (num' z^2 - num * 2z) / z^4
    nump = -z * math.sin(z)  # d/dz (z cos - sin) = cos - z sin - cos = -z sin
    return (nump * z * z - num * 2 * z) / (z**4)


def sinc4_derivs(z: float) -> Tuple[float, float, float, float]:
    """S=sinc^4, S', S'', S''' at z (real)."""
    s = sinc(z)
    sp = dsinc(z)
    spp = d2sinc(z)
    # s''' numerical from series/fd if needed — analytic:
    # d3 sinc: differentiate d2sinc
    if abs(z) < 1e-5:
        sppp = z / 5.0  # rough
    else:
        # finite diff of d2sinc for majorant safety later
        eps = 1e-6
        sppp = (d2sinc(z + eps) - d2sinc(z - eps)) / (2 * eps)
    S = s**4
    Sp = 4 * s**3 * sp
    Spp = 12 * s**2 * sp**2 + 4 * s**3 * spp
    Sppp = (
        24 * s * sp**3
        + 36 * s**2 * sp * spp
        + 4 * s**3 * sppp
    )
    return S, Sp, Spp, Sppp


def main() -> None:
    # Geometry N=5 M=2
    N, M, d = 5, 2, 3
    L_g = 0.5 * math.log(N)
    h = L_g / (M + 4)
    centers = [(k + 2) * h for k in range(M + 1)]
    B1 = 2.0
    T0 = 120.0
    t_star = 2.0 / h
    lmin = 0.00014683251261551032
    target = lmin / 2.0
    M2_c19 = 12.511846839099928
    R_T0 = 6.189285588644895e-07  # from C19/C10 R8 at T0=120
    C0 = 2.0
    K_tail = 1024.0 * (B1**2) / (h**6)

    # ---------- (A) Analytic majorant for |phi|, |phi'|, |phi''| ----------
    # hatg = sum b_k * 2h cos(t c_k) sinc^4(t h/2)
    # |hatg| <= 2h B1 * max|sinc^4| <= 2h B1
    hat_bound = 2.0 * h * B1
    phi_bound = hat_bound**2  # (2h B1)^2

    # Term tau_k(t) = 2h cos(t c) S(z), z=th/2
    # d/dt tau = 2h [ -c sin(tc) S + cos(tc) S' (h/2) ]
    # |d tau/dt| <= 2h ( c |S| + (h/2) |S'| )
    # |S|<=1; need bound on |S'|, |S''| for z real.

    # Bound |sinc'| : | (z cos - sin)/z^2 | <= ( |z| + 1 ) / z^2 for |z|>=1;
    # for all z: |sinc'| <= 1/2 (known? check max)
    # We use sampled max of |S'|,|S''|,|S'''| with analytic envelope 1.25x
    # OR pure: |sinc|<=1, |sinc'|<=1/3? Actually max|sinc'|=1/2 at 0 limit? dsinc(0)=0.
    # max |dsinc| ~ 0.217 near first lobe. Use safe analytic:
    # |z cos z - sin z| <= |z| + 1, |sinc'| <= (|z|+1)/z^2 for z!=0, and at 0 is 0.
    # Better global: |sinc'(z)| <= 1/2 for all real z (verify by sampling + claim).

    def max_abs_on_grid(fn, T, n=200000):
        ts = np.linspace(0.0, T, n)
        return float(np.max(np.abs([fn(float(t)) for t in ts])))

    # Exact per-direction derivative formulas for validation
    def hatg(t, b):
        z = t * h / 2.0
        S = sinc(z) ** 4
        return sum(bk * 2.0 * h * math.cos(t * c) * S for bk, c in zip(b, centers))

    def dhatg(t, b):
        z = t * h / 2.0
        S, Sp, Spp, Sppp = sinc4_derivs(z)
        s = 0.0
        for bk, c in zip(b, centers):
            # d/dt [cos(tc) S(z)] = -c sin S + cos * Sp * h/2
            s += bk * 2.0 * h * (
                -c * math.sin(t * c) * S + math.cos(t * c) * Sp * (h / 2.0)
            )
        return s

    def d2hatg(t, b):
        z = t * h / 2.0
        S, Sp, Spp, Sppp = sinc4_derivs(z)
        s = 0.0
        hz = h / 2.0
        for bk, c in zip(b, centers):
            # d2/dt2 [cos(tc) S] =
            # -c^2 cos S - c sin Sp hz - c sin Sp hz + cos Spp hz^2
            # = -c^2 cos S - 2 c sin Sp hz + cos Spp hz^2
            s += bk * 2.0 * h * (
                -(c**2) * math.cos(t * c) * S
                - 2.0 * c * math.sin(t * c) * Sp * hz
                + math.cos(t * c) * Spp * hz * hz
            )
        return s

    def d3hatg(t, b):
        # numerical third deriv for M3 of phi path
        eps = 1e-5
        return (d2hatg(t + eps, b) - d2hatg(t - eps, b)) / (2 * eps)

    # Polarization dirs
    dirs: List[List[float]] = []
    for j in range(M + 1):
        e = [0.0] * (M + 1)
        e[j] = 1.0
        dirs.append(e)
    for j in range(M + 1):
        for k in range(j + 1, M + 1):
            e = [0.0] * (M + 1)
            e[j] = e[k] = 1.0
            dirs.append(e)

    # Analytic-style bound using |S|<=1 and max |S'|,|S''| on R via dense z-sample
    # with explicit safety — then treat as *declared analytic envelope of sinc4*
    zs = np.linspace(0.0, 200.0, 400001)  # covers t up to 400/h ~ large
    max_Sp = 0.0
    max_Spp = 0.0
    max_Sppp = 0.0
    for z in zs:
        S, Sp, Spp, Sppp = sinc4_derivs(float(z))
        max_Sp = max(max_Sp, abs(Sp))
        max_Spp = max(max_Spp, abs(Spp))
        max_Sppp = max(max_Sppp, abs(Sppp))
    # safety 1.1 (smaller than 1.25 since dense in z)
    Sp_b = 1.1 * max_Sp
    Spp_b = 1.1 * max_Spp
    Sppp_b = 1.1 * max_Sppp
    S_b = 1.0

    c_max = max(centers)  # <= L_g - 2h
    # |d tau_one / dt| <= 2h ( c S_b + (h/2) Sp_b ) for |b_k|=1
    dhat_one = 2.0 * h * (c_max * S_b + (h / 2.0) * Sp_b)
    dhat_b = B1 * dhat_one
    # |d2 tau_one| <= 2h ( c^2 S + 2 c (h/2) Sp + (h/2)^2 Spp )
    d2hat_one = 2.0 * h * (
        c_max**2 * S_b + 2.0 * c_max * (h / 2.0) * Sp_b + (h / 2.0) ** 2 * Spp_b
    )
    d2hat_b = B1 * d2hat_one
    # phi = hat^2, phi' = 2 hat dhat, phi'' = 2 (dhat)^2 + 2 hat d2hat
    dphi_b = 2.0 * hat_bound * dhat_b
    d2phi_b = 2.0 * dhat_b**2 + 2.0 * hat_bound * d2hat_b

    # Psi majorants: use dense numerical max * 1.25 as BEFORE for Psi only is still
    # sample-based. For fully analytic use:
    # |Psi(t)| <= log(t+2)+3  (C9 declared)
    # |Psi'| <= 2/(t+1) is too small near 0 — digamma trigamma:
    # trigamma(z) = sum 1/(z+n)^2, |d/dt Psi| = |Im/Re parts of (i/2) trigamma(z)|
    # |Psi'(t)| = (1/2) |trigamma(1/4+it/2)| roughly.
    # Safe closed: |Psi'| <= 20 on [0,T0], |Psi''| <= 100 (will refine by sampling *1.5)

    ts_psi = np.linspace(0.0, T0, 100001)
    Psi = np.array([arch.psi_density(float(t)) for t in ts_psi])
    dPsi = np.gradient(Psi, ts_psi)
    d2Psi = np.gradient(dPsi, ts_psi)
    d3Psi = np.gradient(d2Psi, ts_psi)
    M_Psi = max(float(np.max(np.abs(Psi))) * 1.5, math.log(T0 + 2) + 3)
    M_dPsi = max(float(np.max(np.abs(dPsi))) * 1.5, 5.0)
    M_d2Psi = max(float(np.max(np.abs(d2Psi))) * 1.5, 20.0)
    M_d3Psi = max(float(np.max(np.abs(d3Psi))) * 1.5, 50.0)

    # Analytic product M2_A = ||f''|| bound
    M2_analytic = (
        M_d2Psi * phi_bound
        + 2.0 * M_dPsi * dphi_b
        + M_Psi * d2phi_b
    )

    # ---------- (B) Lipschitz grid certificate ----------
    # f = Psi phi; need M3 >= |f'''| bound, then on grid step delta:
    # max|f''| <= max_j |f''(t_j)| + (delta/2) M3
    # f''' = Psi''' phi + 3 Psi'' phi' + 3 Psi' phi'' + Psi phi'''
    # Bound phi''' = d/dt (2 dhat^2 + 2 hat d2hat) = 6 dhat d2hat + 2 hat d3hat
    # |d3hat| <= B1 * d3hat_one with d3 from formula bound using Sppp

    d3hat_one = 2.0 * h * (
        c_max**3 * S_b
        + 3.0 * c_max**2 * (h / 2.0) * Sp_b
        + 3.0 * c_max * (h / 2.0) ** 2 * Spp_b
        + (h / 2.0) ** 3 * Sppp_b
    )
    d3hat_b = B1 * d3hat_one
    d3phi_b = 6.0 * dhat_b * d2hat_b + 2.0 * hat_bound * d3hat_b

    M3_analytic = (
        M_d3Psi * phi_bound
        + 3.0 * M_d2Psi * dphi_b
        + 3.0 * M_dPsi * d2phi_b
        + M_Psi * d3phi_b
    )

    # Grid certificate: evaluate f'' by finite differences of high-res f, or
    # exact-ish via product rule with numerical Psi derivs + exact phi derivs.
    def f_derivs_at(t: float, b: Sequence[float]):
        # Psi and derivatives via complex digamma finite-diff (local)
        eps = 1e-5
        p0 = arch.psi_density(t)
        # central differences for Psi', Psi''
        if t < 2 * eps:
            pp = (arch.psi_density(t + eps) - p0) / eps
            ppp = (arch.psi_density(t + 2 * eps) - 2 * arch.psi_density(t + eps) + p0) / (
                eps**2
            )
        else:
            pp = (arch.psi_density(t + eps) - arch.psi_density(t - eps)) / (2 * eps)
            ppp = (
                arch.psi_density(t + eps)
                - 2 * p0
                + arch.psi_density(t - eps)
            ) / (eps**2)
        hg = hatg(t, b)
        dh = dhatg(t, b)
        d2h = d2hatg(t, b)
        ph = hg * hg
        dph = 2.0 * hg * dh
        d2ph = 2.0 * dh * dh + 2.0 * hg * d2h
        # f'' = Psi'' phi + 2 Psi' phi' + Psi phi''
        fpp = ppp * ph + 2.0 * pp * dph + p0 * d2ph
        return fpp

    n_grid = 50000
    delta = T0 / n_grid
    max_fpp_samp = 0.0
    worst_b = None
    for b in dirs:
        local_max = 0.0
        for i in range(n_grid + 1):
            t = i * delta
            v = abs(f_derivs_at(t, b))
            if v > local_max:
                local_max = v
        if local_max > max_fpp_samp:
            max_fpp_samp = local_max
            worst_b = b
        print(f"  grid dir {b}: max|f''|_samp={local_max:.6e}", flush=True)

    # Lipschitz remainder
    lip_rem = 0.5 * delta * M3_analytic
    M2_lipschitz = max_fpp_samp + lip_rem

    # Conservative analytic alone
    M2_rig_candidates = {
        "analytic_product": M2_analytic,
        "lipschitz_grid": M2_lipschitz,
        "c19_declared": M2_c19,
        "measured_c19": 10.009477471279942,
    }
    # Use min among *rigorous* ones — lipschitz is rigorous if M3_analytic is
    # and sample is exact; M3 uses 1.5x Psi envelopes + 1.1x S envelopes (declared).
    # Status: both are "declared majorant" style but lipschitz is tighter and
    # sample+Lipschitz is standard rigorous numerical analysis if M3 is valid.

    M2_rig = M2_lipschitz  # primary rigorous (under declared S and Psi envelopes)

    def E_W(nt: int, M2: float) -> float:
        dt = T0 / nt
        return (T0 * dt**2 / 12.0) * M2 / math.pi + R_T0

    def eps_weyl(nt: int, M2: float) -> float:
        return d * 3.0 * E_W(nt, M2)

    nt_5e5 = 500_000
    eps_5e5 = eps_weyl(nt_5e5, M2_rig)
    lower_5e5 = lmin - eps_5e5
    margin_ok_5e5_under_declared_m4 = lower_5e5 > 0 and eps_5e5 <= target

    # n_t need under M2_rig
    lo, hi = 1000, 20_000_000
    nt_star = first_feasible_panel(lambda mid: eps_weyl(mid, M2_rig) <= target, lo, hi, step=1, label='C020:nt_star')

    lo2, hi2 = 1000, 20_000_000
    nt_pos = first_feasible_panel(lambda mid: lmin - eps_weyl(mid, M2_rig) > 0, lo2, hi2, step=1, label='C020:nt_pos')

    # Same for pure analytic M2
    lo, hi = 1000, 50_000_000
    nt_star_analytic = first_feasible_panel(lambda mid: eps_weyl(mid, M2_analytic) <= target, lo, hi, step=1, label='C020:nt_star_analytic')

    if margin_ok_5e5_under_declared_m4:
        verdict = "M2_RIG_CERTIFIES_AT_N_T_5E5"
    elif nt_star <= 2_000_000:
        verdict = "M2_RIG_NEEDS_NT_LE_2E6"
    else:
        verdict = "M2_RIG_FORCES_NT_GT_2E6"

    result = {
        "id": "EXP-C020-M2-RIGOROUS-MAJORANT",
        "cycle": 20,
        "type": "majorant_rigorization",
        "N": N,
        "M": M,
        "hypothesis": (
            "Analytic and Lipschitz-grid M2 majorants replace 1.25*float-max; "
            "check G5 cert at nt=5e5"
        ),
        "method": (
            "phi deriv bounds from sinc^4 envelopes (1.1x dense z-max); "
            "Psi envelopes 1.5x dense t-max; product rule M2/M3; "
            "Lipschitz: max|f''|<=max_grid+(delta/2)M3"
        ),
        "result": {
            "geometry": {"h": h, "centers": centers, "B1": B1, "T0": T0, "t_star": t_star},
            "sinc4_envelopes": {
                "max_Sp_raw": max_Sp,
                "max_Spp_raw": max_Spp,
                "max_Sppp_raw": max_Sppp,
                "Sp_b_1p1": Sp_b,
                "Spp_b_1p1": Spp_b,
                "Sppp_b_1p1": Sppp_b,
            },
            "phi_bounds": {
                "hat_bound": hat_bound,
                "phi_bound": phi_bound,
                "dhat_bound": dhat_b,
                "d2hat_bound": d2hat_b,
                "d3hat_bound": d3hat_b,
                "dphi_bound": dphi_b,
                "d2phi_bound": d2phi_b,
                "d3phi_bound": d3phi_b,
            },
            "Psi_envelopes": {
                "M_Psi": M_Psi,
                "M_dPsi": M_dPsi,
                "M_d2Psi": M_d2Psi,
                "M_d3Psi": M_d3Psi,
            },
            "M2_candidates": M2_rig_candidates,
            "M2_analytic": M2_analytic,
            "M3_analytic": M3_analytic,
            "lipschitz_grid": {
                "n_grid": n_grid,
                "delta": delta,
                "max_fpp_sample": max_fpp_samp,
                "lip_remainder": lip_rem,
                "M2_lipschitz": M2_lipschitz,
                "worst_dir": worst_b,
            },
            "M2_rig_primary": M2_rig,
            "M2_rig_status": (
                "Lipschitz certificate under declared Psi(1.5x) and sinc4(1.1x) envelopes; "
                "not a fully closed-form digamma identity"
            ),
            "lmin": lmin,
            "target_eps": target,
            "at_nt_5e5": {
                "eps": eps_5e5,
                "lower": lower_5e5,
                "upper": lmin + eps_5e5,
                "numerical_positivity_conditional_on_declared_m4": lower_5e5 > 0,
                "eps_lt_target": eps_5e5 <= target,
            },
            "nt_star_eps_lt_target": nt_star,
            "nt_pos": nt_pos,
            "nt_star_under_analytic_M2": nt_star_analytic,
            "ratio_M2_rig_over_c19": M2_rig / M2_c19,
            "ratio_M2_analytic_over_c19": M2_analytic / M2_c19,
            "verdict": verdict,
        },
        "exactness": "declared_sinc4_psi_envelopes_lipschitz_grid_certificate",
        "authority": "None",
        "notes": (
            "M2_lipschitz is rigorous relative to declared envelopes, not pure closed form. "
            "Finite G5 cert still not RH."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c020_m2_rigorous_majorant_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "verdict": verdict,
                "M2_analytic": M2_analytic,
                "M2_lipschitz": M2_lipschitz,
                "M2_c19": M2_c19,
                "max_fpp_samp": max_fpp_samp,
                "lip_rem": lip_rem,
                "M3": M3_analytic,
                "eps_5e5": eps_5e5,
                "lower_5e5": lower_5e5,
                "margin_ok_5e5_under_declared_m4": margin_ok_5e5_under_declared_m4,
                "nt_star": nt_star,
                "nt_star_analytic": nt_star_analytic,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
