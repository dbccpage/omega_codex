#!/usr/bin/env python3
"""
Cycle 4: zero-side audit of B-spline min-eigen direction F_b.

AuthorityEffect: None
Exactness: float64 + mpmath W_infty; known ordinates as floats — not a proof.
Does NOT certify continuum RH true or false.

Compares T(F_b) to 2 * sum_{k=1..K} phi(gamma_k) and checks phi>=0 on a t-grid.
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
from typing import List, Sequence, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))
sys.path.insert(0, str(ROOT / "src"))

import archimedean as _arch  # noqa: E402
import bspline_basis as _bs  # noqa: E402
import exp_c001_finite_wn as c001  # noqa: E402
from exp_c003_bspline_full_wn import (  # noqa: E402
    build_psi_grid,
    conv_pair_fft,
)

# First 60 nontrivial ordinates of zeta (positive imag parts), high-precision tables
# Source class: Odlyzko / LMFDB standard values (float64 sufficient for this audit scale)
GAMMAS_60: List[float] = [
    14.134725141734693,
    21.022039638771555,
    25.010857580145688,
    30.424876125859513,
    32.935061587739189,
    37.586178158825671,
    40.918719012147495,
    43.327073280914999,
    48.005150881167159,
    49.773832477672302,
    52.970321477714460,
    56.446247697063394,
    59.347044002602353,
    60.831778524609809,
    65.112544048081606,
    67.079810529494173,
    69.546401711173979,
    72.067157674481907,
    75.704690699083933,
    77.144840068874805,
    79.337375020249367,
    82.910380854086030,
    84.735492980517050,
    87.425274613125229,
    88.809111207634465,
    92.491899446562800,
    94.651344040519812,
    95.870634226365260,
    98.831194218193567,
    101.31785100573139,
    103.72553804047833,
    105.44662305232609,
    107.16861118427640,
    111.02953554316967,
    111.87465917699298,
    114.32022091545271,
    116.22668032085755,
    118.79078286597621,
    121.37012500242064,
    122.94682929355258,
    124.25681855434576,
    127.51668387967158,
    129.57870419995605,
    131.08768853093265,
    133.49773720299758,
    134.75650975337387,
    138.11604205453344,
    139.73620895212139,
    141.12370740402112,
    143.11184580762063,
    146.00098748271007,
    147.42276534255960,
    150.05352042078480,
    150.92525761224146,
    153.02469381120160,
    156.11290929423788,
    157.59759181760233,
    158.84998817142050,
    161.18896413759600,
    163.03070968718194,
]


def load_min_eigenvector(G: List[List[float]]) -> Tuple[np.ndarray, float]:
    A = np.array(G, dtype=float)
    w, v = np.linalg.eigh(A)
    idx = int(np.argmin(w))
    b = v[:, idx]
    # orient for reproducibility
    if b[0] < 0:
        b = -b
    return b, float(w[idx])


def build_F_from_b(
    basis: _bs.EvenCubicBSplineBasis,
    b: Sequence[float],
    ngrid: int = 1601,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    L = basis.L
    dim = basis.dim
    xs = np.linspace(-L, L, ngrid)
    dx = float(xs[1] - xs[0])
    P = build_psi_grid(basis, xs)
    C = np.zeros((dim, dim, ngrid), dtype=float)
    for j in range(dim):
        for k in range(j, dim):
            cjk = conv_pair_fft(P[j], P[k], dx)
            C[j, k, :] = cjk
            C[k, j, :] = cjk
    bb = np.asarray(b, dtype=float)
    Fg = np.zeros(ngrid, dtype=float)
    for j in range(dim):
        for k in range(dim):
            Fg += bb[j] * bb[k] * C[j, k]
    return xs, Fg, P


def hatF(xs: np.ndarray, Fg: np.ndarray, s: float) -> float:
    a = s - 0.5
    return float(np.trapezoid(Fg * np.exp(a * xs), xs))


def phi_t(xs: np.ndarray, Fg: np.ndarray, t: float) -> float:
    return float(np.trapezoid(Fg * np.cos(t * xs), xs))


def arith_sum(xs: np.ndarray, Fg: np.ndarray, N: int, L: float) -> float:
    terms = c001.mangoldt_terms(N)
    ngrid = len(xs)
    total = 0.0
    for n, _lam, coeff in terms:
        xn = math.log(n)
        if xn > L + 1e-12:
            continue
        pos = (xn - (-L)) / (2 * L) * (ngrid - 1)
        i0 = int(math.floor(pos))
        i0 = max(0, min(ngrid - 2, i0))
        tt = pos - i0
        Fn = (1 - tt) * Fg[i0] + tt * Fg[i0 + 1]
        total += coeff * 2.0 * Fn
    return total


def phi_of_g_squared(P: np.ndarray, b: Sequence[float], xs: np.ndarray, t: float) -> float:
    """phi_F(t) should equal |hat g(t)|^2 for F=g*g, g=sum b_k psi_k (even)."""
    bb = np.asarray(b, dtype=float)
    g_hat = 0.0
    for k in range(len(bb)):
        g_hat += bb[k] * float(np.trapezoid(P[k] * np.cos(t * xs), xs))
    return g_hat * g_hat


def main() -> None:
    N = 5
    M = 2
    L = math.log(N)
    basis = _bs.EvenCubicBSplineBasis(L=L, M=M)

    # Load G from cycle-3 result
    c3_path = Path(__file__).resolve().parent / "exp_c003_bspline_full_wn_result.json"
    c3 = json.loads(c3_path.read_text(encoding="utf-8"))
    G = c3["result"]["G"]
    b, lam = load_min_eigenvector(G)
    print(f"min-eigenvalue={lam:.12e}", flush=True)
    print(f"b={b.tolist()}", flush=True)

    ngrid = 1601
    xs, Fg, P = build_F_from_b(basis, b, ngrid=ngrid)
    h0 = hatF(xs, Fg, 0.0)
    h1 = hatF(xs, Fg, 1.0)
    A = arith_sum(xs, Fg, N, L)
    print("Computing W_infty...", flush=True)
    W = _arch.w_infty_even_grid(xs.tolist(), Fg.tolist(), T=400.0, n_t=6000)
    Tval = h0 + h1 - A + W

    # Zero side: 2 * sum phi(gamma_k) for first K (both conjugates)
    K = 60
    gammas = GAMMAS_60[:K]
    phis_gamma = [phi_t(xs, Fg, g) for g in gammas]
    # also via |hat g|^2 as cross-check
    phis_g2 = [phi_of_g_squared(P, b, xs, g) for g in gammas]
    zero_sum = 2.0 * sum(phis_gamma)
    zero_sum_g2 = 2.0 * sum(phis_g2)

    # Partial sums
    partial = []
    acc = 0.0
    for i, (g, p) in enumerate(zip(gammas, phis_gamma), start=1):
        acc += 2.0 * p
        if i in (5, 10, 20, 30, 40, 50, 60):
            partial.append({"K": i, "sum": acc, "residual_T_minus_sum": Tval - acc})

    # phi positivity on dense grid
    t_grid = np.linspace(0.0, 200.0, 4001)
    phis_grid = np.array([phi_t(xs, Fg, float(t)) for t in t_grid])
    phis_g2_grid = np.array([phi_of_g_squared(P, b, xs, float(t)) for t in t_grid])
    phi_min = float(phis_grid.min())
    phi_min_g2 = float(phis_g2_grid.min())
    phi_at0 = float(phis_grid[0])
    neg_frac = float(np.mean(phis_grid < -1e-12))

    residual = Tval - zero_sum
    residual_g2 = Tval - zero_sum_g2

    # Consistency verdict
    if abs(residual) < 5e-3 and phi_min_g2 >= -1e-10 and Tval < 0:
        verdict = "consistent_negative_T_with_zeros"  # would be extraordinary if true at this scale
    elif abs(residual) < 5e-3 and phi_min_g2 >= -1e-10 and Tval >= 0:
        verdict = "consistent_nonneg_T"
    elif abs(residual) >= 5e-3 or phi_min < -1e-6:
        verdict = "model_or_quadrature_defect"
    else:
        verdict = "inconclusive"

    # More refined: if |hat g|^2 is cleanly nonnegative but F-grid phi dips, blame F-grid FFT
    if phi_min_g2 >= -1e-12 and phi_min < -1e-6:
        defect_class = "F_grid_phi_vs_hatg2_mismatch"
    elif phi_min_g2 < -1e-8:
        defect_class = "hatg2_negative_unexpected"
    elif abs(residual) > 1e-2:
        defect_class = "large_T_vs_zeros_residual"
    else:
        defect_class = "small_residual_or_ok"

    result = {
        "id": "EXP-C004-ZERO-SIDE-BSPLINE-MIN",
        "cycle": 4,
        "type": "bridge_audit",
        "N": N,
        "M": M,
        "hypothesis": (
            "For B-spline min-eigen F_b, T(F_b) should match 2*sum phi(gamma) "
            "if explicit formula + RH-on-known-zeros hold; residual diagnoses model"
        ),
        "method": (
            "rebuild F_b from eigh(G); spectral W_infty; arith up to N=5; "
            "first 60 Odlyzko ordinates; phi via F-grid and |hat g|^2"
        ),
        "result": {
            "b": b.tolist(),
            "lambda_min_G": lam,
            "hatF0": h0,
            "hatF1": h1,
            "arith": A,
            "W_infty": W,
            "T": Tval,
            "K": K,
            "zero_sum_2sum_phi_Fgrid": zero_sum,
            "zero_sum_2sum_abs_hatg2": zero_sum_g2,
            "residual_T_minus_Fgrid": residual,
            "residual_T_minus_hatg2": residual_g2,
            "partial_sums": partial,
            "phi_min_Fgrid_t0_200": phi_min,
            "phi_min_hatg2_t0_200": phi_min_g2,
            "phi_at_0": phi_at0,
            "neg_frac_Fgrid": neg_frac,
            "phi_at_first5_gammas_Fgrid": phis_gamma[:5],
            "phi_at_first5_gammas_hatg2": phis_g2[:5],
            "defect_class": defect_class,
            "verdict": verdict,
        },
        "exactness": "float64_known_ordinates_mpmath_W_infty",
        "authority": "None",
        "notes": (
            "Not RH falsification. Large residual or phi defect => model/quadrature issue. "
            "Consistent T<0 with phi>=0 and small residual would escalate finite obstruction "
            "under explicit-formula consistency still short of continuum RH false."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c004_zero_side_audit_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result["result"], indent=2), flush=True)
    print("wrote", out, flush=True)


if __name__ == "__main__":
    main()
