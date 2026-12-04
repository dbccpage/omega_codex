#!/usr/bin/env python3
"""
Cycle 5: Recipe A rebuild of valid finite W_N Gram at N=5.

AuthorityEffect: None
Exactness: float64 trap / mpmath W_infty — not interval-certified.
Does NOT certify continuum RH true or false.

Recipe A (support law):
  L_F = log N
  L_g = L_F / 2
  supp g subset [-L_g, L_g]  =>  supp F=g*g subset [-L_F, L_F]
  arith: n <= N only
  hatF(s) = hatg(s)*hatg(1-s)
  phi(t) = |hatg(1/2+it)|^2 = hatg_cos(t)^2 for real even g
  W_infty via spectral Psi integral on phi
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

# First 30 ordinates for optional zero-side spot check
GAMMAS_30 = [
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
]


class RecipeAModel:
    """Even C^2 B-spline g on [-L_g, L_g]; W_N via hatg product + |hatg|^2 arch."""

    def __init__(
        self,
        N: int = 5,
        M: int = 2,
        n_g: int = 1601,
        T_arch: float = 300.0,
        n_t: int = 4000,
    ):
        self.N = N
        self.M = M
        self.L_F = math.log(N)
        self.L_g = 0.5 * self.L_F
        self.basis = _bs.EvenCubicBSplineBasis(L=self.L_g, M=M)
        self.dim = self.basis.dim
        self.n_g = n_g
        self.T_arch = T_arch
        self.n_t = n_t
        self.xs = np.linspace(-self.L_g, self.L_g, n_g)
        self.dx = float(self.xs[1] - self.xs[0])
        # Precompute basis on grid: P[k,i] = psi_k(xs[i])
        self.P = np.zeros((self.dim, n_g), dtype=float)
        for k in range(self.dim):
            for i, x in enumerate(self.xs):
                self.P[k, i] = self.basis.psi(k, float(x))
        self.terms = c001.mangoldt_terms(N)
        # Cache Psi on t-grid for W_infty speed
        self._t_grid = np.linspace(0.0, T_arch, n_t + 1)
        self._psi_t = np.array([_arch.psi_density(float(t)) for t in self._t_grid])

    def g_grid(self, b: Sequence[float]) -> np.ndarray:
        bb = np.asarray(b, dtype=float)
        return bb @ self.P  # shape (n_g,)

    def hatg_s(self, g: np.ndarray, s: float) -> float:
        a = s - 0.5
        return float(np.trapezoid(g * np.exp(a * self.xs), self.xs))

    def hatg_cos(self, g: np.ndarray, t: float) -> float:
        return float(np.trapezoid(g * np.cos(t * self.xs), self.xs))

    def F_at(self, g: np.ndarray, x: float) -> float:
        """F(x) = int g(y) g(y-x) dy with g zero outside [-L_g,L_g]."""
        # Sample y on self.xs; g(y-x) by interpolation with zero exterior
        ys = self.xs
        ymx = ys - x
        # interpolate g at ymx
        g_shift = np.interp(ymx, ys, g, left=0.0, right=0.0)
        return float(np.trapezoid(g * g_shift, ys))

    def arith(self, g: np.ndarray) -> float:
        total = 0.0
        for n, _lam, coeff in self.terms:
            xn = math.log(n)
            if xn > self.L_F + 1e-12:
                continue
            Fn = self.F_at(g, xn)
            total += coeff * 2.0 * Fn  # F even
        return total

    def w_infty_from_g(self, g: np.ndarray) -> float:
        """W_infty = (1/pi) int_0^T Psi(t) |hatg_cos(t)|^2 dt."""
        phis = np.array([self.hatg_cos(g, float(t)) ** 2 for t in self._t_grid])
        integ = float(np.trapezoid(self._psi_t * phis, self._t_grid))
        return integ / math.pi

    def W_N(self, b: Sequence[float]) -> float:
        g = self.g_grid(b)
        h0 = self.hatg_s(g, 0.0)
        h1 = self.hatg_s(g, 1.0)
        # hatF(0)+hatF(1) = hatg(0)hatg(1) + hatg(1)hatg(0) = 2 hatg(0) hatg(1)
        poles = 2.0 * h0 * h1
        A = self.arith(g)
        W = self.w_infty_from_g(g)
        return poles - A + W

    def assemble_G(self) -> Tuple[List[List[float]], List[float], dict]:
        dim = self.dim
        e = [[1.0 if i == j else 0.0 for i in range(dim)] for j in range(dim)]
        We = [self.W_N(e[j]) for j in range(dim)]
        G = [[0.0] * dim for _ in range(dim)]
        for j in range(dim):
            G[j][j] = We[j]
        for j in range(dim):
            for k in range(j + 1, dim):
                b = [e[j][i] + e[k][i] for i in range(dim)]
                val = 0.5 * (self.W_N(b) - We[j] - We[k])
                G[j][k] = G[k][j] = val
        meta = {
            "N": self.N,
            "M": self.M,
            "L_F": self.L_F,
            "L_g": self.L_g,
            "h_basis": self.basis.h,
            "centers": self.basis.centers,
            "dim": dim,
            "recipe": "A",
            "T_arch": self.T_arch,
            "n_g": self.n_g,
            "n_t": self.n_t,
            "W_unit_vectors": We,
        }
        return G, We, meta

    def zero_side_check(self, b: Sequence[float], K: int = 30) -> dict:
        g = self.g_grid(b)
        Tval = self.W_N(b)
        phis = [self.hatg_cos(g, gam) ** 2 for gam in GAMMAS_30[:K]]
        zsum = 2.0 * sum(phis)
        # phi min on dense grid
        ts = np.linspace(0.0, 80.0, 801)
        pmin = min(self.hatg_cos(g, float(t)) ** 2 for t in ts)
        return {
            "T": Tval,
            "zero_sum_K": zsum,
            "K": K,
            "residual": Tval - zsum,
            "phi_min": pmin,
        }


def main() -> None:
    print("Recipe A model N=5 M=2 ...", flush=True)
    model = RecipeAModel(N=5, M=2, n_g=1601, T_arch=300.0, n_t=4000)
    print(
        f"L_g={model.L_g:.6f} L_F={model.L_F:.6f} centers={model.basis.centers}",
        flush=True,
    )
    print("Assembling G (polarization; several W_N evals)...", flush=True)
    G, We, meta = model.assemble_G()
    evals = c001.symmetric_eigenvalues(G)
    min_ev = min(evals)
    sign = (
        "negative"
        if min_ev < -1e-9
        else ("positive" if min_ev > 1e-9 else "near_zero")
    )
    # min eigenvector
    A = np.array(G, dtype=float)
    w, v = np.linalg.eigh(A)
    idx = int(np.argmin(w))
    bmin = v[:, idx]
    if bmin[0] < 0:
        bmin = -bmin
    # Zero-side checks: unit e0 and min eigen
    print("Zero-side spot checks...", flush=True)
    check_e0 = model.zero_side_check([1.0, 0.0, 0.0], K=30)
    check_min = model.zero_side_check(bmin.tolist(), K=30)
    # Also random positive combination
    check_pos = model.zero_side_check([1.0, 1.0, 1.0], K=30)

    result = {
        "id": "EXP-C005-RECIPE-A-W5-M2",
        "cycle": 5,
        "type": "finite_W_N",
        "N": 5,
        "M": 2,
        "recipe": "A",
        "hypothesis": (
            "Valid W_5 Gram under Recipe A (g on [-L_F/2,L_F/2], arith n<=5, "
            "hatF from hatg product, W_infty from |hatg|^2) has experimental sign(lambda_min)"
        ),
        "method": (
            "even cubic B-spline C2 on L_g=log(5)/2; polarization of W_5; "
            "no FFT-F path"
        ),
        "result": {
            "meta": meta,
            "G": G,
            "eigenvalues": evals,
            "min_eigenvalue": min_ev,
            "sign": sign,
            "min_eigenvector": bmin.tolist(),
            "W_unit_vectors": We,
            "zero_side_e0": check_e0,
            "zero_side_min_eigen": check_min,
            "zero_side_all_ones": check_pos,
            "recipe_A_compliance": {
                "L_g_equals_half_log_N": abs(model.L_g - 0.5 * math.log(5)) < 1e-15,
                "arith_cutoff_N": 5,
                "hatF_via_hatg_product": True,
                "phi_via_abs_hatg_sq": True,
                "no_fft_F_path": True,
            },
        },
        "exactness": "float64_trap_mpmath_Psi_no_interval_cert",
        "authority": "None",
        "notes": (
            "Valid finite W_5 discrete Gram under support law Recipe A. "
            "Positive lambda_min is NOT RH. Negative would be finite obstruction only "
            "with further admissibility/interval work. Zero-side residual diagnoses assembly."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c005_recipe_a_wn_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    summary = {
        "min_eigenvalue": min_ev,
        "sign": sign,
        "evals": evals,
        "W_units": We,
        "zero_e0": check_e0,
        "zero_min": check_min,
        "zero_ones": check_pos,
        "out": str(out),
    }
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
