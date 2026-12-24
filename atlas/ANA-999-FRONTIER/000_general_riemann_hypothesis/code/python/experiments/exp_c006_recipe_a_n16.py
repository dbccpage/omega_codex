#!/usr/bin/env python3
"""
Cycle 6: Recipe A scale to N=16, dim M+1 >= 4.

AuthorityEffect: None
Exactness: float64 trap / mpmath Psi — not interval-certified.
Does NOT certify continuum RH true or false.

Recipe A: L_g = (1/2) log N, arith n<=N, hatF via hatg product, W_infty via |hatg|^2.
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

GAMMAS_40 = [
    14.134725141734693, 21.022039638771555, 25.010857580145688, 30.424876125859513,
    32.935061587739189, 37.586178158825671, 40.918719012147495, 43.327073280914999,
    48.005150881167159, 49.773832477672302, 52.970321477714460, 56.446247697063394,
    59.347044002602353, 60.831778524609809, 65.112544048081606, 67.079810529494173,
    69.546401711173979, 72.067157674481907, 75.704690699083933, 77.144840068874805,
    79.337375020249367, 82.910380854086030, 84.735492980517050, 87.425274613125229,
    88.809111207634465, 92.491899446562800, 94.651344040519812, 95.870634226365260,
    98.831194218193567, 101.31785100573139, 103.72553804047833, 105.44662305232609,
    107.16861118427640, 111.02953554316967, 111.87465917699298, 114.32022091545271,
    116.22668032085755, 118.79078286597621, 121.37012500242064, 122.94682929355258,
]


class RecipeAModelFast:
    """Vectorized Recipe A model for larger N / dim."""

    def __init__(
        self,
        N: int = 16,
        M: int = 3,
        n_g: int = 2001,
        T_arch: float = 350.0,
        n_t: int = 3500,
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
        self.P = np.zeros((self.dim, n_g), dtype=float)
        for k in range(self.dim):
            for i, x in enumerate(self.xs):
                self.P[k, i] = self.basis.psi(k, float(x))
        self.terms = c001.mangoldt_terms(N)
        self._t_grid = np.linspace(0.0, T_arch, n_t + 1)
        self._psi_t = np.array(
            [_arch.psi_density(float(t)) for t in self._t_grid], dtype=float
        )
        # cos(t_j * x_i): shape (n_t+1, n_g)
        self._cos = np.cos(np.outer(self._t_grid, self.xs))

    def g_grid(self, b: Sequence[float]) -> np.ndarray:
        return np.asarray(b, dtype=float) @ self.P

    def hatg_s(self, g: np.ndarray, s: float) -> float:
        a = s - 0.5
        return float(np.trapezoid(g * np.exp(a * self.xs), self.xs))

    def hatg_cos_vec(self, g: np.ndarray) -> np.ndarray:
        """hatg_cos(t_j) for all t on arch grid: trap over x of g(x) cos(t x)."""
        # (n_t+1,) = trap( cos[j,i] * g[i] )
        return np.trapezoid(self._cos * g[np.newaxis, :], self.xs, axis=1)

    def hatg_cos(self, g: np.ndarray, t: float) -> float:
        return float(np.trapezoid(g * np.cos(t * self.xs), self.xs))

    def F_at(self, g: np.ndarray, x: float) -> float:
        g_shift = np.interp(self.xs - x, self.xs, g, left=0.0, right=0.0)
        return float(np.trapezoid(g * g_shift, self.xs))

    def arith(self, g: np.ndarray) -> float:
        total = 0.0
        for n, _lam, coeff in self.terms:
            xn = math.log(n)
            if xn > self.L_F + 1e-12:
                continue
            total += coeff * 2.0 * self.F_at(g, xn)
        return total

    def w_infty_from_g(self, g: np.ndarray) -> float:
        hg = self.hatg_cos_vec(g)
        phi = hg * hg
        return float(np.trapezoid(self._psi_t * phi, self._t_grid) / math.pi)

    def W_N(self, b: Sequence[float]) -> dict:
        g = self.g_grid(b)
        h0 = self.hatg_s(g, 0.0)
        h1 = self.hatg_s(g, 1.0)
        poles = 2.0 * h0 * h1
        A = self.arith(g)
        W = self.w_infty_from_g(g)
        T = poles - A + W
        return {"T": T, "poles": poles, "arith": A, "W_infty": W}

    def assemble_G(self) -> Tuple[List[List[float]], List[float], dict]:
        dim = self.dim
        e = [[1.0 if i == j else 0.0 for i in range(dim)] for j in range(dim)]
        details = []
        We = []
        for j in range(dim):
            d = self.W_N(e[j])
            We.append(d["T"])
            details.append({"b": e[j], **d})
        G = [[0.0] * dim for _ in range(dim)]
        for j in range(dim):
            G[j][j] = We[j]
        for j in range(dim):
            for k in range(j + 1, dim):
                b = [e[j][i] + e[k][i] for i in range(dim)]
                d = self.W_N(b)
                val = 0.5 * (d["T"] - We[j] - We[k])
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
            "W_unit_details": details,
        }
        return G, We, meta

    def zero_side(self, b: Sequence[float], K: int = 40) -> dict:
        if type(K) is not int or not 0 <= K <= len(GAMMAS_40):
            raise ValueError(f"K must be an integer in [0, {len(GAMMAS_40)}]")
        g = self.g_grid(b)
        Tval = self.W_N(b)["T"]
        phis = [self.hatg_cos(g, gam) ** 2 for gam in GAMMAS_40[:K]]
        zsum = 2.0 * sum(phis)
        ts = np.linspace(0.0, 120.0, 600)
        pmin = min(float(self.hatg_cos(g, float(t)) ** 2) for t in ts)
        return {
            "T": Tval,
            "zero_sum_K": zsum,
            "K": K,
            "residual": Tval - zsum,
            "phi_min": pmin,
            "rel_residual": (Tval - zsum) / max(abs(Tval), 1e-30),
        }


def main() -> None:
    N, M = 16, 3  # dim = 4
    print(f"Recipe A N={N} M={M} ...", flush=True)
    model = RecipeAModelFast(N=N, M=M, n_g=2001, T_arch=350.0, n_t=3500)
    print(
        f"L_g={model.L_g:.6f} L_F={model.L_F:.6f} dim={model.dim} centers={model.basis.centers}",
        flush=True,
    )
    print("Assembling G...", flush=True)
    G, We, meta = model.assemble_G()
    evals = c001.symmetric_eigenvalues(G)
    min_ev = min(evals)
    sign = (
        "negative"
        if min_ev < -1e-9
        else ("positive" if min_ev > 1e-9 else "near_zero")
    )
    A = np.array(G, dtype=float)
    w, v = np.linalg.eigh(A)
    idx = int(np.argmin(w))
    bmin = v[:, idx]
    if bmin[np.argmax(np.abs(bmin))] < 0:
        bmin = -bmin
    print("Zero-side checks...", flush=True)
    z_e0 = model.zero_side([1.0] + [0.0] * (model.dim - 1), K=40)
    z_min = model.zero_side(bmin.tolist(), K=40)
    z_ones = model.zero_side([1.0] * model.dim, K=40)

    # Compare to N=5 cycle 5 scale
    n5_min = 0.00014703455284389066

    result = {
        "id": "EXP-C006-RECIPE-A-W16-M3",
        "cycle": 6,
        "type": "finite_W_N",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "Recipe A W_16 Gram (C2 B-spline dim>=4) has experimental sign(lambda_min); "
            "zero-side residual on min-eigen diagnoses assembly"
        ),
        "method": (
            "Recipe A: L_g=log(16)/2; even cubic B-spline M=3; hatg product; "
            "|hatg|^2 W_infty vectorized; polarization"
        ),
        "result": {
            "meta": meta,
            "G": G,
            "eigenvalues": evals,
            "min_eigenvalue": min_ev,
            "sign": sign,
            "min_eigenvector": bmin.tolist(),
            "W_unit_vectors": We,
            "zero_side_e0": z_e0,
            "zero_side_min_eigen": z_min,
            "zero_side_all_ones": z_ones,
            "compare_N5_min_eigenvalue": n5_min,
            "recipe_A_compliance": {
                "L_g_equals_half_log_N": abs(model.L_g - 0.5 * math.log(N)) < 1e-14,
                "arith_cutoff_N": N,
                "hatF_via_hatg_product": True,
                "phi_via_abs_hatg_sq": True,
                "dim_ge_4": model.dim >= 4,
            },
        },
        "exactness": "float64_trap_mpmath_Psi_no_interval_cert",
        "authority": "None",
        "notes": (
            "Finite W_16 probe only. Positive lambda_min is NOT RH. "
            "Negative with residual << |lambda_min| is finite obstruction candidate only."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c006_recipe_a_n16_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "min_eigenvalue": min_ev,
                "sign": sign,
                "evals": evals,
                "W_units": We,
                "zero_e0": z_e0,
                "zero_min": z_min,
                "zero_ones": z_ones,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
