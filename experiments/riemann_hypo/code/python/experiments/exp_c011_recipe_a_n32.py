#!/usr/bin/env python3
"""
Cycle 11: Recipe A float probe at N=32, dim M+1 >= 4, exact sinc^4 phi for W_infty.

AuthorityEffect: None
Exactness: float64; not interval-certified. Does NOT certify continuum RH.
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

GAMMAS_50 = [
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
    124.25681855434576, 127.51668387967158, 129.57870419995605, 131.08768853093265,
    133.49773720299758, 134.75650975337387, 138.11604205453344, 139.73620895212139,
    141.12370740402112, 143.11184580762063,
]


def sinc4(z: float) -> float:
    if abs(z) < 1e-15:
        return 1.0
    return (math.sin(z) / z) ** 4


class RecipeAExactPhi:
    """Recipe A with exact hatg_cos via sinc^4; trap for poles and arith."""

    def __init__(
        self,
        N: int = 32,
        M: int = 3,
        n_g: int = 2501,
        T_arch: float = 500.0,
        n_t: int = 5000,
    ):
        self.N = N
        self.M = M
        self.L_F = math.log(N)
        self.L_g = 0.5 * self.L_F
        self.basis = _bs.EvenCubicBSplineBasis(L=self.L_g, M=M)
        self.dim = self.basis.dim
        self.h = self.basis.h
        self.centers = list(self.basis.centers)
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
        # Precompute sinc4(t h / 2) and cos(t c_k) on t-grid
        th2 = self._t_grid * self.h / 2.0
        self._sinc4 = np.array(
            [1.0 if abs(z) < 1e-15 else (math.sin(z) / z) ** 4 for z in th2],
            dtype=float,
        )
        self._cos_tc = np.array(
            [[math.cos(float(t) * c) for c in self.centers] for t in self._t_grid],
            dtype=float,
        )  # (n_t+1, dim)

    def g_grid(self, b: Sequence[float]) -> np.ndarray:
        return np.asarray(b, dtype=float) @ self.P

    def hatg_s(self, g: np.ndarray, s: float) -> float:
        a = s - 0.5
        return float(np.trapezoid(g * np.exp(a * self.xs), self.xs))

    def hatg_cos_exact_vec(self, b: Sequence[float]) -> np.ndarray:
        """Exact hatg_cos(t_j) = sum_k b_k * 2 h cos(t c_k) sinc^4(t h / 2)."""
        bb = np.asarray(b, dtype=float)
        # (n_t+1,) 
        return 2.0 * self.h * self._sinc4 * (self._cos_tc @ bb)

    def hatg_cos_exact(self, b: Sequence[float], t: float) -> float:
        s = 0.0
        for bk, c in zip(b, self.centers):
            s += bk * 2.0 * self.h * math.cos(t * c) * sinc4(t * self.h / 2.0)
        return s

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

    def w_infty(self, b: Sequence[float]) -> float:
        hg = self.hatg_cos_exact_vec(b)
        phi = hg * hg
        return float(np.trapezoid(self._psi_t * phi, self._t_grid) / math.pi)

    def W_N(self, b: Sequence[float]) -> dict:
        g = self.g_grid(b)
        h0 = self.hatg_s(g, 0.0)
        h1 = self.hatg_s(g, 1.0)
        poles = 2.0 * h0 * h1
        A = self.arith(g)
        W = self.w_infty(b)
        return {"T": poles - A + W, "poles": poles, "arith": A, "W_infty": W}

    def assemble_G(self) -> Tuple[List[List[float]], List[float], dict]:
        dim = self.dim
        e = [[1.0 if i == j else 0.0 for i in range(dim)] for j in range(dim)]
        We = []
        details = []
        for j in range(dim):
            d = self.W_N(e[j])
            We.append(d["T"])
            details.append({"unit": j, **d})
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
            "h": self.h,
            "centers": self.centers,
            "dim": dim,
            "recipe": "A",
            "phi": "exact_sinc4",
            "T_arch": self.T_arch,
            "n_g": self.n_g,
            "n_t": self.n_t,
            "W_unit_details": details,
        }
        return G, We, meta

    def zero_side(self, b: Sequence[float], K: int = 50) -> dict:
        if type(K) is not int or not 0 <= K <= len(GAMMAS_50):
            raise ValueError(f"K must be an integer in [0, {len(GAMMAS_50)}]")
        Tval = self.W_N(b)["T"]
        phis = [self.hatg_cos_exact(b, gam) ** 2 for gam in GAMMAS_50[:K]]
        zsum = 2.0 * sum(phis)
        ts = np.linspace(0.0, 150.0, 800)
        pmin = min(self.hatg_cos_exact(b, float(t)) ** 2 for t in ts)
        return {
            "T": Tval,
            "zero_sum_K": zsum,
            "K": K,
            "residual": Tval - zsum,
            "phi_min": pmin,
            "rel_residual": (Tval - zsum) / max(abs(Tval), 1e-30),
        }


def main() -> None:
    N, M = 32, 3
    print(f"Recipe A N={N} M={M} exact sinc4 phi ...", flush=True)
    # Primary (finer)
    model = RecipeAExactPhi(N=N, M=M, n_g=2501, T_arch=500.0, n_t=5000)
    print(
        f"L_g={model.L_g:.6f} L_F={model.L_F:.6f} h={model.h:.6f} dim={model.dim}",
        flush=True,
    )
    print("Assembling G (fine)...", flush=True)
    G, We, meta = model.assemble_G()
    evals = sorted(c001.symmetric_eigenvalues(G))
    min_ev = evals[0]
    sign = (
        "negative"
        if min_ev < -1e-9
        else ("positive" if min_ev > 1e-9 else "near_zero")
    )
    A = np.array(G, dtype=float)
    w, v = np.linalg.eigh(A)
    bmin = v[:, int(np.argmin(w))]
    if bmin[np.argmax(np.abs(bmin))] < 0:
        bmin = -bmin

    print("Zero-side checks...", flush=True)
    z_e0 = model.zero_side([1.0] + [0.0] * (model.dim - 1), K=50)
    z_min = model.zero_side(bmin.tolist(), K=50)
    z_ones = model.zero_side([1.0] * model.dim, K=50)

    # Coarser assembly for grid sensitivity
    print("Assembling G (coarse)...", flush=True)
    model_c = RecipeAExactPhi(N=N, M=M, n_g=1201, T_arch=300.0, n_t=2500)
    G_c, We_c, _ = model_c.assemble_G()
    evals_c = sorted(c001.symmetric_eigenvalues(G_c))
    min_c = evals_c[0]
    delta_G = float(np.max(np.abs(np.array(G) - np.array(G_c))))
    residual_floor = max(
        abs(z_e0["residual"]), abs(z_min["residual"]), abs(z_ones["residual"])
    )
    obstruction = (min_ev < -1e-9) and (abs(z_min["residual"]) < 0.1 * abs(min_ev))

    result = {
        "id": "EXP-C011-RECIPE-A-W32-M3",
        "cycle": 11,
        "type": "finite_W_N",
        "N": N,
        "M": M,
        "recipe": "A",
        "hypothesis": (
            "Recipe A W_32 Gram (C2 B-spline dim>=4, exact sinc4 phi) "
            "experimental sign(lambda_min) with residual floor"
        ),
        "method": (
            "Recipe A L_g=log(32)/2; B-spline M=3; hatg product poles; "
            "arith n<=32; W_infty via exact 2h cos(tc) sinc^4 phi * Psi trap"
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
            "residual_floor": residual_floor,
            "grid_sensitivity": {
                "coarse_n_g": 1201,
                "coarse_T_arch": 300.0,
                "coarse_n_t": 2500,
                "coarse_min_eigenvalue": min_c,
                "coarse_eigenvalues": evals_c,
                "max_abs_G_diff": delta_G,
                "min_eigen_fine_minus_coarse": min_ev - min_c,
            },
            "compare_N5_min": 0.00014703455284389066,
            "compare_N16_min": 7.314768680464152e-08,
            "finite_obstruction_candidate": bool(obstruction),
            "recipe_A_compliance": {
                "L_g_equals_half_log_N": abs(model.L_g - 0.5 * math.log(N)) < 1e-14,
                "arith_cutoff_N": N,
                "hatF_via_hatg_product": True,
                "phi_exact_sinc4": True,
                "dim_ge_4": model.dim >= 4,
            },
        },
        "exactness": "float64_exact_sinc4_phi_trap_poles_arith_no_interval_cert",
        "authority": "None",
        "notes": (
            "Finite W_32 probe only. Positive lambda_min is NOT RH. "
            "Obstruction only if negative with residual << |lambda_min|."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c011_recipe_a_n32_result.json"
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
                "coarse_min": min_c,
                "delta_G": delta_G,
                "obstruction": obstruction,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
