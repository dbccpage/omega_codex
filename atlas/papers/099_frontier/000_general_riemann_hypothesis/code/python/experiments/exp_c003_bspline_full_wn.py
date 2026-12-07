#!/usr/bin/env python3
"""
Cycle 3: C^2 cubic B-spline even positive-type model; full G_N = H + G^infty at N=5.

AuthorityEffect: None
Exactness: float64 + mpmath spectral W_infty — not interval-certified.
Does NOT certify continuum RH true or false.

Compares sign(lambda_min(G)) under smoother basis vs Cycle-2 hat negativity.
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

import exp_c001_finite_wn as c001  # noqa: E402
import bspline_basis as _bs  # noqa: E402
import archimedean as _arch  # noqa: E402


def mat_add(A: List[List[float]], B: List[List[float]]) -> List[List[float]]:
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def build_psi_grid(basis: _bs.EvenCubicBSplineBasis, xs: np.ndarray) -> np.ndarray:
    """Psi[k, i] = psi_k(xs[i])."""
    dim = basis.dim
    n = len(xs)
    P = np.zeros((dim, n), dtype=float)
    for k in range(dim):
        for i, x in enumerate(xs):
            P[k, i] = basis.psi(k, float(x))
    return P


def conv_pair_grid(psi_j: np.ndarray, psi_k: np.ndarray, xs: np.ndarray) -> np.ndarray:
    """
    (psi_j * psi_k)(x) = int psi_j(y) psi_k(y-x) dy on the same grid via
    trapezoid using shift by sample index (xs uniform).
    """
    n = len(xs)
    dx = float(xs[1] - xs[0])
    # For each lag index corresponding to x = xs[i],
    # integrate psi_j[y] * psi_k[y-x] over y in xs.
    # y-x may leave the grid: use zero exterior (support in [-L,L]).
    out = np.zeros(n, dtype=float)
    # Map x -> sample offset: xs[i] = -L + i*dx, lag for xs[i] is i - (n//2) if centered
    # General: for target x = xs[ix], need psi_k at y - x.
    # Sample: for each iy, y=xs[iy], y-x = xs[iy]-xs[ix] = (iy-ix)*dx
    # index of y-x on grid: iy - ix + ... wait xs[iy]-xs[ix] = (iy-ix)*dx = xs[iy-ix] - xs[0] + xs[0]
    # xs[j] = xs[0] + j*dx, so y-x = xs[iy] - xs[ix] = (iy-ix)*dx = xs[iy-ix] - xs[0] + xs[0]
    # index j such that xs[j] = y-x: j = iy - ix  only if xs[0]=0... 
    # j = iy - ix  works when: xs[iy]-xs[ix] = xs[iy-ix] - xs[0]? 
    # xs[iy]-xs[ix]=(iy-ix)*dx; xs[iy-ix]=xs[0]+(iy-ix)*dx. Equal only if xs[0]=0.
    # Correct: y-x = xs[0] + (iy-ix)*dx + (xs[0]? no)
    # xs[iy] - xs[ix] = (iy-ix)*dx. Point with value (iy-ix)*dx relative to 0 is at index
    # j where xs[j] = (iy-ix)*dx, i.e. xs[0] + j*dx = (iy-ix)*dx => j = (iy-ix) - xs[0]/dx
    # Since xs[0] = -L and dx = 2L/(n-1), xs[0]/dx = -(n-1)/2.
    # j = iy - ix + (n-1)/2. For odd n, mid=(n-1)//2, j = iy - ix + mid.
    mid = (n - 1) // 2
    for ix in range(n):
        s = 0.0
        for iy in range(n):
            j = iy - ix + mid
            if 0 <= j < n:
                s += psi_j[iy] * psi_k[j]
        # trapezoid weights on endpoints
        # using uniform rectangle ~ dx * s with half endpoints of y-integral:
        # simpler: full trap over iy
        # Recompute with trap weights:
        out[ix] = s  # will scale below with proper trap
    # Proper trapezoid: redo with weights
    w = np.ones(n, dtype=float)
    w[0] = w[-1] = 0.5
    for ix in range(n):
        s = 0.0
        for iy in range(n):
            j = iy - ix + mid
            if 0 <= j < n:
                s += w[iy] * psi_j[iy] * psi_k[j]
        out[ix] = s * dx
    return out


def conv_pair_fft(psi_j: np.ndarray, psi_k: np.ndarray, dx: float) -> np.ndarray:
    """
    Circular-ish linear convolution via FFT with zero padding.
    Returns samples of (psi_j * psi_k) on the same x-grid length,
    using linear convolution then crop to original support window.
    """
    n = len(psi_j)
    Nfft = 1
    while Nfft < 2 * n:
        Nfft *= 2
    fj = np.fft.rfft(psi_j, Nfft)
    fk = np.fft.rfft(psi_k, Nfft)
    # correlation int f(y) g(y-x) dy = (f * g_rev)(x) with g_rev(u)=g(-u)
    # psi even => psi_k(-u)=psi_k(u), so conv = int f(y)g(y-x) = (f*g)(x) with standard conv?
    # Standard numpy convolve(f,g)(x) ~ int f(t) g(x-t) dt
    # We need int f(y) g(y-x) dy = int f(y) g(-(x-y)) dy = int f(y) g(x-y) dy since g even
    # = (f * g)(x). Yes for even g.
    conv_full = np.fft.irfft(fj * fk, Nfft) * dx
    # linear conv peak alignment: full length n+n-1, center at n-1
    # Map original grid index i (x = -L + i*dx) to conv index.
    # For two signals supported on same grid, conv at lag corresponding to
    # x=xs[i] should be at index (n-1) + (i - mid) in the full linear conv...
    mid = (n - 1) // 2
    # Full linear convolution indices 0..2n-2 correspond to lags from
    # xs[0]+xs[0] to xs[-1]+xs[-1] if using sum form for (f*g)(t)=int f(s)g(t-s)
    # lag t = xs[i] relative: use np.convolve for correctness
    full = np.convolve(psi_j, psi_k) * dx  # length 2n-1
    # full[k] ~ int at t = xs[0] + xs[0] + k*dx = -2L + k*dx
    # We want t = xs[i] = -L + i*dx => -2L + k*dx = -L + i*dx => k*dx = L + i*dx
    # k = L/dx + i = (n-1)/2 + i = mid + i
    out = np.zeros(n, dtype=float)
    for i in range(n):
        k = mid + i
        if 0 <= k < len(full):
            out[i] = full[k]
    return out


def assemble_quadratic_forms(
    basis: _bs.EvenCubicBSplineBasis,
    N: int,
    ngrid: int = 1201,
    T_arch: float = 300.0,
    n_t: int = 4000,
):
    L = basis.L
    dim = basis.dim
    xs = np.linspace(-L, L, ngrid)
    dx = float(xs[1] - xs[0])
    P = build_psi_grid(basis, xs)

    # Precompute convolution tensors C[j,k,:] = (psi_j * psi_k) on xs
    C = np.zeros((dim, dim, ngrid), dtype=float)
    for j in range(dim):
        for k in range(j, dim):
            cjk = conv_pair_fft(P[j], P[k], dx)
            C[j, k, :] = cjk
            C[k, j, :] = cjk

    terms = c001.mangoldt_terms(N)
    logn_list = [(n, coeff, math.log(n)) for n, _lam, coeff in terms]

    def F_from_b(b: Sequence[float]) -> np.ndarray:
        bb = np.asarray(b, dtype=float)
        # F = sum_{j,k} b_j b_k C_jk
        Fg = np.zeros(ngrid, dtype=float)
        for j in range(dim):
            for k in range(dim):
                Fg += bb[j] * bb[k] * C[j, k]
        return Fg

    def hatF_from_grid(Fg: np.ndarray, a: float) -> float:
        # int F(x) exp(a x) dx
        return float(np.trapezoid(Fg * np.exp(a * xs), xs))

    def arith_from_grid(Fg: np.ndarray) -> float:
        total = 0.0
        for n, coeff, xn in logn_list:
            if xn > L + 1e-12:
                continue
            # interpolate F at ±xn; F even => 2 F(xn)
            pos = (xn - (-L)) / (2 * L) * (ngrid - 1)
            i0 = int(math.floor(pos))
            i0 = max(0, min(ngrid - 2, i0))
            t = pos - i0
            Fn = (1 - t) * Fg[i0] + t * Fg[i0 + 1]
            total += coeff * 2.0 * Fn
        return total

    def R(b: Sequence[float]) -> float:
        Fg = F_from_b(b)
        return hatF_from_grid(Fg, -0.5) + hatF_from_grid(Fg, 0.5) - arith_from_grid(Fg)

    def W(b: Sequence[float]) -> float:
        Fg = F_from_b(b)
        return _arch.w_infty_even_grid(xs.tolist(), Fg.tolist(), T=T_arch, n_t=n_t)

    def assemble_quad(func) -> Tuple[List[List[float]], List[float]]:
        e = [[1.0 if i == j else 0.0 for i in range(dim)] for j in range(dim)]
        Fe = [func(e[j]) for j in range(dim)]
        G = [[0.0] * dim for _ in range(dim)]
        for j in range(dim):
            G[j][j] = Fe[j]
        for j in range(dim):
            for k in range(j + 1, dim):
                b = [e[j][i] + e[k][i] for i in range(dim)]
                val = 0.5 * (func(b) - Fe[j] - Fe[k])
                G[j][k] = G[k][j] = val
        return G, Fe

    H, R_units = assemble_quad(R)
    Ginf, W_units = assemble_quad(W)
    G = mat_add(H, Ginf)
    evals_H = c001.symmetric_eigenvalues(H)
    evals_Ginf = c001.symmetric_eigenvalues(Ginf)
    evals_G = c001.symmetric_eigenvalues(G)

    # Admissibility diagnostics: max |phi| negative part for unit vectors (should be ~0)
    def phi_min_for_b(b: Sequence[float], t_grid: np.ndarray) -> float:
        Fg = F_from_b(b)
        phis = []
        for t in t_grid:
            phis.append(float(np.trapezoid(Fg * np.cos(t * xs), xs)))
        return float(min(phis))

    t_grid = np.linspace(0, 40, 200)
    phi_mins = [phi_min_for_b(e, t_grid) for e in [[1.0 if i == j else 0.0 for i in range(dim)] for j in range(dim)]]

    return {
        "N": N,
        "M": basis.M,
        "L": L,
        "h": basis.h,
        "centers": basis.centers,
        "dim": dim,
        "ngrid": ngrid,
        "T_arch": T_arch,
        "n_t": n_t,
        "H": H,
        "R_unit_vectors": R_units,
        "eigenvalues_H": evals_H,
        "min_eigenvalue_H": min(evals_H),
        "G_infty": Ginf,
        "W_infty_unit_vectors": W_units,
        "eigenvalues_G_infty": evals_Ginf,
        "min_eigenvalue_G_infty": min(evals_Ginf),
        "G": G,
        "eigenvalues_G": evals_G,
        "min_eigenvalue_G": min(evals_G),
        "phi_min_unit_vectors": phi_mins,
        "mangoldt_terms": [{"n": n, "Lambda_over_sqrt": c} for n, c, _ in logn_list],
    }


def main() -> None:
    N = 5
    M = 2
    L = math.log(N)
    basis = _bs.EvenCubicBSplineBasis(L=L, M=M)
    print(
        f"Building B-spline full Gram N={N} M={M} L={L:.6f} h={basis.h:.6f} centers={basis.centers}",
        flush=True,
    )
    data = assemble_quadratic_forms(basis, N=N, ngrid=1201, T_arch=300.0, n_t=4000)
    minG = data["min_eigenvalue_G"]
    sign = (
        "negative"
        if minG < -1e-9
        else ("positive" if minG > 1e-9 else "near_zero")
    )
    # Compare to hat cycle-2
    hat_min_G = -0.49037984812905205
    verdict = (
        "negativity_persists"
        if minG < -1e-9
        else ("negativity_vanishes" if minG > 1e-9 else "near_zero_inconclusive")
    )
    result = {
        "id": "EXP-C003-W5-M2-BSPLINE",
        "cycle": 3,
        "type": "finite_W_N",
        "N": N,
        "M": M,
        "basis": "even_cubic_B_spline_C2",
        "hypothesis": (
            "Full finite Weil matrix G=H+G^infty on C^2 cubic B-spline even "
            "positive-type model at N=5,M=2; sign(lambda_min) vs hat-model negativity"
        ),
        "method": (
            "even cubic B-spline basis with 2h margin; FFT convolution F=g*g; "
            "spectral W_infty Psi=Re digamma(1/4+it/2)-log(pi); polarization"
        ),
        "result": {
            "centers": data["centers"],
            "h": data["h"],
            "eigenvalues_H": data["eigenvalues_H"],
            "min_eigenvalue_H": data["min_eigenvalue_H"],
            "eigenvalues_G_infty": data["eigenvalues_G_infty"],
            "min_eigenvalue_G_infty": data["min_eigenvalue_G_infty"],
            "W_infty_unit_vectors": data["W_infty_unit_vectors"],
            "R_unit_vectors": data["R_unit_vectors"],
            "eigenvalues_G": data["eigenvalues_G"],
            "min_eigenvalue_G": data["min_eigenvalue_G"],
            "sign_G": sign,
            "phi_min_unit_vectors": data["phi_min_unit_vectors"],
            "hat_cycle2_min_G": hat_min_G,
            "verdict_vs_hat": verdict,
            "H": data["H"],
            "G_infty": data["G_infty"],
            "G": data["G"],
            "T_arch": data["T_arch"],
            "ngrid": data["ngrid"],
            "mangoldt_terms": data["mangoldt_terms"],
        },
        "exactness": "float64_plus_mpmath_spectral_W_infty_no_interval_cert",
        "authority": "None",
        "notes": (
            "C^2 model upgrade for QA-04a. Finite obstruction only if negative; "
            "not continuum RH falsification. Hat DEAD_ROUTE only if verdict=negativity_vanishes."
        ),
    }
    out = Path(__file__).resolve().parent / "exp_c003_bspline_full_wn_result.json"
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(
        json.dumps(
            {
                "min_H": data["min_eigenvalue_H"],
                "min_Ginf": data["min_eigenvalue_G_infty"],
                "min_G": data["min_eigenvalue_G"],
                "sign_G": sign,
                "evals_G": data["eigenvalues_G"],
                "phi_mins": data["phi_min_unit_vectors"],
                "verdict_vs_hat": verdict,
                "out": str(out),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
