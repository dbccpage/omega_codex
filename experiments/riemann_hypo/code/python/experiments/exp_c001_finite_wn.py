#!/usr/bin/env python3
"""
Cycle 1: smallest finite Weil arithmetic residual on hat basis.

AuthorityEffect: None
Exactness: arithmetic residual R_N(c) = c^T (G0+G1 - Garith) c without W_infty.
Does NOT certify continuum RH true or false.

Fourier convention (playpen):
  hatF(s) = int F(x) exp((s-1/2)x) dx
For even F and s=0: hatF(0) = int F(x) e^{-x/2} dx
For s=1: hatF(1) = int F(x) e^{x/2} dx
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
from dataclasses import dataclass
from pathlib import Path
from typing import List, Sequence, Tuple

# --- primes / von Mangoldt ---


def primes_upto(n: int) -> List[int]:
    if n < 2:
        return []
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            step = p
            start = p * p
            for k in range(start, n + 1, step):
                sieve[k] = False
    return [i for i, v in enumerate(sieve) if v]


def mangoldt_terms(N: int) -> List[Tuple[int, float, float]]:
    """Return list of (n, Lambda(n), Lambda(n)/sqrt(n)) for 2 <= n <= N with Lambda(n)>0."""
    primes = primes_upto(N)
    out: List[Tuple[int, float, float]] = []
    for p in primes:
        m = 1
        pk = p
        while pk <= N:
            # Lambda(p^m) = log p
            lam = math.log(p)
            out.append((pk, lam, lam / math.sqrt(pk)))
            m += 1
            pk = p**m
    out.sort(key=lambda t: t[0])
    return out


# --- even hat basis on [0, L], L = log N ---


@dataclass
class HatBasis:
    L: float
    M: int  # number of positive nodes; dim = M+1

    def nodes(self) -> List[float]:
        return [self.L * k / self.M for k in range(self.M + 1)]

    def phi(self, k: int, x: float) -> float:
        """Even extension: evaluate basis function k at |x| in [0,L]."""
        t = abs(x)
        if t > self.L + 1e-15 or k < 0 or k > self.M:
            return 0.0
        xs = self.nodes()
        if self.M == 0:
            return 1.0 if t <= self.L else 0.0
        h = self.L / self.M
        xk = xs[k]
        if k == 0:
            # half-hat: 1 at 0, 0 at h
            if t >= h:
                return 0.0
            return 1.0 - t / h
        if k == self.M:
            if t <= xs[k - 1]:
                return 0.0
            return (t - xs[k - 1]) / h
        # interior
        if t <= xk - h or t >= xk + h:
            return 0.0
        if t <= xk:
            return (t - (xk - h)) / h
        return ((xk + h) - t) / h

    def eval_F(self, c: Sequence[float], x: float) -> float:
        return sum(c[k] * self.phi(k, x) for k in range(self.M + 1))


def trap_integrate(f, a: float, b: float, n: int = 4000) -> float:
    if b <= a:
        return 0.0
    h = (b - a) / n
    s = 0.5 * (f(a) + f(b))
    for i in range(1, n):
        s += f(a + i * h)
    return s * h


def mat_hatF0_hatF1(basis: HatBasis) -> Tuple[List[List[float]], List[List[float]]]:
    """Quadratic forms for hatF(0) and hatF(1) as c^T G c.

    hatF(0) = int_{-L}^{L} F(x) e^{-x/2} dx = 2 int_0^L F(x) cosh? wait:
    F even: int F(x) e^{-x/2} dx = int_0^L F(x) (e^{-x/2}+e^{x/2}) dx = 2 int_0^L F(x) cosh(x/2) dx
    Actually: F even => F(x)=F(-x),
    int_{-L}^L F(x) e^{a x} dx = int_0^L F(x)(e^{a x}+e^{-a x}) dx = 2 int_0^L F(x) cosh(a x) dx
    For a=-1/2: hatF(0)= 2 int_0^L F cosh(x/2) dx
    For a=+1/2: hatF(1)= 2 int_0^L F cosh(x/2) dx
    So hatF(0)=hatF(1) for even F under this convention!
    Check: e^{(0-1/2)x}=e^{-x/2}, e^{(1-1/2)x}=e^{x/2}.
    Yes for even F both equal 2 int F cosh(x/2).
    """
    dim = basis.M + 1
    G = [[0.0] * dim for _ in range(dim)]
    L = basis.L

    def weight(x: float) -> float:
        return 2.0 * math.cosh(x / 2.0)

    # G_jk = int_0^L phi_j(x) phi_k(x) * weight(x) dx  ... but hatF is linear in F
    # hatF(0) = int F w = sum_k c_k int phi_k w, so it is LINEAR not quadratic!
    # Weil functional T(F) is linear in F; positivity is for F of positive type F=g*g^sharp.
    # For quadratic form in c we need F_c already of the form that is quadratic in an underlying g,
    # OR we treat T as linear functional on coefficients and search min T(F_c) on a simplex.
    #
    # Cycle-1 design: evaluate the LINEAR functional L(F)= hatF(0)+hatF(1)-arith(F)
    # on basis elements and on a grid of positive-type-ish coefficient vectors.
    # Also build the Gram for F = u * u (pointwise product of linear hats) as crude positive-type proxy.
    #
    # Correct positive-type discrete model: let g = sum b_j psi_j, F = g * g^sharp (additive convolution).
    # Then T(F) is quadratic in b. Implement that below.
    _ = G  # placeholder; real work in convolution model
    return G, G


def convolution_basis_matrices(
    basis: HatBasis, N: int
) -> Tuple[List[List[float]], List[float], List[dict]]:
    """
    Discrete positive-type model:
      g = sum_{j=0}^M b_j phi_j   (even hat expansion)
      F = g * g^sharp,  (g*g^sharp)(x) = int g(y) g(y-x) dy   (g even => g^sharp=g)

    Then hatF(s) = hatg(s) * hatg(1-s) under multiplicative Fourier conventions;
    with our additive convention for centered transform, hatF(1/2+it)=|hatg(1/2+it)|^2.

    We compute T_arith(F) as linear functional of F, quadratic in b, by sampling.
    Returns (H, eval_meta) where H is the matrix of the quadratic form for
    R(b) = hatF(0)+hatF(1) - arith(F)  [no W_infty].
    """
    dim = basis.M + 1
    L = basis.L
    terms = mangoldt_terms(N)

    # Precompute for each basis index j,k the convolution C_jk(x) = int phi_j(y) phi_k(y-x) dy
    # on a grid of x in [-L,L]. Support of phi subset [0,L] even-extended means full support [-L,L].
    # Our phi_k are defined via |x|, so each "basis function" is already even on [-L,L].
    # Let psi_k(x) := basis.phi(k, x) for x in [-L,L].
    # F = sum_{j,k} b_j b_k (psi_j * psi_k),  (u*v)(x)=int u(y)v(y-x) dy.

    ngrid = 800
    xs = [ -L + 2 * L * i / ngrid for i in range(ngrid + 1)]
    dx = xs[1] - xs[0]

    def conv_psi(j: int, k: int, x: float) -> float:
        # int_{-L}^L psi_j(y) psi_k(y-x) dy
        def integrand(y: float) -> float:
            return basis.phi(j, y) * basis.phi(k, y - x)

        return trap_integrate(integrand, -L, L, n=600)

    # Build tensor of convolution samples: C[j][k][i] at xs[i]
    C = [[[[0.0] for _ in xs] for _ in range(dim)] for _ in range(dim)]
    for j in range(dim):
        for k in range(dim):
            C[j][k] = [conv_psi(j, k, x) for x in xs]

    def F_from_b_on_grid(b: Sequence[float]) -> List[float]:
        vals = []
        for i in range(len(xs)):
            s = 0.0
            for j in range(dim):
                for k in range(dim):
                    s += b[j] * b[k] * C[j][k][i]
            vals.append(s)
        return vals

    def hatF_from_grid(Fgrid: Sequence[float], a: float) -> float:
        # int F(x) exp(a x) dx, a = s-1/2
        s = 0.0
        for i, x in enumerate(xs):
            s += Fgrid[i] * math.exp(a * x)
        return s * dx

    def arith_from_grid(Fgrid: Sequence[float]) -> float:
        # sum Lambda(n)/sqrt(n) * (F(log n)+F(-log n)) = 2 sum ... F(log n) if F even
        # F is even by construction if psi even
        total = 0.0
        for n, _lam, coeff in terms:
            xn = math.log(n)
            if xn > L + 1e-12:
                continue
            # interpolate F at xn
            # find index
            pos = (xn - (-L)) / (2 * L) * ngrid
            i0 = int(math.floor(pos))
            i0 = max(0, min(ngrid - 1, i0))
            t = pos - i0
            Fn = (1 - t) * Fgrid[i0] + t * Fgrid[i0 + 1]
            total += coeff * 2.0 * Fn
        return total

    # Assemble quadratic form matrix H for R(b)= hatF(0)+hatF(1)-arith by polarization:
    # R(b) = sum_{j,k} H_{jk} b_j b_k. Use unit vectors and pairs.
    # For quadratic form without linear terms, H_jk = (R(e_j+e_k) - R(e_j) - R(e_k))/2
    def R(b: Sequence[float]) -> float:
        Fg = F_from_b_on_grid(b)
        return hatF_from_grid(Fg, -0.5) + hatF_from_grid(Fg, 0.5) - arith_from_grid(Fg)

    H = [[0.0] * dim for _ in range(dim)]
    e = [[1.0 if i == j else 0.0 for i in range(dim)] for j in range(dim)]
    Re = [R(e[j]) for j in range(dim)]
    for j in range(dim):
        H[j][j] = Re[j]
    for j in range(dim):
        for k in range(j + 1, dim):
            b = [e[j][i] + e[k][i] for i in range(dim)]
            val = 0.5 * (R(b) - Re[j] - Re[k])
            H[j][k] = H[k][j] = val

    # Eigenvalues of H (symmetric) via pure Python Jacobi or characteristic for dim<=3
    evals = symmetric_eigenvalues(H)
    meta = {
        "N": N,
        "L": L,
        "M": basis.M,
        "dim": dim,
        "mangoldt_terms": [{"n": n, "Lambda_over_sqrt": c} for n, _, c in terms],
        "R_unit_vectors": Re,
        "H": H,
        "eigenvalues": evals,
        "min_eigenvalue": min(evals),
        "note": "No W_infty; residual only. AuthorityEffect None.",
    }
    return H, evals, [meta]


def symmetric_eigenvalues(A: List[List[float]], tol: float = 1e-12, max_iter: int = 200) -> List[float]:
    """Jacobi eigenvalue algorithm for small symmetric matrices."""
    n = len(A)
    # copy
    a = [row[:] for row in A]
    for _ in range(max_iter):
        # find largest off-diagonal
        mval = 0.0
        p = 0
        q = 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > mval:
                    mval = abs(a[i][j])
                    p, q = i, j
        if mval < tol:
            break
        if abs(a[p][p] - a[q][q]) < 1e-18:
            angle = math.pi / 4
        else:
            angle = 0.5 * math.atan2(2 * a[p][q], a[p][p] - a[q][q])
        c = math.cos(angle)
        s = math.sin(angle)
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = c * c * app + 2 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app - 2 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
        for i in range(n):
            if i != p and i != q:
                aip, aiq = a[i][p], a[i][q]
                a[i][p] = a[p][i] = c * aip + s * aiq
                a[i][q] = a[q][i] = -s * aip + c * aiq
    return sorted(a[i][i] for i in range(n))


def main() -> None:
    N = 5
    M = 2
    L = math.log(N)
    basis = HatBasis(L=L, M=M)
    H, evals, meta_list = convolution_basis_matrices(basis, N)
    meta = meta_list[0]
    result = {
        "id": "EXP-C001-W5-M2",
        "cycle": 1,
        "type": "finite_W_N",
        "N": N,
        "M": M,
        "hypothesis": "Arithmetic residual quadratic form H for F=g*g on hat basis has min eigenvalue as diagnostic of finite Weil positivity without archimedean term",
        "method": "discrete convolution positive-type model; Jacobi eigenvalues; trap integration",
        "result": {
            "eigenvalues": evals,
            "min_eigenvalue": meta["min_eigenvalue"],
            "sign": "negative"
            if meta["min_eigenvalue"] < -1e-9
            else ("positive" if meta["min_eigenvalue"] > 1e-9 else "near_zero"),
            "H": H,
            "R_unit_vectors": meta["R_unit_vectors"],
            "mangoldt_terms": meta["mangoldt_terms"],
        },
        "exactness": "float64_numeric_no_W_infty",
        "authority": "None",
        "notes": (
            "Negative min eigenvalue without W_infty is NOT continuum RH falsification. "
            "Positive residual is NOT RH proof. Archimedean term omitted (obligation next)."
        ),
    }
    out_path = Path(__file__).resolve().parent / "exp_c001_finite_wn_result.json"
    out_path.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
