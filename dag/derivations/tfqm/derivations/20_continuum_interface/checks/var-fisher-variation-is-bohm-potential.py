#!/usr/bin/env python3
"""Independent exact check for VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL.

AuthorityEffect: None. Imports no repository code; exact SymPy only.

Smolin (arXiv:1506.02938, eqs. 31, 49-54) obtains, in a large-N limit, the term
U = (hbar^2 / 8m) * integral of (grad rho)^2 / rho, and states that its variation gives Bohm's
quantum potential Q = -(hbar^2 / 2m) Lap sqrt(rho) / sqrt(rho). This script checks, in one, two and
three dimensions:
(1) the Euler-Lagrange derivative of (hbar^2 / 8m) (grad rho)^2 / rho with respect to rho is Q, so the
    printed coefficients 1/8 (eq. 31) and 1/2 (eq. 52) agree;
(2) with rho = a^2, the Schrodinger residual of a * exp(i S / hbar), divided by the phase, equals
    a * (Hamilton-Jacobi residual with Q added) * (-1) + (i hbar / 2a) * (continuity residual), so the wave is
    exact whenever both equations hold with Q added. Without Q the residual is -Q a, the term named in
    CAW-SCHRODINGER-RESIDUAL-IDENTITY.
"""
from __future__ import annotations

import sys

import sympy as sp

t = sp.symbols("t", real=True)
h, m = sp.symbols("hbar m", positive=True)


def euler_lagrange(lag, f, coords):
    return sp.diff(lag, f) - sum(sp.diff(sp.diff(lag, sp.diff(f, c)), c) for c in coords)


def check(dim: int) -> bool:
    coords = sp.symbols("x1:%d" % (dim + 1), real=True)
    lap = lambda g: sum(sp.diff(g, c, 2) for c in coords)
    rho = sp.Function("rho", positive=True)(*coords, t)
    fisher = h**2 / (8 * m) * sum(sp.diff(rho, c) ** 2 for c in coords) / rho
    q_rho = -h**2 / (2 * m) * lap(sp.sqrt(rho)) / sp.sqrt(rho)
    ok1 = sp.simplify(euler_lagrange(fisher, rho, coords) - q_rho) == 0

    a = sp.Function("a", positive=True)(*coords, t)
    S = sp.Function("S", real=True)(*coords, t)
    V = sp.Function("V", real=True)(*coords, t)
    E = sp.exp(sp.I * S / h)
    q = -h**2 / (2 * m) * lap(a) / a
    hj_q = sp.diff(S, t) + sum(sp.diff(S, c) ** 2 for c in coords) / (2 * m) + V + q
    cont = sp.diff(a**2, t) + sum(sp.diff(a**2 * sp.diff(S, c), c) for c in coords) / m
    sch = (sp.I * h * sp.diff(a * E, t) + h**2 / (2 * m) * lap(a * E) - V * a * E) / E
    ok2 = sp.simplify(sp.expand(sch - (-a * hj_q + sp.I * h / (2 * a) * cont))) == 0
    hj = hj_q - q
    ok3 = sp.simplify(sp.expand(sch - (-a * hj + sp.I * h / (2 * a) * cont) - (-q * a))) == 0
    print(f"d={dim}: EL(fisher)=Q {ok1}; residual identity with Q {ok2}; without Q the residual is -Q a {ok3}")
    return ok1 and ok2 and ok3


def main() -> int:
    ok = all([check(d) for d in (1, 2, 3)])
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
