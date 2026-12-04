#!/usr/bin/env python3
"""
Archimedean Weil term W_infty(F) in playpen Fourier convention.

AuthorityEffect: None
Exactness: float / mpmath float quadrature — not a validated interval certificate.

Convention:
  hatF(s) = int F(x) exp((s-1/2)x) dx
  phi(t)  = hatF(1/2+it) = int F(x) exp(i t x) dx
  Psi(t)  = Re psi(1/4 + i t/2) - log(pi)
  W_infty(F) = (1/(2pi)) int_{-inf}^{inf} phi(t) Psi(t) dt

For even real F: W = (1/pi) int_0^inf phi(t) Psi(t) dt
                 phi(t) = 2 int_0^L F(x) cos(t x) dx
"""
from __future__ import annotations

import math
from typing import Callable, Sequence, Tuple

from mpmath import digamma, log, pi, re, mpf

# Cache Psi(t) for repeated spectral integrals
_PSI_CACHE: dict = {}


def psi_density(t: float) -> float:
    """Psi(t) = Re digamma(1/4 + i t/2) - log(pi)."""
    key = round(float(t), 12)
    if key in _PSI_CACHE:
        return _PSI_CACHE[key]
    z = mpf("0.25") + 1j * mpf(t) / 2
    val = float(re(digamma(z)) - log(pi))
    _PSI_CACHE[key] = val
    return val


def phi_even_from_callable(
    F: Callable[[float], float],
    L: float,
    t: float,
    n_x: int = 800,
) -> float:
    """phi(t) = 2 int_0^L F(x) cos(t x) dx for even F supported in [-L,L]."""
    if L <= 0:
        return 0.0
    # trapezoid
    h = L / n_x
    s = 0.5 * F(0.0) * 1.0  # cos(0)=1
    s += 0.5 * F(L) * math.cos(t * L)
    for i in range(1, n_x):
        x = i * h
        s += F(x) * math.cos(t * x)
    return 2.0 * s * h


def phi_even_from_grid(
    xs: Sequence[float],
    Fgrid: Sequence[float],
    t: float,
) -> float:
    """
    Approximate phi(t) = int_{-L}^{L} F(x) e^{i t x} dx from an even grid on [-L,L].
    Uses trapezoid on the given samples (assumes uniform grid).
    """
    n = len(xs)
    if n < 2:
        return 0.0
    dx = xs[1] - xs[0]
    s = 0.0
    for i in range(n):
        w = 0.5 if (i == 0 or i == n - 1) else 1.0
        s += w * Fgrid[i] * math.cos(t * xs[i])  # Im part cancels for even F
    return s * dx


def w_infty_spectral(
    phi: Callable[[float], float],
    T: float = 400.0,
    n_t: int = 8000,
) -> float:
    """
    W_infty = (1/pi) int_0^T Psi(t) phi(t) dt  (even integrand; tail omitted).
    """
    if T <= 0:
        return 0.0
    h = T / n_t
    # trapezoid; Psi(0)*phi(0) finite
    s = 0.5 * psi_density(0.0) * phi(0.0)
    s += 0.5 * psi_density(T) * phi(T)
    for i in range(1, n_t):
        t = i * h
        s += psi_density(t) * phi(t)
    return (s * h) / math.pi


def w_infty_even_callable(
    F: Callable[[float], float],
    L: float,
    T: float = 400.0,
    n_t: int = 6000,
    n_x: int = 600,
) -> float:
    def phi(t: float) -> float:
        return phi_even_from_callable(F, L, t, n_x=n_x)

    return w_infty_spectral(phi, T=T, n_t=n_t)


def w_infty_even_grid(
    xs: Sequence[float],
    Fgrid: Sequence[float],
    T: float = 400.0,
    n_t: int = 6000,
) -> float:
    def phi(t: float) -> float:
        return phi_even_from_grid(xs, Fgrid, t)

    return w_infty_spectral(phi, T=T, n_t=n_t)


def assemble_G_infty_polarization(
    w_of_b: Callable[[Sequence[float]], float],
    dim: int,
) -> Tuple[list, list]:
    """
    Build symmetric G^infty with W(b) = b^T G b via polarization.
    w_of_b maps coefficient vector b -> W_infty(F_b).
    """
    e = [[1.0 if i == j else 0.0 for i in range(dim)] for j in range(dim)]
    We = [w_of_b(e[j]) for j in range(dim)]
    G = [[0.0] * dim for _ in range(dim)]
    for j in range(dim):
        G[j][j] = We[j]
    for j in range(dim):
        for k in range(j + 1, dim):
            b = [e[j][i] + e[k][i] for i in range(dim)]
            val = 0.5 * (w_of_b(b) - We[j] - We[k])
            G[j][k] = G[k][j] = val
    return G, We
