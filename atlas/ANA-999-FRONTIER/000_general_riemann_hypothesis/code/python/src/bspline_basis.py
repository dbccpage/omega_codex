#!/usr/bin/env python3
"""
Even cubic B-spline basis on [-L, L] for positive-type Weil model.

AuthorityEffect: None
Smoothness: each basis function is C^2 (uniform cubic B-spline), compactly supported.

Modes / families:
  margin — legacy Recipe A (c_k=(k+2)h); forces g(0)=0
  origin — margin + origin generator B3(x/h); span meets g(0)≠0 (QA-20)
  NestedDyadicEvenBasis — even-lobe dyadic (QA-24; not nested)
  EvenCardinalCubicBasis — true even cardinal two-lobe (QA-25; nested)
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence


def cubic_bspline_centered(u: float) -> float:
    """
    Standard centered cubic B-spline B_3(u), support u in (-2, 2), C^2.
    """
    a = abs(u)
    if a >= 2.0:
        return 0.0
    if a <= 1.0:
        return (2.0 / 3.0) - a * a + 0.5 * a * a * a
    t = 2.0 - a
    return (t * t * t) / 6.0


@dataclass
class EvenCubicBSplineBasis:
    """
    Even cubic B-spline basis on [-L, L].

    mode="margin" (default, legacy Recipe A):
      h = L/(M+4), centers c_k=(k+2)h for k=0..M  (all c_k >= 2h)
      dim = M+1. Forces g(0)=0 (SL-02 gap).

    mode="origin" (QA-20 repair):
      same margin centers, plus origin generator psi(x)=B3(x/h)
      centers = [0.0] + margin centers, dim = M+2.
      psi_origin(0)=B3(0)=2/3 ≠ 0.
    """

    L: float
    M: int
    mode: str = "margin"  # "margin" | "origin"

    def __post_init__(self) -> None:
        if self.M < 0:
            raise ValueError("M >= 0 required")
        if self.L <= 0:
            raise ValueError("L > 0 required")
        if self.mode not in ("margin", "origin"):
            raise ValueError("mode must be 'margin' or 'origin'")
        self.h = self.L / (self.M + 4)
        margin_centers = [(k + 2) * self.h for k in range(self.M + 1)]
        if self.mode == "origin":
            self.centers = [0.0] + margin_centers
        else:
            self.centers = list(margin_centers)

    @property
    def dim(self) -> int:
        return len(self.centers)

    def psi(self, k: int, x: float) -> float:
        if k < 0 or k >= self.dim:
            return 0.0
        if abs(x) > self.L + 1e-15:
            return 0.0
        c = self.centers[k]
        if abs(c) < 1e-15:
            return cubic_bspline_centered(x / self.h)
        return cubic_bspline_centered((abs(x) - c) / self.h)

    def eval_g(self, b: Sequence[float], x: float) -> float:
        return sum(b[k] * self.psi(k, x) for k in range(self.dim))

    def max_abs_at_0(self) -> float:
        return max(abs(self.psi(k, 0.0)) for k in range(self.dim))


@dataclass
class NestedDyadicEvenBasis:
    """
    Nested even cubic B-spline flag V_j on [-L, L] (QA-24).

    Grammar change vs Recipe A: mesh is dyadic in level j, not M-coupled.
    h_j = L / 2^{j+2}, centers c_k = k * h_j for k = 0,1,...,K with
    K = 2^{j+2} - 2  (so max center = L - 2 h_j, support inside [-L,L]).

    Uses absolute-value lobe law (same as Recipe A). EXP-C037: NOT nested
    (inclusion residual ~1.9%). Prefer EvenCardinalCubicBasis (QA-25).

    AuthorityEffect: None.
    """

    L: float
    j: int  # level >= 0

    def __post_init__(self) -> None:
        if self.j < 0:
            raise ValueError("j >= 0 required")
        if self.L <= 0:
            raise ValueError("L > 0 required")
        self.h = self.L / float(2 ** (self.j + 2))
        self.K = (1 << (self.j + 2)) - 2
        self.centers = [k * self.h for k in range(self.K + 1)]

    @property
    def dim(self) -> int:
        return len(self.centers)

    def psi(self, k: int, x: float) -> float:
        if k < 0 or k >= self.dim:
            return 0.0
        if abs(x) > self.L + 1e-15:
            return 0.0
        c = self.centers[k]
        if abs(c) < 1e-15:
            return cubic_bspline_centered(x / self.h)
        return cubic_bspline_centered((abs(x) - c) / self.h)

    def eval_g(self, b: Sequence[float], x: float) -> float:
        return sum(b[k] * self.psi(k, x) for k in range(self.dim))

    def max_abs_at_0(self) -> float:
        return max(abs(self.psi(k, 0.0)) for k in range(self.dim))


# Cardinal cubic two-scale mask: B_3(x) = sum_{k=-2..2} a_k B_3(2x - k)
# a_k = binom(4, k+2) / 8
CARDINAL_CUBIC_MASK = {
    -2: 1.0 / 8.0,
    -1: 4.0 / 8.0,
    0: 6.0 / 8.0,
    1: 4.0 / 8.0,
    2: 1.0 / 8.0,
}


@dataclass
class EvenCardinalCubicBasis:
    """
    True even subspace of cardinal cubic B-splines on [-L, L] (QA-25).

    Full one-sided generators: phi_m(x) = B_3((x - m*h)/h), m in Z.
    Even basis:
      e_0 = phi_0
      e_m = phi_m + phi_{-m}  (m = 1..K),  K = L/h - 2

    Differs from NestedDyadicEvenBasis / Recipe A absolute-value lobes when 0<c<2h:
    here e_m(x) = B_3((x-c)/h) + B_3((x+c)/h), not B_3((|x|-c)/h).

    Nesting S_h^even subset S_{h/2}^even is classical (even part of S_h subset S_{h/2}).
    Explicit refinement via CARDINAL_CUBIC_MASK.

    FT matches playpen exact_poles for centers [0,h,...,K*h] (two-lobe cosh formula).
    AuthorityEffect: None. Grammar change vs Recipe A / even-lobe dyadic.
    """

    L: float
    j: int  # dyadic level; h = L / 2^{j+2}

    def __post_init__(self) -> None:
        if self.j < 0:
            raise ValueError("j >= 0 required")
        if self.L <= 0:
            raise ValueError("L > 0 required")
        self.h = self.L / float(2 ** (self.j + 2))
        self.K = (1 << (self.j + 2)) - 2
        self.centers = [m * self.h for m in range(self.K + 1)]

    @property
    def dim(self) -> int:
        return self.K + 1

    def phi_lobe(self, m: int, x: float) -> float:
        """Single (not even) cardinal lobe at center m*h."""
        return cubic_bspline_centered((x - m * self.h) / self.h)

    def psi(self, k: int, x: float) -> float:
        """Even basis function e_k."""
        if k < 0 or k >= self.dim:
            return 0.0
        if abs(x) > self.L + 1e-15:
            return 0.0
        if k == 0:
            return self.phi_lobe(0, x)
        return self.phi_lobe(k, x) + self.phi_lobe(-k, x)

    def eval_g(self, b: Sequence[float], x: float) -> float:
        return sum(b[k] * self.psi(k, x) for k in range(self.dim))

    def max_abs_at_0(self) -> float:
        return max(abs(self.psi(k, 0.0)) for k in range(self.dim))

    def refinement_matrix_to(self, fine: "EvenCardinalCubicBasis") -> list:
        """
        Inclusion I (d_fine x d_coarse): columns = fine coeffs of coarse generators.
        Requires fine.h == coarse.h / 2.

        m=0: e_0^h = a_0 e_0 + a_1 e_1 + a_2 e_2  (fold ±k)
        m>=1: e_m^h = sum_k a_k * (2 e_0 if 2m+k=0 else e_{|2m+k|})
        """
        if abs(fine.h * 2.0 - self.h) > 1e-12 * max(self.h, 1.0):
            raise ValueError("fine level must be one dyadic step finer")
        d_c, d_f = self.dim, fine.dim
        I = [[0.0 for _ in range(d_c)] for _ in range(d_f)]
        for m in range(d_c):
            if m == 0:
                a0 = CARDINAL_CUBIC_MASK[0]
                if 0 < d_f:
                    I[0][0] += a0
                for k in (1, 2):
                    ak = CARDINAL_CUBIC_MASK[k]
                    if k < d_f:
                        I[k][0] += ak
            else:
                for k, a in CARDINAL_CUBIC_MASK.items():
                    p = 2 * m + k
                    if p == 0:
                        I[0][m] += a * 2.0
                    else:
                        idx = abs(p)
                        if idx < d_f:
                            I[idx][m] += a
        return I
