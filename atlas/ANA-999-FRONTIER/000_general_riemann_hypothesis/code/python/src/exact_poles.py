#!/usr/bin/env python3
"""
Exact hatg(s) for even cubic B-spline Recipe A basis.

AuthorityEffect: None
Formula: hat psi_k(s) = 2 h cosh((s-1/2) c_k) * sinhc((s-1/2) h / 2)^4
"""
from __future__ import annotations

import math
from typing import Sequence


def sinhc(z: float) -> float:
    if abs(z) < 1e-14:
        return 1.0
    return math.sinh(z) / z


def sinhc4(z: float) -> float:
    s = sinhc(z)
    return s * s * s * s


def hat_psi(s: float, c: float, h: float) -> float:
    """
    Mellin-Fourier of even cubic generator at center c.

    c > 0 (margin, c >= 2h): psi(x)=B3((|x|-c)/h) = lobes at ±c
        => 2 h cosh(a c) sinhc(a h/2)^4
    c = 0 (origin mode): psi(x)=B3(x/h) single centered lobe
        => h sinhc(a h/2)^4
    """
    a = s - 0.5
    core = sinhc4(a * h / 2.0)
    if abs(c) < 1e-14:
        return h * core
    return 2.0 * h * math.cosh(a * c) * core


def hatg(s: float, b: Sequence[float], centers: Sequence[float], h: float) -> float:
    return sum(bk * hat_psi(s, c, h) for bk, c in zip(b, centers))


def poles_even(b: Sequence[float], centers: Sequence[float], h: float) -> float:
    """2 * hatg(0) * hatg(1) for even g (exactly 2 * hatg(0)^2)."""
    h0 = hatg(0.0, b, centers, h)
    return 2.0 * h0 * h0
