#!/usr/bin/env python3
"""Conditional interval continuity constants in the normalized even Hs norm.

AuthorityEffect: None.
The norm is ||F||_Hs^2=(1/(2*pi))*integral_R (1+t^2)^s |F_hat(t)|^2 dt.
The inequality assumes the estate majorant |Psi(t)|<=log(t+2)+6 and even F.
This module establishes neither that majorant nor positivity or density.
Use the integer-N API when the intended support is exactly log(N).
"""
from __future__ import annotations

import math
from typing import Any, TypedDict

from mpmath.ctx_iv import MPIntervalContext

iv = MPIntervalContext()
iv.dps = 30
MAX_CUTOFF = 100000


class HsEnclosureDict(TypedDict, total=False):
    s: float
    L: float
    N: int
    S: float
    kappa_s_lower: float
    kappa_s_upper: float
    J_s_lower: float
    J_s_upper: float
    C_s_lower: float
    C_s_upper: float


def _bounds(value) -> tuple[float, float]:
    return (math.nextafter(float(value.a), -math.inf),
            math.nextafter(float(value.b), math.inf))


def sinh_iv(x: Any) -> Any:
    return (iv.exp(x) - iv.exp(-x)) / 2


def _validate(s: float, steps: int) -> None:
    if not math.isfinite(s) or s <= 0.5:
        raise ValueError("s must be finite and strictly greater than 1/2")
    if type(steps) is not int or steps < 1:
        raise ValueError("steps must be a positive integer")


def _prime_power_base(n: int) -> int | None:
    p = 2
    while p * p <= n:
        if n % p == 0:
            remaining = n
            while remaining % p == 0:
                remaining //= p
            return p if remaining == 1 else None
        p += 1
    return n


def mangoldt_sum_interval(N: int):
    """Enclose sum_{2<=n<=N} Lambda(n)/sqrt(n), with an exact integer cutoff."""
    if type(N) is not int or not 1 <= N <= MAX_CUTOFF:
        raise ValueError(f"N must be an integer in [1,{MAX_CUTOFF}]")
    total = iv.mpf(0)
    for n in range(2, N + 1):
        p = _prime_power_base(n)
        if p is not None:
            total += iv.log(p) / iv.sqrt(n)
    return total


def _floor_endpoint(endpoint) -> int:
    candidate = math.floor(float(endpoint))
    # Undo any binary-float rounding across an integer boundary.
    while iv.mpf(candidate) > endpoint:
        candidate -= 1
    while iv.mpf(candidate + 1) <= endpoint:
        candidate += 1
    return candidate


def _compute(s_val: float, L, cutoff: int, steps: int, support_semantics: str) -> dict:
    _validate(s_val, steps)
    s = iv.mpf(s_val)
    S = mangoldt_sum_interval(cutoff)
    weight_integral = iv.sqrt(iv.pi) * iv.gamma(s - iv.mpf('0.5')) / iv.gamma(s)
    kappa = iv.sqrt(weight_integral / (2 * iv.pi))
    M = iv.mpf(20)
    width = M / steps
    finite = iv.mpf(0)
    for i in range(steps):
        left, right = M * i / steps, M * (i + 1) / steps
        t = iv.mpf([left.a, right.b])
        finite += (1 + t**2)**(-s) * (iv.log(t + 2) + 6)**2 * width
    # Nonnegative omitted tail bounded by t^(-2s)*(log(t)+C)^2.
    r = 2 * s - 1
    C = 6 + iv.log(1 + 2 / M)
    shifted_log = iv.log(M) + C
    tail = M**(-r) / r * (shifted_log**2 + 2 * shifted_log / r + 2 / r**2)
    integral = iv.mpf([finite.a, (finite + tail).b])
    J = iv.sqrt(integral)
    # Evenness gives the half-line Fourier norm sqrt(pi)*||F||_Hs.
    arch = J / iv.sqrt(iv.pi)
    constant = (8 * sinh_iv(L / 2) + 2 * S) * kappa + arch
    k_low, k_high = _bounds(kappa)
    j_low, j_high = _bounds(J)
    c_low, c_high = _bounds(constant)
    s_low, s_high = _bounds(S)
    l_low, l_high = _bounds(L)
    return {
        "s": s_val, "L": float(L.mid), "L_lower": l_low, "L_upper": l_high,
        "arithmetic_cutoff": cutoff, "S_lower": s_low, "S_upper": s_high,
        "kappa_s_lower": k_low, "kappa_s_upper": k_high,
        "J_s_lower": j_low, "J_s_upper": j_high,
        "C_s_lower": c_low, "C_s_upper": c_high,
        "arch_coefficient_lower": _bounds(arch)[0], "arch_coefficient_upper": _bounds(arch)[1],
        "steps": steps, "integration_split": 20,
        "support_semantics": support_semantics,
        "norm_definition": "||F||_Hs^2=(1/(2*pi))*integral_R (1+t^2)^s |F_hat(t)|^2 dt",
        "reviewed_status": "CONDITIONAL_INTERVAL_CONTINUITY_BOUND",
        "certificate_authority": False,
        "hypotheses": ["F is real and even", "support(F) is within [-L,L]", "|Psi(t)| <= log(t+2)+6 for t>=0"],
        "limitation": "The bound does not prove the stated majorant, density, positivity, or a matrix certificate.",
    }


def compute_hs_interval_enclosure_for_N(s_val: float, N: int, *, steps: int = 10000) -> dict:
    """Exactly L=log(N); the prime-power endpoint N is included, never floored from a float log."""
    if type(N) is not int or not 2 <= N <= MAX_CUTOFF:
        raise ValueError(f"N must be an integer in [2,{MAX_CUTOFF}]")
    result = _compute(s_val, iv.log(N), N, steps, "L is exactly log(integer N)")
    result["N"] = N
    return result


def compute_hs_interval_enclosure(s_val: float, L_val: float, S_val: float | None = None, *, steps: int = 10000) -> dict:
    """Use the exact supplied binary float L, not an inferred symbolic log(N).

    An externally rounded point value S is not accepted as an enclosure.
    """
    if S_val is not None:
        raise ValueError("a point-float S is not an enclosure; use the exact integer-N API")
    if not math.isfinite(L_val) or L_val <= 0:
        raise ValueError("L must be positive and finite")
    L = iv.mpf(L_val)
    endpoint = iv.exp(L)
    if endpoint.b > MAX_CUTOFF:
        raise ValueError(f"arithmetic cutoff exceeds the declared bound {MAX_CUTOFF}")
    low, high = _floor_endpoint(endpoint.a), _floor_endpoint(endpoint.b)
    if low != high:
        raise ValueError("arithmetic cutoff is ambiguous; use the exact integer-N API")
    return _compute(s_val, L, low, steps, "L is the exact supplied binary float; use the N API for symbolic log(N)")


def generate_enclosure_table(*, steps: int = 10000) -> list[dict]:
    return [compute_hs_interval_enclosure_for_N(s, N, steps=steps)
            for N in (5, 16, 32, 64) for s in (0.6, 0.75, 1.0, 1.25, 1.5, 2.0, 2.4)]


if __name__ == "__main__":
    raise SystemExit("REFUSED: this utility has no derivation CLI; use an authorized experiment through rh_execute.py")
