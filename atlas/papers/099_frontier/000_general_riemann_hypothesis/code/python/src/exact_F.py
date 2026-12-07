#!/usr/bin/env python3
"""
Exact autocorrelation F = g*g for even cubic B-spline Recipe A g.

AuthorityEffect: None

Decomposition: psi_k = eta_k + eta_k^R with eta_k(x) = B_3((x-c_k)/h) on R
(support in [0,L] for Recipe A margin). Then

  F(x) = sum_{i,j} b_i b_j * h * (
      C((x - (c_i-c_j))/h) + C((x + (c_i-c_j))/h)
    + C((x - c_i - c_j)/h) + C((x + c_i + c_j)/h)
  )

where C(v) = int B_3(u) B_3(u-v) du is the (exact) cubic B-spline autocorrelation.
"""
from __future__ import annotations

import math
from typing import Dict, List, Sequence, Tuple

# ---- B_3 as piecewise cubic on integer intervals [n, n+1], n=-2..1 ----
# coeffs: p0 + p1*t + p2*t^2 + p3*t^3 with t = u - n (local coord in [0,1])
# Built from global formula in local variable u = n + t.


def _b3_global_coeffs_left(n: int) -> Tuple[float, float, float, float]:
    """
    Express B_3(u) on u in [n, n+1] as poly in u (global): a0+a1 u+a2 u^2+a3 u^3.
    Uses evenness: B_3(u)=B_3(-u); only need formulas for |u|.
    """
    # We'll evaluate by matching the standard formula on each interval of |u|.
    # Return coeffs in local t=u-n for easier integration.
    # Sample method: expand known formulas.
    if n == -2:
        # u in [-2,-1]: |u| in [1,2], B = (2-|u|)^3/6 = (2+u)^3/6
        # (2+u)^3/6 = (8 + 12u + 6u^2 + u^3)/6
        return (8.0 / 6.0, 12.0 / 6.0, 6.0 / 6.0, 1.0 / 6.0)  # in u
    if n == -1:
        # u in [-1,0]: |u| in [0,1], B = 2/3 - u^2 + |u|^3/2 = 2/3 - u^2 - u^3/2
        return (2.0 / 3.0, 0.0, -1.0, -0.5)
    if n == 0:
        # u in [0,1]: 2/3 - u^2 + u^3/2
        return (2.0 / 3.0, 0.0, -1.0, 0.5)
    if n == 1:
        # u in [1,2]: (2-u)^3/6 = (8 - 12u + 6u^2 - u^3)/6
        return (8.0 / 6.0, -12.0 / 6.0, 6.0 / 6.0, -1.0 / 6.0)
    return (0.0, 0.0, 0.0, 0.0)


def _to_local(a: Tuple[float, float, float, float], n: int) -> Tuple[float, float, float, float]:
    """Convert poly in u to poly in t=u-n on [0,1]."""
    a0, a1, a2, a3 = a
    # u = t+n
    # a0 + a1(t+n) + a2(t+n)^2 + a3(t+n)^3
    # expand:
    # const: a0 + a1 n + a2 n^2 + a3 n^3
    # t: a1 + 2 a2 n + 3 a3 n^2
    # t^2: a2 + 3 a3 n
    # t^3: a3
    c0 = a0 + a1 * n + a2 * n * n + a3 * n * n * n
    c1 = a1 + 2 * a2 * n + 3 * a3 * n * n
    c2 = a2 + 3 * a3 * n
    c3 = a3
    return (c0, c1, c2, c3)


def _poly_product(
    p: Tuple[float, float, float, float], q: Tuple[float, float, float, float]
) -> List[float]:
    """Product of two degree-3 polys -> coeffs degree 0..6."""
    out = [0.0] * 7
    for i in range(4):
        for j in range(4):
            out[i + j] += p[i] * q[j]
    return out


def _integrate_poly01(coeffs: Sequence[float]) -> float:
    """int_0^1 sum c_k t^k dt."""
    s = 0.0
    for k, c in enumerate(coeffs):
        s += c / (k + 1)
    return s


def _shift_poly_local(
    p_local: Tuple[float, float, float, float], n_from: int, m_to: int, v: float
) -> Tuple[float, float, float, float]:
    """
    B_3(u-v) on u in [m, m+1] as local poly in t=u-m.
    B_3(w) with w=u-v = t + m - v, on interval where floor etc.
    We express via global expansion on the integer interval containing w.
    """
    # For u = m+t, w = m+t-v. We need B_3 as poly in t on this unit interval.
    # If [m-v, m+1-v] stays in one integer knot interval of B_3, use that formula.
    # Otherwise split — caller integrates only over subintervals of length <1 aligned.
    # Here assume [m,m+1] mapped so w stays in one piece: use evaluation via
    # converting through the integer interval n = floor(m-v) carefully.
    # Safer: expand B_3(t + (m-v)) using the global poly for the interval
    # that contains the midpoint, only valid if no knot of B_3 in (m-v, m+1-v).
    raise NotImplementedError


# Build C(v) by integrating over u-grid with exact poly products.
# Breakpoints for B_3: integers -2,-1,0,1,2.
# For fixed v, breakpoints for the product: Z union (Z+v).


def b3_poly_on_interval(n: int) -> Tuple[float, float, float, float]:
    """Global coeffs a0..a3 for B_3 on [n,n+1], n in {-2,-1,0,1}; else zero."""
    if n in (-2, -1, 0, 1):
        return _b3_global_coeffs_left(n)
    return (0.0, 0.0, 0.0, 0.0)


def poly_eval(a: Tuple[float, float, float, float], u: float) -> float:
    return a[0] + a[1] * u + a[2] * u * u + a[3] * u * u * u


def integrate_b3_product(v: float) -> float:
    """
    C(v) = int_{-inf}^{inf} B_3(u) B_3(u-v) du, exact piecewise poly integration.
    """
    if v < 0:
        v = -v  # even
    if v >= 4.0 - 1e-15:
        return 0.0
    # Breakpoints
    knots_u = [-2.0, -1.0, 0.0, 1.0, 2.0]
    knots = sorted(set(knots_u + [k + v for k in knots_u]))
    # Restrict to overlap of supports: u in [-2,2] and u-v in [-2,2] => u in [v-2, 2]
    lo, hi = v - 2.0, 2.0
    pts = [p for p in knots if lo - 1e-15 <= p <= hi + 1e-15]
    if lo not in pts:
        pts = [lo] + pts
    if hi not in pts:
        pts = pts + [hi]
    pts = sorted(set(pts))
    total = 0.0
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        if b - a < 1e-15:
            continue
        mid = 0.5 * (a + b)
        n1 = math.floor(mid)  # interval for B_3(u)
        if n1 >= 2 or n1 < -2:
            n1 = int(math.floor(mid))
        n1 = int(math.floor(mid))
        if n1 > 1 or n1 < -2:
            # outside B_3 support pieces
            p1 = (0.0, 0.0, 0.0, 0.0)
        else:
            p1 = b3_poly_on_interval(n1)
        n2 = int(math.floor(mid - v))
        if n2 > 1 or n2 < -2:
            p2 = (0.0, 0.0, 0.0, 0.0)
        else:
            p2 = b3_poly_on_interval(n2)
        # p1(u)*p2(u-v): p2(u-v) = a0 + a1(u-v) + a2(u-v)^2 + a3(u-v)^3
        # Expand p2 shifted as poly in u, then product, integrate [a,b]
        a0, a1, a2, a3 = p2
        # q(u) = B_3(u-v) as poly in u:
        # a0 + a1(u-v) + a2(u-v)^2 + a3(u-v)^3
        vv = v
        q0 = a0 - a1 * vv + a2 * vv * vv - a3 * vv * vv * vv
        q1 = a1 - 2 * a2 * vv + 3 * a3 * vv * vv
        q2 = a2 - 3 * a3 * vv
        q3 = a3
        q = (q0, q1, q2, q3)
        # product r = p1 * q degree 6
        r = _poly_product(p1, q)
        # int_a^b sum r_k u^k du
        s = 0.0
        for k, ck in enumerate(r):
            s += ck * (b ** (k + 1) - a ** (k + 1)) / (k + 1)
        total += s
    return total


# Cache C on demand
_C_CACHE: Dict[float, float] = {}


def C_autocorr(v: float) -> float:
    key = round(float(v), 14)
    if key in _C_CACHE:
        return _C_CACHE[key]
    val = integrate_b3_product(float(v))
    _C_CACHE[key] = val
    return val


def _lobes(c: float) -> list:
    """
    Spatial lobe positions for generator at center c.
    c=0: single origin lobe. c>0 (margin): even pair ±c.
    """
    if abs(c) < 1e-14:
        return [0.0]
    return [c, -c]


def F_exact(
    x: float,
    b: Sequence[float],
    centers: Sequence[float],
    h: float,
) -> float:
    """
    Exact F(x) = int g(y) g(y-x) dy for g = sum b_k psi_k even cubic B-spline.

    Supports origin mode (c=0 single lobe) and margin mode (c>0 => ±c lobes).
    For all c>0 this matches the classical four-term formula.
    """
    if abs(x) < 1e-15:
        x = 0.0
    s = 0.0
    m = len(centers)
    for i in range(m):
        for j in range(m):
            cij = b[i] * b[j]
            if abs(cij) < 1e-30:
                continue
            for epi in _lobes(centers[i]):
                for epj in _lobes(centers[j]):
                    s += cij * C_autocorr((x - (epi - epj)) / h)
    return h * s


def arith_exact(
    b: Sequence[float],
    centers: Sequence[float],
    h: float,
    terms: Sequence[Tuple[int, float, float]],
    L_F: float,
) -> float:
    """
    Arith = sum_{n} (Lambda(n)/sqrt(n)) * 2 F(log n), for log n <= L_F.
    terms: (n, Lambda(n), Lambda(n)/sqrt(n))
    """
    total = 0.0
    for n, _lam, coeff in terms:
        xn = math.log(n)
        if xn > L_F + 1e-12:
            continue
        total += coeff * 2.0 * F_exact(xn, b, centers, h)
    return total
