#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Exact-arithmetic core for the global-wall exact certificate (round 9).

Real field F4 = Q(sqrt2, sqrt3), basis (1, sqrt2, sqrt3, sqrt6) — every
F4 number is a length-4 vector of rationals; arrays of F4 numbers are
numpy int64 (or object) component arrays of shape (..., 4) plus a single
positive integer denominator.  Complex-F4 = pairs (re, im).  E8 =
F4(sqrt5), basis (1,s2,s3,s6, s5,s10,s15,s30), shape (..., 8).

Also: Cyc (Q(zeta24)) -> complex-F4 conversion, exact sign certification
of F4/E8 reals via Iv interval enclosures (imported from the local
certificate module), int64 overflow guards, limb splitting, Miller-Rabin
primes p = -1 mod 120 (sqrt2,3,5 are QRs; p = 3 mod 4 so sqrt = a^((p+1)/4)),
and mod-p embeddings of F4/E8 component arrays.

No embedded numerical data: every table here is a small exact algebraic
constant, asserted against float at import.
"""
from __future__ import annotations

import math
from fractions import Fraction

import numpy as np

from mub6_d6_wall_attainment_exact import Cyc
from mub6_d6_wall_local_certificate import Iv, iv_sqrt

SQ2F = math.sqrt(2.0)
SQ3F = math.sqrt(3.0)
SQ5F = math.sqrt(5.0)
# float values of the F4 and E8 bases (for float views only)
F4_FLOAT = np.array([1.0, SQ2F, SQ3F, SQ2F * SQ3F])
E8_FLOAT = np.concatenate([F4_FLOAT, SQ5F * F4_FLOAT])

INT64_GUARD = 2 ** 61


def guard(*arrays) -> None:
    """Assert int64 arrays are far from overflow."""
    for a in arrays:
        if a.size:
            m = int(np.abs(a).max())
            assert m < INT64_GUARD, f"int64 overflow risk: max |entry| = {m}"


def f4_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Componentwise product of F4 arrays shaped (..., 4); int64 or object.
    (1,s2,s3,s6): s2*s2=2, s3*s3=3, s6*s6=6, s2*s3=s6, s2*s6=2*s3, s3*s6=3*s2."""
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0 * b0 + 2 * (a1 * b1) + 3 * (a2 * b2) + 6 * (a3 * b3),
        a0 * b1 + a1 * b0 + 3 * (a2 * b3 + a3 * b2),
        a0 * b2 + a2 * b0 + 2 * (a1 * b3 + a3 * b1),
        a0 * b3 + a3 * b0 + a1 * b2 + a2 * b1,
    ], axis=-1)


def e8_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """(p + q*sqrt5)(r + t*sqrt5) = (p*r + 5*q*t) + (p*t + q*r)*sqrt5."""
    p, q = a[..., :4], a[..., 4:]
    r, t = b[..., :4], b[..., 4:]
    return np.concatenate([f4_mul(p, r) + 5 * f4_mul(q, t),
                           f4_mul(p, t) + f4_mul(q, r)], axis=-1)


def cf4_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Complex-F4 product; arrays shaped (..., 2, 4) with axis -2 = (re, im)."""
    ar, ai = a[..., 0, :], a[..., 1, :]
    br, bi = b[..., 0, :], b[..., 1, :]
    return np.stack([f4_mul(ar, br) - f4_mul(ai, bi),
                     f4_mul(ar, bi) + f4_mul(ai, br)], axis=-2)


def f4_to_float(a: np.ndarray, den: int = 1) -> np.ndarray:
    return (a.astype(np.float64) @ F4_FLOAT) / float(den)


def e8_to_float(a: np.ndarray, den: int = 1) -> np.ndarray:
    return (a.astype(np.float64) @ E8_FLOAT) / float(den)


def f4_scalar_inv(a4: tuple) -> tuple:
    """Exact inverse of a single F4 scalar given as a 4-tuple of Fractions;
    returns a 4-tuple of Fractions.  Solves the 4x4 multiplication system."""
    a = [Fraction(x) for x in a4]
    # matrix of y -> a*y in the (1,s2,s3,s6) basis, columns = a*e_j
    cols = []
    for j in range(4):
        e = [Fraction(0)] * 4
        e[j] = Fraction(1)
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = e
        cols.append([
            a0 * b0 + 2 * a1 * b1 + 3 * a2 * b2 + 6 * a3 * b3,
            a0 * b1 + a1 * b0 + 3 * (a2 * b3 + a3 * b2),
            a0 * b2 + a2 * b0 + 2 * (a1 * b3 + a3 * b1),
            a0 * b3 + a3 * b0 + a1 * b2 + a2 * b1])
    aug = [[cols[j][i] for j in range(4)] + [Fraction(1 if i == 0 else 0)]
           for i in range(4)]
    for c in range(4):
        piv = next(r for r in range(c, 4) if aug[r][c] != 0)
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for r in range(4):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[c])]
    return tuple(aug[i][4] for i in range(4))


# ---------------------------------------------------------------------------
# Cyc (Q(zeta24), coefficients on zeta^k, k<8) -> complex-F4 with denominator 4
#   zeta^k = cos(k*pi/12) + i sin(k*pi/12); 4*cos, 4*sin are in Z[sqrt2,sqrt3]
# ---------------------------------------------------------------------------

# rows k = 0..7; entries are F4 components of 4*cos(k*pi/12) / 4*sin(k*pi/12)
_COS4 = [(4, 0, 0, 0), (0, 1, 0, 1), (0, 0, 2, 0), (0, 2, 0, 0),
         (2, 0, 0, 0), (0, -1, 0, 1), (0, 0, 0, 0), (0, 1, 0, -1)]
_SIN4 = [(0, 0, 0, 0), (0, -1, 0, 1), (2, 0, 0, 0), (0, 2, 0, 0),
         (0, 0, 2, 0), (0, 1, 0, 1), (4, 0, 0, 0), (0, 1, 0, 1)]
for _k in range(8):
    _c = sum(float(x) * g for x, g in zip(_COS4[_k], F4_FLOAT)) / 4.0
    _s = sum(float(x) * g for x, g in zip(_SIN4[_k], F4_FLOAT)) / 4.0
    assert abs(_c - math.cos(_k * math.pi / 12)) < 1e-12, _k
    assert abs(_s - math.sin(_k * math.pi / 12)) < 1e-12, _k
COS4 = np.array(_COS4, dtype=np.int64)        # (8, 4)
SIN4 = np.array(_SIN4, dtype=np.int64)


def cyc_to_cf4(x: Cyc) -> tuple:
    """Cyc -> ((re4, im4) Fraction tuples).  re = sum_k a_k cos_k etc."""
    re = [Fraction(0)] * 4
    im = [Fraction(0)] * 4
    for k, coef in enumerate(x.a):
        if coef:
            for j in range(4):
                re[j] += coef * Fraction(int(COS4[k, j]), 4)
                im[j] += coef * Fraction(int(SIN4[k, j]), 4)
    return tuple(re), tuple(im)


def frac_lcm(fracs) -> int:
    out = 1
    for f in fracs:
        out = out * f.denominator // math.gcd(out, f.denominator)
    return out


def cyc_mat_to_int_cf4(mat: list) -> tuple[np.ndarray, int]:
    """List-of-lists of Cyc -> (int64 array shape (n, m, 2, 4), denominator).
    Asserts no overflow."""
    n, m = len(mat), len(mat[0])
    fr = [[cyc_to_cf4(mat[i][j]) for j in range(m)] for i in range(n)]
    den = 1
    for i in range(n):
        for j in range(m):
            d = frac_lcm([*fr[i][j][0], *fr[i][j][1]])
            den = den * d // math.gcd(den, d)
    out = np.zeros((n, m, 2, 4), dtype=np.int64)
    for i in range(n):
        for j in range(m):
            for c in range(4):
                out[i, j, 0, c] = int(fr[i][j][0][c] * den)
                out[i, j, 1, c] = int(fr[i][j][1][c] * den)
    guard(out)
    return out, den


# ---------------------------------------------------------------------------
# exact sign certification of F4 / E8 reals (Fractions or big ints)
# ---------------------------------------------------------------------------

_IV_CACHE: dict[int, list[Iv]] = {}


def _iv_basis(prec_iters: int) -> list[Iv]:
    if prec_iters not in _IV_CACHE:
        s2 = iv_sqrt(Fraction(2), prec_iters)
        s3 = iv_sqrt(Fraction(3), prec_iters)
        s5 = iv_sqrt(Fraction(5), prec_iters)
        s6, s10, s15 = s2 * s3, s2 * s5, s3 * s5
        s30 = s6 * s5
        _IV_CACHE[prec_iters] = [Iv(1), s2, s3, s6, s5, s10, s15, s30]
    return _IV_CACHE[prec_iters]


def exact_sign(comps) -> int:
    """Exact sign (-1, 0, +1) of sum_j comps[j]*basis_j (basis = E8, len 4 or 8).
    comps: ints or Fractions.  Interval refinement; exact-zero when all zero;
    nonzero guaranteed to resolve because the basis is lin. indep. over Q."""
    cs = [Fraction(x) for x in comps]
    if all(x == 0 for x in cs):
        return 0
    iters = 80
    while True:
        bas = _iv_basis(iters)
        acc = Iv(0)
        for x, b in zip(cs, bas):
            if x != 0:
                acc = acc + b * Iv(x)
        if acc.lo > 0:
            return 1
        if acc.hi < 0:
            return -1
        iters += 120
        assert iters < 2000, "sign certification failed to resolve (true zero?)"


# ---------------------------------------------------------------------------
# primes p = -1 (mod 120), p < 2^26  (sqrt2,3,5 are QRs; p = 3 mod 4)
# ---------------------------------------------------------------------------

def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def gen_primes(count: int, below: int = 2 ** 26) -> list[int]:
    out = []
    n = below - (below % 120) - 1          # = -1 mod 120
    while len(out) < count and n > 3:
        if _is_prime(n):
            out.append(n)
        n -= 120
    assert len(out) == count
    return out


def sqrt_mod(a: int, p: int) -> int:
    """p = 3 mod 4; assert it is a QR."""
    r = pow(a % p, (p + 1) // 4, p)
    assert r * r % p == a % p, f"{a} not a QR mod {p}"
    return r


def f4_basis_mod(p: int, n: int = 8) -> np.ndarray:
    """Residues of (1,s2,s3,s6,s5,s10,s15,s30)[:n] mod p."""
    r2, r3, r5 = sqrt_mod(2, p), sqrt_mod(3, p), sqrt_mod(5, p)
    full = [1, r2, r3, r2 * r3 % p, r5, r2 * r5 % p, r3 * r5 % p,
            r2 * r3 % p * r5 % p]
    return np.array(full[:n], dtype=np.int64)


# ---------------------------------------------------------------------------
# big-int helpers: limb splitting, object arrays, mod-p views
# ---------------------------------------------------------------------------

LIMB_BITS = 20
LIMB = 1 << LIMB_BITS


def limb_split_int_list(vals: list[int]) -> tuple[np.ndarray, int]:
    """Python ints -> int64 limb matrix (n_limbs, n) with
    value_i = sum_l limbs[l, i] * LIMB**l (floor-division limbs, signs OK)."""
    signs = [1 if v >= 0 else -1 for v in vals]
    work = [abs(v) for v in vals]
    rows = []
    while any(v != 0 for v in work):
        rows.append(np.array([s * (v % LIMB) for s, v in zip(signs, work)],
                             dtype=np.int64))
        work = [v >> LIMB_BITS for v in work]
        assert len(rows) < 800
    if not rows:
        rows = [np.zeros(len(vals), dtype=np.int64)]
    return np.stack(rows), len(rows)


def limb_matvec(mat: np.ndarray, vec_limbs: np.ndarray) -> np.ndarray:
    """Exact object-int result of mat (int64 (n,m)) @ big-int vector given as
    limbs (n_limbs, m).  Each int64 matvec is guarded against overflow."""
    n_limbs = vec_limbs.shape[0]
    mmax = int(np.abs(mat).max()) if mat.size else 0
    assert mmax * LIMB * mat.shape[1] < INT64_GUARD, "limb matvec overflow"
    out = np.zeros(mat.shape[0], dtype=object)
    for l in range(n_limbs):
        part = mat @ vec_limbs[l]                      # int64 exact
        out += part.astype(object) * (1 << (LIMB_BITS * l))
    return out


def fraction_array_to_int(fr: list, shape=None) -> tuple[np.ndarray, int]:
    """Flat list of Fractions -> (object int array, common denominator)."""
    den = frac_lcm(fr)
    arr = np.array([int(x * den) for x in fr], dtype=object)
    if shape is not None:
        arr = arr.reshape(shape)
    return arr, den


def obj_mod(arr: np.ndarray, p: int) -> np.ndarray:
    """Object int array -> int64 residues mod p."""
    return (arr % p).astype(np.int64)


def f4_obj_to_float(arr: np.ndarray, den) -> np.ndarray:
    """Object F4 component array (...,4) with big ints -> float values."""
    flat = arr.reshape(-1, 4)
    out = np.empty(flat.shape[0], dtype=np.float64)
    dd = float(den)
    for i in range(flat.shape[0]):
        out[i] = (float(flat[i, 0]) + float(flat[i, 1]) * SQ2F
                  + float(flat[i, 2]) * SQ3F + float(flat[i, 3]) * SQ2F * SQ3F) / dd
    return out.reshape(arr.shape[:-1])


def f4c_mul_realq(q: np.ndarray, w: np.ndarray) -> np.ndarray:
    """Product of a real-F4 array q (...,1,4) with complex-F4 w (...,2,4)."""
    return np.stack([f4_mul(q[..., 0, :], w[..., 0, :]),
                     f4_mul(q[..., 0, :], w[..., 1, :])], axis=-2)


# ---------------------------------------------------------------------------
# F4 = Q(sqrt2, sqrt3) ring helpers (Galois conjugates, exact ring division)
# ---------------------------------------------------------------------------

def f4_sigma(a: np.ndarray, which: int) -> np.ndarray:
    """Galois conjugate on components (..., 4): which=2 flips sqrt2,
    which=3 flips sqrt3, which=6 flips both."""
    out = a.copy()
    if which in (2, 6):
        out[..., 1] = -out[..., 1]
    if which in (3, 6):
        out[..., 2] = -out[..., 2]
    if which == 2:
        out[..., 3] = -out[..., 3]
    if which == 3:
        out[..., 3] = -out[..., 3]
    return out


def f4_adj(a: np.ndarray) -> np.ndarray:
    """Adjugate: product of the three nontrivial Galois conjugates, so that
    a * adj(a) = N(a) (rational, in component 0)."""
    return f4_mul(f4_mul(f4_sigma(a, 2), f4_sigma(a, 3)), f4_sigma(a, 6))


def f4_norm(a) -> int:
    """Field norm N(a) as a Python int (a: single 4-tuple of ints)."""
    arr = np.array(a, dtype=object).reshape(1, 4)
    n = f4_mul(arr, f4_adj(arr))[0]
    assert n[1] == 0 and n[2] == 0 and n[3] == 0, "norm not rational"
    return int(n[0])


def f4_ring_div(rows: np.ndarray, piv) -> np.ndarray:
    """Exact division of object F4 array (..., 4) by ring element piv
    (4-tuple of ints): rows * adj(piv) / N(piv), asserting exactness."""
    pv = np.array([int(x) for x in piv], dtype=object).reshape(1, 4)
    adjv = f4_adj(pv)
    n = f4_norm(piv)
    assert n != 0
    num = f4_mul(rows, adjv.reshape((1,) * (rows.ndim - 1) + (4,)))
    quot = num // n
    rem = num - quot * n
    assert not rem.any(), "ring division not exact"
    return quot


def f4_frac_mul(a: tuple, b: tuple) -> tuple:
    """Product of two F4 numbers as 4-tuples of Fractions."""
    aa = np.array(a, dtype=object)
    bb = np.array(b, dtype=object)
    return tuple(f4_mul(aa.reshape(1, 4), bb.reshape(1, 4))[0])


def f4_frac_value(a) -> float:
    return (float(a[0]) + float(a[1]) * SQ2F + float(a[2]) * SQ3F
            + float(a[3]) * SQ2F * SQ3F)
