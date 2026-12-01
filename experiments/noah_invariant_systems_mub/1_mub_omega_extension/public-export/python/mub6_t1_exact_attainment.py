#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""EXACT attainment of the T1 wall: f = W(T1) = (1163 + 38√3)/1265 is a theorem.

This module verifies, in EXACT field arithmetic (Python Fractions — no
floats, no heuristic zero tests, no symbolic-simplifier trust), that an
explicit algebraic vector v* ∈ C⁶ attains feasibility W(T1) after the
McNulty–Weigert INDIRECT product triple T1 (arXiv:1111.3632 Eq. (40)):

    B0 = Z2⊗Z3,   B1 = X2⊗F3,
    B2 = {|0_y⟩⊗(H_y col m)} ∪ {|1_y⟩⊗(H_w col m)},   m = 0,1,2,

|0_y/1_y⟩ = (|0⟩±i|1⟩)/√2, H_y = (1/√3)[[1,1,1],[ω,ω²,1],[ω,1,ω²]],
H_w = (1/√3)[[1,1,1],[ω²,1,ω],[ω²,ω,1]] (rows j, cols m), ω = e^{2πi/3}.
Combined with Lemma 1 of PRODUCT_CEILING_LAW.md (feasibility = 1 −
normalized non-uniformity of the overlap profile), this PROVES

    max_v f(v) ≥ (1163 + 38√3)/1265   (= 0.971397573666100661…),

i.e. the T1 wall-study closed form (t1-wall-study evidence, 60-digit PSLQ)
is attained exactly; the matching upper bound stays with the certificate
lanes.  Note W(T1) > W(T0) = (88+3√6)/100: the two product-triple rooms of
C⁶ have provably different attained levels (both now exact).

SYMMETRY SCOUT (discovery provenance, float64 receipts in the evidence
JSON).  The full projective symmetry group of T1 — every unitary or
antiunitary mapping the three ray-sets onto each other, found by
exhaustive reconstruction over all (basis-permutation, B0-ray-permutation,
B1-anchor-image) triples — has order 144: 72 unitaries + 72 antiunitaries,
ALL of qubit⊗qutrit product form, and NONE moves B2 (the 2+1 democracy
breaking is structural).  36 unitaries fix every basis setwise; 36 swap
B0↔B1.  The Newton maximizer's stabilizer is Z₄ = ⟨s⟩ with

    s = (Z H Z) ⊗ (F₃ X₃²)   (up to global phase; exact matrix √6·s = M
                              given below by its ζ₂₄-exponent table),

a B0↔B1 swap fixing B2, of projective order 4, s² = I₂ ⊗ (qutrit
transposition 0↔1) monomial.  The maximizer's orbit has 144/4 = 36 points.

THE WITNESS.  v* lies in the 2-dimensional ζ⁴ = e^{iπ/3}-eigenspace of s
(ζ = ζ₂₄ = e^{iπ/12}).  With the exact orthogonal eigenbasis w₀, w₁ listed
below (entries in (1/15)·Z[ζ₂₄], norms N₀ = (24−4√6)/3, N₁ = (12+2√6)/5),

    v* = √Λ₀₀ · w₀ + (Λ₀₁/√Λ₀₀) · w₁,

where the coefficient Gram Λ_kl = c̄_k c_l is EXACT data:

    Λ₀₀ = (3192 − 633√2 − 326√3 + 87√6)/50600,
    Λ₁₁ = (666 + 99√2 − 10√3 − 22√6)/3036   (= profile value D below),
    Λ₀₁ = e₂ + ζ² (q_b + √δ)/4,   ζ² = e^{iπ/6} = (√3+i)/2,
      e₂  = (−46 + 94√2 − 92√3 + 89√6)/5060,
      q_b = −2√3·e₂ = (276 − 267√2 + 46√3 − 94√6)/2530,
      δ   = (24797 − 3558√3)/128018  > 0,   √δ ∉ Q(√2,√3).

FIELD.  Everything lives in K = Q(ζ₂₄)(√δ), degree 16 — the exact analog
of T0's Q(ζ₂₄)(√5), with the rational radicand 5 replaced by the real
quadratic irrationality δ.

HOW Λ WAS FOUND (and why it is canonical).  The overlap of v* with each
of the 18 T1 vectors is p = Λ₀₀|u₀|² + Λ₁₁|u₁|² + 2Re(Λ₀₁ū₀u₁) with
u_k = ⟨b, w_k⟩ ∈ Q(ζ₂₄) — LINEAR in (Λ₀₀, Λ₁₁, ReΛ₀₁, ImΛ₀₁) over the
real subfield Q(√2,√3).  Against the PSLQ-derived closed-form profile
(below), the 18 equations have rank 3: a one-parameter affine family of
Hermitian Λ reproduces the ENTIRE profile (Λ₀₀, Λ₁₁ pinned, ReΛ₀₁ affine
in the free ImΛ₀₁).  The rank-1 condition Λ₀₀Λ₁₁ = |Λ₀₁|² — Λ must be a
genuine vector's Gram — closes the system into a quadratic over Q(√2,√3)
with discriminant δ (up to a square).  BOTH roots give rank-1 PSD Grams:
two Galois-conjugate witnesses (√δ ↔ −√δ) in the eigenspace with the SAME
profile, both attaining W(T1) — verified here for both.  The 60-digit
Newton maximizer is the +√δ root.

THE PROFILE (all values in Q(√2,√3); multiplicities over the 18 overlaps).
Bases 0 and 1 EACH see the multiset {A, A, B, B, C, D} (forced by the s
swap-symmetry); basis 2 sees {E, E, F, F, F, F}:

    A = (852 + 69√2 + 10√3 − 115√6)/6072,
    B = (852 − 69√2 + 10√3 + 115√6)/6072,
    C = (666 − 99√2 − 10√3 + 22√6)/3036,
    D = (666 + 99√2 − 10√3 − 22√6)/3036,
    E = (342 − 53√3)/1518,    F = (417 + 53√3)/3036,

and Lemma 1 gives f(v*) = 1 − (6/5)·Σ₁₈(p − 1/6)² = (1163 + 38√3)/1265.

Existence of the witness needs no radical-sign bookkeeping.  The exact
stage checks that Λ is (i) Hermitian, (ii) REAL POSITIVE on the diagonal
(exact ordered-field arguments via certified rational enclosures of
√2, √3, √6, √δ — integer-sqrt bounds verified in-code by exact squaring),
(iii) rank-1: Λ₀₁Λ₁₀ = Λ₀₀Λ₁₁ exactly in K, with Λ₀₁ ≠ 0.  These force
Λ = λ̄_kλ_l for λ = (√Λ₀₀, Λ₀₁/√Λ₀₀), and v* = λ₀w₀ + λ₁w₁ is an actual
unit vector (⟨v*,v*⟩ = Λ₀₀N₀ + Λ₁₁N₁ = 1, verified exactly) realizing
exactly the verified overlaps.  The exact stage ALSO verifies Lemma 1's
hypotheses for T1 itself (each basis exactly orthonormal, every
cross-basis |overlap|² exactly 1/6) and the symmetry claims (M unitary,
maps the ray-sets with σ = (B0 B1)(B2), projective order 4, M w_k =
√6ζ⁴ w_k).  Every overlap, computed in K, has VANISHING √δ-part — the
exact mechanism by which both Galois witnesses share one profile.

Numerical cross-check against the wall-study room is included as a
sanity stage, clearly separated from the exact stage.

Discovery provenance: 60-digit Newton polish of the stationarity system
(mub6_t1_wall_study machinery) + symmetry scout + exact linear algebra;
see t1-wall-study-2026-06-12.json and this module's evidence JSON.
"""
from __future__ import annotations

import cmath
import json
import math
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "t1-exact-attainment-2026-06-12.json")


# ---------------------------------------------------------------------------
# Q(ζ₂₄): elements Σ a_k ζ^k, k < 8, Φ₂₄(x) = x⁸ − x⁴ + 1
# ---------------------------------------------------------------------------

class Cyc:
    __slots__ = ("a",)

    def __init__(self, a=None) -> None:
        self.a = [Fraction(0)] * 8 if a is None else [Fraction(x) for x in a]

    @staticmethod
    def rat(x) -> "Cyc":
        return Cyc([Fraction(x), 0, 0, 0, 0, 0, 0, 0])

    @staticmethod
    def zeta(p: int = 1) -> "Cyc":
        p %= 24
        if p < 8:
            c = [Fraction(0)] * 8
            c[p] = Fraction(1)
            return Cyc(c)
        return Cyc.zeta(p - 1) * Cyc.zeta(1)

    def __add__(s, o): return Cyc([x + y for x, y in zip(s.a, o.a)])
    def __sub__(s, o): return Cyc([x - y for x, y in zip(s.a, o.a)])
    def __neg__(s): return Cyc([-x for x in s.a])

    def __mul__(s, o):
        prod = [Fraction(0)] * 15
        for i, x in enumerate(s.a):
            if x:
                for j, y in enumerate(o.a):
                    if y:
                        prod[i + j] += x * y
        for k in range(14, 7, -1):  # ζ⁸ = ζ⁴ − 1
            if prod[k]:
                prod[k - 4] += prod[k]
                prod[k - 8] -= prod[k]
                prod[k] = Fraction(0)
        return Cyc(prod[:8])

    def conj(s) -> "Cyc":
        out = Cyc()
        for k, x in enumerate(s.a):
            if x:
                out = out + Cyc([x * c for c in Cyc.zeta(-k).a])
        return out

    def inv(s) -> "Cyc":
        cols = []
        for k in range(8):
            e = Cyc([1 if i == k else 0 for i in range(8)])
            cols.append((s * e).a)
        A = [[cols[j][i] for j in range(8)] + [Fraction(1 if i == 0 else 0)]
             for i in range(8)]
        for col in range(8):
            piv = next(r for r in range(col, 8) if A[r][col] != 0)
            A[col], A[piv] = A[piv], A[col]
            pv = A[col][col]
            A[col] = [x / pv for x in A[col]]
            for r in range(8):
                if r != col and A[r][col] != 0:
                    f = A[r][col]
                    A[r] = [x - f * y for x, y in zip(A[r], A[col])]
        return Cyc([A[i][8] for i in range(8)])

    def is_zero(s) -> bool:
        return all(x == 0 for x in s.a)

    def __eq__(s, o) -> bool:
        return all(x == y for x, y in zip(s.a, o.a))

    def __complex__(s) -> complex:
        z = cmath.exp(1j * math.pi / 12)
        return sum(complex(x) * z ** k for k, x in enumerate(s.a))


C1 = Cyc.rat(1)
SQRT2 = Cyc.zeta(3) + Cyc.zeta(-3)
SQRT3 = Cyc.zeta(2) + Cyc.zeta(-2)
SQRT6 = SQRT2 * SQRT3
ICYC = Cyc.zeta(6)


def surd(a, b, c, d, den) -> Cyc:
    """(a + b√2 + c√3 + d√6)/den as an exact Cyc element."""
    out = (Cyc.rat(a) + Cyc.rat(b) * SQRT2 + Cyc.rat(c) * SQRT3
           + Cyc.rat(d) * SQRT6)
    return out * Cyc.rat(Fraction(1, den))


# ---------------------------------------------------------------------------
# Exact signs in the real subfield Q(√2,√3) — certified rational enclosures
# ---------------------------------------------------------------------------

_SCALE = 10 ** 30


def _sqrt_enclosure(n: int) -> tuple[Fraction, Fraction]:
    """Rational lo < √n < hi with hi − lo = 10⁻³⁰, VERIFIED by squaring."""
    lo_num = math.isqrt(n * _SCALE * _SCALE)
    lo = Fraction(lo_num, _SCALE)
    hi = Fraction(lo_num + 1, _SCALE)
    assert lo * lo < n < hi * hi, f"enclosure of sqrt({n}) failed"
    return lo, hi


_ENC = {2: _sqrt_enclosure(2), 3: _sqrt_enclosure(3), 6: _sqrt_enclosure(6)}


def _to_surd(x: Cyc) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact (a, b, c, d) with x = a + b√2 + c√3 + d√6; asserts membership
    in the real subfield Q(√2,√3) ⊂ Q(ζ₂₄)."""
    basis = [C1, SQRT2, SQRT3, SQRT6]
    rows = [[basis[i].a[k] for i in range(4)] + [x.a[k]] for k in range(8)]
    sol: list[Fraction | None] = [None] * 4
    pr, pivots = 0, []
    for col in range(4):
        piv = next((r for r in range(pr, 8) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[pr], rows[piv] = rows[piv], rows[pr]
        pv = rows[pr][col]
        rows[pr] = [t / pv for t in rows[pr]]
        for r in range(8):
            if r != pr and rows[r][col] != 0:
                f = rows[r][col]
                rows[r] = [t - f * u for t, u in zip(rows[r], rows[pr])]
        pivots.append(col)
        pr += 1
    for i, c in enumerate(pivots):
        sol[c] = rows[i][4]
    for r in range(pr, 8):
        assert all(t == 0 for t in rows[r][:4]) and rows[r][4] == 0, \
            "element not in Q(sqrt2, sqrt3)"
    out = tuple(s if s is not None else Fraction(0) for s in sol)
    chk = Cyc()
    for t, bs in zip(out, basis):
        chk = chk + Cyc.rat(t) * bs
    assert chk == x
    return out


def is_positive(x: Cyc) -> bool:
    """Exact sign of a real-subfield element via interval arithmetic."""
    a, b, c, d = _to_surd(x)
    lo = hi = a
    for coef, n in ((b, 2), (c, 3), (d, 6)):
        el, eh = _ENC[n]
        if coef >= 0:
            lo, hi = lo + coef * el, hi + coef * eh
        else:
            lo, hi = lo + coef * eh, hi + coef * el
    assert lo > 0 or hi < 0, "interval straddles zero — widen enclosures"
    return lo > 0


# ---------------------------------------------------------------------------
# K = Q(ζ₂₄)(√δ), degree 16: L1 pairs (p + q√δ) over Cyc,
# δ = (24797 − 3558√3)/128018 (real, positive — verified in main())
# ---------------------------------------------------------------------------

DELTA = surd(24797, 0, -3558, 0, 128018)


class L1:
    __slots__ = ("p", "q")

    def __init__(self, p: Cyc, q: Cyc | None = None) -> None:
        self.p = p
        self.q = Cyc() if q is None else q

    @staticmethod
    def rat(x) -> "L1":
        return L1(Cyc.rat(x))

    def __add__(s, o): return L1(s.p + o.p, s.q + o.q)
    def __sub__(s, o): return L1(s.p - o.p, s.q - o.q)
    def __neg__(s): return L1(-s.p, -s.q)

    def __mul__(s, o):
        return L1(s.p * o.p + DELTA * (s.q * o.q), s.p * o.q + s.q * o.p)

    def conj(s): return L1(s.p.conj(), s.q.conj())      # complex conj (√δ real)

    def galois(s): return L1(s.p, -s.q)                 # √δ ↔ −√δ

    def is_zero(s) -> bool: return s.p.is_zero() and s.q.is_zero()
    def __eq__(s, o) -> bool: return s.p == o.p and s.q == o.q

    def __complex__(s) -> complex:
        return complex(s.p) + complex(s.q) * math.sqrt(complex(DELTA).real)


def cyc_to_l1(c: Cyc) -> L1:
    return L1(c)


# ---------------------------------------------------------------------------
# Exact data: T1, the symmetry s, the eigenbasis, the coefficient Gram
# ---------------------------------------------------------------------------

def build_t1() -> list[list[list[Cyc]]]:
    """T1 as exact column lists (kron row index j2*3 + j3, matching the
    wall-study modules): B0 = Z2⊗Z3, B1 = X2⊗F3, B2 = y-conditioned."""
    inv_s2 = SQRT2.inv()
    inv_s3 = SQRT3.inv()
    z = Cyc.zeta
    b0 = [[C1 if j == m else Cyc() for j in range(6)] for m in range(6)]
    jx = [[inv_s2, inv_s2], [inv_s2, -inv_s2]]                  # rows j2, cols m2
    f3 = [[z(8 * ((j * m) % 3)) * inv_s3 for m in range(3)] for j in range(3)]
    b1 = [[jx[j2][m2] * f3[j3][m3] for j2 in range(2) for j3 in range(3)]
          for m2 in range(2) for m3 in range(3)]
    y0 = [inv_s2, ICYC * inv_s2]
    y1 = [inv_s2, -(ICYC * inv_s2)]
    hy_exp = [[0, 0, 0], [1, 2, 0], [1, 0, 2]]                  # rows j, cols m
    hw_exp = [[0, 0, 0], [2, 0, 1], [2, 1, 0]]
    hy = [[z(8 * hy_exp[j][m]) * inv_s3 for m in range(3)] for j in range(3)]
    hw = [[z(8 * hw_exp[j][m]) * inv_s3 for m in range(3)] for j in range(3)]
    b2 = ([[y0[j2] * hy[j3][m] for j2 in range(2) for j3 in range(3)]
           for m in range(3)]
          + [[y1[j2] * hw[j3][m] for j2 in range(2) for j3 in range(3)]
             for m in range(3)])
    return [b0, b1, b2]


# √6·s = M, entries ζ₂₄^e by exponent table (s = (ZHZ)⊗(F₃X₃²) up to phase)
_M_EXP = [[12, 12, 12, 0, 0, 0],
          [4, 12, 20, 16, 0, 8],
          [20, 12, 4, 8, 0, 16],
          [0, 0, 0, 0, 0, 0],
          [16, 0, 8, 16, 0, 8],
          [8, 0, 16, 8, 0, 16]]
M_SYM = [[Cyc.zeta(_M_EXP[r][c]) for c in range(6)] for r in range(6)]
SIGMA = (1, 0, 2)            # s maps B0→B1, B1→B0, B2→B2 (ray-sets)
EIGVAL = SQRT6 * Cyc.zeta(4)   # M w = √6 ζ⁴ w  ⟺  s w = e^{iπ/3} w

# exact orthogonal eigenbasis of the ζ⁴-eigenspace (RREF-canonical, then
# one Gram-Schmidt step; entries in (1/15)Z[ζ₂₄])
_F = Fraction
W0 = [Cyc([0, _F(1, 3), 0, _F(-2, 3), 1, _F(-2, 3), 0, _F(1, 3)]),
      Cyc([-1, _F(1, 3), 0, _F(1, 3), 0, _F(1, 3), 0, _F(-2, 3)]),
      Cyc([0, _F(4, 3), 0, _F(-2, 3), 0, _F(-2, 3), 0, _F(-2, 3)]),
      Cyc([0, 0, 0, 0, -1, 0, 0, 0]),
      Cyc([1, 0, 0, 0, 0, 0, 0, 0]),
      Cyc([0, 0, 0, 0, 0, 0, 0, 0])]
W1 = [Cyc([_F(1, 5), _F(2, 5), 0, _F(-1, 5), _F(-1, 5), _F(-1, 5), 0, _F(-1, 5)]),
      Cyc([0, _F(-1, 5), 0, _F(2, 5), _F(1, 5), _F(2, 5), 0, _F(-1, 5)]),
      Cyc([_F(-1, 5), _F(-1, 5), 0, _F(-1, 5), 0, _F(-1, 5), 0, _F(2, 5)]),
      Cyc([_F(1, 5), _F(2, 5), 0, _F(-1, 5), _F(-1, 5), _F(-1, 5), 0, _F(-1, 5)]),
      Cyc([0, _F(-1, 5), 0, _F(2, 5), _F(1, 5), _F(2, 5), 0, _F(-1, 5)]),
      Cyc([1, 0, 0, 0, 0, 0, 0, 0])]
N0 = surd(24, 0, 0, -4, 3)     # ⟨w0,w0⟩ = (24 − 4√6)/3
N1 = surd(12, 0, 0, 2, 5)      # ⟨w1,w1⟩ = (12 + 2√6)/5

# coefficient Gram Λ_kl = c̄_k c_l in K = Q(ζ₂₄)(√δ)
LAM00 = surd(3192, -633, -326, 87, 50600)
LAM11 = surd(666, 99, -10, -22, 3036)
E2 = surd(-46, 94, -92, 89, 5060)
QB = surd(276, -267, 46, -94, 2530)
_Z2_4 = Cyc.zeta(2) * Cyc.rat(Fraction(1, 4))          # ζ²/4
LAM01 = L1(E2 + _Z2_4 * QB, _Z2_4)                     # e₂ + ζ²(q_b + √δ)/4
LAM10 = LAM01.conj()

# profile values (Q(√2,√3)) and the wall
P_A = surd(852, 69, 10, -115, 6072)
P_B = surd(852, -69, 10, 115, 6072)
P_C = surd(666, -99, -10, 22, 3036)
P_D = surd(666, 99, -10, -22, 3036)
P_E = surd(342, 0, -53, 0, 1518)
P_F = surd(417, 0, 53, 0, 3036)
PROFILE = {"A": P_A, "B": P_B, "C": P_C, "D": P_D, "E": P_E, "F": P_F}
ASSIGN = [["A", "A", "C", "B", "B", "D"],
          ["B", "D", "B", "A", "C", "A"],
          ["E", "F", "F", "F", "F", "E"]]
W_EXACT = (Cyc.rat(1163) + Cyc.rat(38) * SQRT3) * Cyc.rat(Fraction(1, 1265))


def ip(a: list[Cyc], b: list[Cyc]) -> Cyc:
    acc = Cyc()
    for x, y in zip(a, b):
        acc = acc + x.conj() * y
    return acc


def main() -> int:
    # ---------- exact stage -------------------------------------------------
    triple = build_t1()

    # 0) Lemma-1 hypotheses for T1 itself, exactly:
    #    each basis orthonormal; every cross-basis |overlap|² = 1/6
    sixth = Cyc.rat(Fraction(1, 6))
    for cols in triple:
        for m in range(6):
            for mm in range(m, 6):
                v = ip(cols[m], cols[mm])
                assert v == (C1 if m == mm else Cyc()), "basis not orthonormal"
    for b1 in range(3):
        for b2 in range(b1 + 1, 3):
            for m in range(6):
                for mm in range(6):
                    v = ip(triple[b1][m], triple[b2][mm])
                    assert v * v.conj() == sixth, "triple not mutually unbiased"

    # 1) the symmetry s = M/√6: unitary, ray-set action σ = (B0 B1)(B2),
    #    projective order 4, s² monomial
    six = Cyc.rat(6)
    for i in range(6):
        for j in range(6):
            acc = Cyc()
            for k in range(6):
                acc = acc + M_SYM[k][i].conj() * M_SYM[k][j]
            assert acc == (six if i == j else Cyc()), "M†M ≠ 6I"
    for bi in range(3):
        src, dst = triple[bi], triple[SIGMA[bi]]
        hit_rows = set()
        for m in range(6):
            mc = [sum((M_SYM[r][k] * src[m][k] for k in range(6)), Cyc())
                  for r in range(6)]
            hits = []
            for mm in range(6):
                q = ip(dst[mm], mc)
                qq = q * q.conj()
                if not qq.is_zero():
                    assert qq == six, "ray image not a unimodular match"
                    hits.append(mm)
            assert len(hits) == 1, "ray image not unique"
            hit_rows.add(hits[0])
        assert hit_rows == set(range(6)), "ray map not a permutation"
    m2 = [[sum((M_SYM[r][k] * M_SYM[k][c] for k in range(6)), Cyc())
           for c in range(6)] for r in range(6)]
    for c in range(6):
        nz = [r for r in range(6) if not m2[r][c].is_zero()]
        assert len(nz) == 1, "s² not monomial"
        e = m2[nz[0]][c]
        assert e * e.conj() == Cyc.rat(36), "s² entry not unimodular×6"
    assert not m2[0][1].is_zero() and m2[0][0].is_zero(), "s² is scalar?!"
    m4 = [[sum((m2[r][k] * m2[k][c] for k in range(6)), Cyc())
           for c in range(6)] for r in range(6)]
    for r in range(6):
        for c in range(6):
            if r != c:
                assert m4[r][c].is_zero(), "s⁴ not diagonal"
            else:
                assert m4[r][c] == m4[0][0], "s⁴ not scalar"
    assert m4[0][0] * m4[0][0].conj() == Cyc.rat(36 ** 2), "s⁴ phase broken"

    # 2) eigenbasis: M w_k = √6ζ⁴ w_k, orthogonal, claimed norms, positivity
    for w in (W0, W1):
        for r in range(6):
            acc = Cyc()
            for k in range(6):
                acc = acc + M_SYM[r][k] * w[k]
            assert acc == EIGVAL * w[r], "w not a ζ⁴-eigenvector of s"
    assert ip(W0, W1).is_zero(), "w0, w1 not orthogonal"
    assert ip(W0, W0) == N0 and ip(W1, W1) == N1, "eigenvector norm mismatch"
    assert is_positive(N0) and is_positive(N1), "norms not positive"

    # 3) the field layer: δ real and positive (√δ a genuine real radical)
    assert DELTA.conj() == DELTA, "δ not real"
    assert is_positive(DELTA), "δ not positive"
    # referee hardening: δ is NOT a square in Q(ζ₂₄) — any real square root
    # would lie in the maximal real subfield Q(√2,√3), forcing the
    # Q(√3)-norm of δ (up to a factor 2) to be a rational square; the
    # numerator norm 24797² − 3·3558² is strictly between consecutive
    # squares, so the extension is a genuine field of degree 16:
    _n = 24797 ** 2 - 3 * 3558 ** 2
    assert math.isqrt(_n) ** 2 != _n and math.isqrt(2 * _n) ** 2 != 2 * _n, \
        "δ would denest — field-degree claim wrong"

    # 4) Λ is the Gram of an actual coefficient vector:
    #    (i) Hermitian with real positive diagonal (exact ordered field)
    assert LAM00.conj() == LAM00 and is_positive(LAM00), "Λ00 not positive real"
    assert LAM11.conj() == LAM11 and is_positive(LAM11), "Λ11 not positive real"
    assert LAM11 == P_D, "Λ11 ≠ profile value D (anchor identity)"
    assert QB == -(Cyc.rat(2) * SQRT3 * E2), "q_b ≠ −2√3·e₂"
    #    (ii) rank-1: |Λ01|² = Λ00·Λ11 exactly in K; Λ01 ≠ 0
    minor = LAM01 * LAM10 - cyc_to_l1(LAM00 * LAM11)
    assert minor.is_zero(), "2×2 minor nonzero — Λ not rank-1"
    assert not LAM01.is_zero(), "off-diagonal vanishes"
    #    (iii) unit norm: Λ00·N0 + Λ11·N1 = 1
    assert LAM00 * N0 + LAM11 * N1 == C1, "witness not a unit vector"
    # (Λ = λ̄_kλ_l for λ = (√Λ00, Λ01/√Λ00); v* = λ0w0 + λ1w1 is a unit
    #  vector realizing exactly the overlaps verified next.)

    # 5) the 18 exact overlap identities + democratic counts; every overlap
    #    has vanishing √δ-part (so both Galois witnesses share the profile)
    overlaps_table = []
    for bi, cols in enumerate(triple):
        counts: dict[str, int] = {}
        for ci, col in enumerate(cols):
            u0 = cyc_to_l1(ip(col, W0))
            u1 = cyc_to_l1(ip(col, W1))
            p = (cyc_to_l1(LAM00) * u0.conj() * u0
                 + cyc_to_l1(LAM11) * u1.conj() * u1
                 + LAM01 * u0.conj() * u1
                 + LAM10 * u1.conj() * u0)
            assert p.q.is_zero(), "overlap has nonzero √δ-part"
            label = ASSIGN[bi][ci]
            assert p.p == PROFILE[label], \
                f"overlap (basis {bi}, col {ci}) ≠ {label}"
            counts[label] = counts.get(label, 0) + 1
            overlaps_table.append({"basis": bi, "column": ci, "value": label})
        if bi in (0, 1):
            assert counts == {"A": 2, "B": 2, "C": 1, "D": 1}, \
                f"basis {bi} profile multiset broken"
        else:
            assert counts == {"E": 2, "F": 4}, "basis 2 profile multiset broken"
        ssum = Cyc()
        for ci in range(6):
            ssum = ssum + PROFILE[ASSIGN[bi][ci]]
        assert ssum == C1, f"basis {bi} profile does not sum to 1"

    # 6) Lemma-1 closed form: f = 1 − (6/5)Σ₁₈(p − 1/6)² equals W(T1)
    ssum = Cyc()
    for bi in range(3):
        for ci in range(6):
            d = PROFILE[ASSIGN[bi][ci]] - sixth
            ssum = ssum + d * d
    f_exact = C1 - Cyc.rat(Fraction(6, 5)) * ssum
    assert f_exact == W_EXACT, "Lemma-1 sum ≠ (1163+38√3)/1265"

    # 7) the Galois-conjugate witness (√δ → −√δ): a SECOND exact vector with
    #    the same profile — rank-1 discipline holds verbatim
    lam01g = LAM01.galois()
    assert lam01g * lam01g.conj() == cyc_to_l1(LAM00 * LAM11), \
        "conjugate witness minor broken"
    assert not (lam01g - LAM01).is_zero(), "Galois witnesses coincide"
    # (overlaps for the conjugate witness equal p.p − p.q√δ with p.q = 0
    #  verified above — identical profile, same Lemma-1 sum, same W.)

    # 8) headline comparison: W(T1) ≠ W(T0), both exact
    w_t0 = (Cyc.rat(88) + Cyc.rat(3) * SQRT6) * Cyc.rat(Fraction(1, 100))
    assert is_positive(W_EXACT - w_t0), "W(T1) ≤ W(T0)?!"

    print("EXACT STAGE — all identities verified in Q(ζ₂₄)(√δ), "
          "δ = (24797−3558√3)/128018:")
    print("  • T1 exactly orthonormal + mutually unbiased (Lemma-1 hypotheses)")
    print("  • s = (ZHZ)⊗(F₃X₃²): unitary, swaps B0↔B1, fixes B2, proj order 4")
    print("  • eigenbasis w₀,w₁: M w = √6ζ⁴ w, orthogonal, norms (24−4√6)/3, (12+2√6)/5")
    print("  • coefficient Gram Λ: Hermitian, positive diagonal, rank-1 (a genuine vector)")
    print("  • 18/18 overlaps ∈ {A,…,F}; bases 0,1 see {A,A,B,B,C,D}, basis 2 {E,E,F,F,F,F}")
    print("  • every overlap has vanishing √δ-part → TWO Galois witnesses, one profile")
    print("  • f(v*) = 1 − (6/5)Σ(p−1/6)² = (1163+38√3)/1265 EXACTLY")
    print("  • W(T1) > W(T0) = (88+3√6)/100 exactly (the two rooms differ)")

    # ---------- numeric cross-check (sanity only) ---------------------------
    import numpy as np
    from mub6_projector_polytope_wall_study import Room
    from mub6_t1_wall_study import build_t1_np

    t1_np = build_t1_np()
    cyc_np = max(abs(complex(triple[b][m][k]) - t1_np[b][k, m])
                 for b in range(3) for m in range(6) for k in range(6))
    assert cyc_np < 1e-14, "exact and wall-study T1 constructions disagree"
    room = Room(6, t1_np, "d=6 after T1 (exact-attainment cross-check)")
    w_num = (1163 + 38 * math.sqrt(3)) / 1265
    lam00 = complex(LAM00).real
    w0_np = np.array([complex(x) for x in W0])
    w1_np = np.array([complex(x) for x in W1])
    errs = []
    for tag, l01 in (("+√δ", LAM01), ("−√δ", LAM01.galois())):
        lam0 = math.sqrt(lam00)
        lam1 = complex(l01) / lam0
        v_num = lam0 * w0_np + lam1 * w1_np
        f_num = room.feasibility(v_num)
        errs.append(abs(f_num - w_num))
        print(f"\nNUMERIC CROSS-CHECK ({tag} witness): ‖v‖ = "
              f"{np.linalg.norm(v_num):.15f}, f = {f_num:.15f} vs W = "
              f"{w_num:.15f} (|Δ| = {abs(f_num - w_num):.2e})")
        assert abs(np.linalg.norm(v_num) - 1) < 1e-12
        assert abs(f_num - w_num) < 1e-12

    result = {
        "schema": "invariant_systems.mub6_t1_exact_attainment.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "theorem": ("attainment: max feasibility after the McNulty-Weigert "
                    "indirect product triple T1 (arXiv:1111.3632 Eq. 40) is "
                    ">= (1163+38*sqrt(3))/1265, witnessed by an explicit "
                    "algebraic vector (in fact two Galois-conjugate ones); "
                    "equality with the sampled wall is the standing "
                    "upper-bound conjecture"),
        "symmetry_scout": {
            "method": "exhaustive reconstruction over (basis permutation, "
                      "B0-ray permutation, B1-anchor image); complete for "
                      "unitary AND antiunitary projective symmetries",
            "group_order_unitary": 72,
            "group_order_antiunitary": 72,
            "all_product_form": True,
            "basis_action": "36 unitaries fix all three bases; 36 swap "
                            "B0<->B1; NO symmetry moves B2 (2+1 democracy "
                            "breaking is structural); same split for "
                            "antiunitaries",
            "maximizer_stabilizer": "Z4 = <s>, s = (ZHZ)x(F3 X3^2) up to "
                                    "phase; swaps B0<->B1, fixes B2; "
                                    "projective order 4; s^2 = I2 x (qutrit "
                                    "transposition 01), monomial",
            "maximizer_orbit_size": 36,
            "no_antiunitary_fixes_maximizer": True,
            "eigenspace": "dim-2 e^{i pi/3}-eigenspace of s (eigenvalue "
                          "zeta_24^4); maximizer lies in it exactly",
        },
        "witness": {
            "field": "K = Q(zeta_24)(sqrt(delta)), degree 16, "
                     "delta = (24797 - 3558*sqrt(3))/128018 > 0, "
                     "sqrt(delta) not in Q(sqrt2, sqrt3)",
            "eigenbasis_norms": "N0 = (24-4*sqrt(6))/3, N1 = (12+2*sqrt(6))/5",
            "coefficients": "v* = sqrt(L00) w0 + (L01/sqrt(L00)) w1",
            "L00": "(3192 - 633*sqrt(2) - 326*sqrt(3) + 87*sqrt(6))/50600",
            "L11": "(666 + 99*sqrt(2) - 10*sqrt(3) - 22*sqrt(6))/3036 "
                   "(= profile value D)",
            "L01": "e2 + zeta_24^2*(qb + sqrt(delta))/4 with "
                   "e2 = (-46 + 94*sqrt(2) - 92*sqrt(3) + 89*sqrt(6))/5060, "
                   "qb = -2*sqrt(3)*e2",
            "two_witnesses": "sqrt(delta) -> -sqrt(delta) gives a second "
                             "exact witness with the identical profile (all "
                             "overlap sqrt(delta)-parts vanish); the "
                             "60-digit Newton maximizer is the + root",
            "derivation": "18 overlap equations are linear in (L00, L11, "
                          "Re L01, Im L01) over Q(sqrt2,sqrt3) with rank 3; "
                          "the rank-1 Gram condition closes them into a "
                          "quadratic whose discriminant is delta (up to a "
                          "square)",
        },
        "profile": {
            "A": "(852 + 69*sqrt(2) + 10*sqrt(3) - 115*sqrt(6))/6072",
            "B": "(852 - 69*sqrt(2) + 10*sqrt(3) + 115*sqrt(6))/6072",
            "C": "(666 - 99*sqrt(2) - 10*sqrt(3) + 22*sqrt(6))/3036",
            "D": "(666 + 99*sqrt(2) - 10*sqrt(3) - 22*sqrt(6))/3036",
            "E": "(342 - 53*sqrt(3))/1518",
            "F": "(417 + 53*sqrt(3))/3036",
            "field": "Q(sqrt2, sqrt3); A<->B and C<->D swap under "
                     "sqrt2 -> -sqrt2 with sqrt6 -> -sqrt6",
            "multiplicities": "bases 0 and 1 EACH see {A,A,B,B,C,D} (forced "
                              "by the s swap-symmetry); basis 2 sees "
                              "{E,E,F,F,F,F}",
        },
        "verification": {
            "arithmetic": "exact Fractions in Q(zeta_24)(sqrt(delta)), "
                          "degree 16; ordered-field signs via certified "
                          "rational sqrt enclosures (integer-sqrt bounds "
                          "verified in-code by exact squaring)",
            "identities_checked": [
                "T1 orthonormality (exact)",
                "T1 mutual unbiasedness (exact 1/6)",
                "M dagger M = 6I (s unitary)",
                "s ray-set action sigma = (B0 B1)(B2) (exact monomial maps)",
                "s^2 monomial non-scalar, s^4 scalar (projective order 4)",
                "M w_k = sqrt(6) zeta^4 w_k (eigenbasis)",
                "w0 perp w1, norms N0, N1 with exact positivity",
                "delta real and positive",
                "Lambda Hermitian + positive diagonal (exact ordered field)",
                "rank-1 minor |L01|^2 = L00*L11 exactly in K",
                "unit norm L00*N0 + L11*N1 = 1",
                "qb = -2*sqrt(3)*e2 (Gram tightness)",
                "L11 = profile value D (anchor identity)",
                "18 overlap identities with vanishing sqrt(delta)-parts",
                "per-basis multisets {A,A,B,B,C,D} x2 and {E,E,F,F,F,F}",
                "per-basis profile sums = 1",
                "Lemma-1 sum = W(T1) = (1163+38*sqrt(3))/1265",
                "Galois-conjugate witness: minor + distinctness",
                "W(T1) > W(T0) exactly",
            ],
            "overlap_assignments": overlaps_table,
            "numeric_cross_check_abs_err": max(errs),
        },
        "t0_comparison": {
            "t0_wall_exact": "(88+3*sqrt(6))/100 (attained, "
                             "d6-wall-attainment-exact)",
            "t1_wall_exact": "(1163+38*sqrt(3))/1265 (attained, this module)",
            "ordering": "W(T1) > W(T0), exact ordered-field check",
        },
        "non_claims": [
            "the_upper_bound_max_f_le_W_is_not_proven_here_certificate_lanes_own_it",
            "lemma_1_is_proved_in_PRODUCT_CEILING_LAW_md_not_re_derived_here",
            "symmetry_scout_receipts_are_float64_only_the_exact_stage_verifies_every_claim_it_uses",
            "equivalence_class_caveat_results_are_for_this_T1_representative",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n",
                             encoding="utf-8")
    print(f"\nevidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
