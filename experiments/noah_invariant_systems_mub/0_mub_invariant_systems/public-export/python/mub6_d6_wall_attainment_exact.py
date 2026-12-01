#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""EXACT attainment of the d=6 wall: f = W = (88 + 3√6)/100 is a theorem.

This module verifies, in EXACT field arithmetic (Python Fractions — no
floats, no heuristic zero tests, no symbolic-simplifier trust), that an
explicit algebraic vector v* ∈ C⁶ attains feasibility W after the known
triple {Z2⊗Z3, X2⊗Q0, Y2⊗Q1}.  Combined with Lemma 1 of
PRODUCT_CEILING_LAW.md (feasibility = 1 − normalized non-uniformity of
the overlap profile, an algebraic identity), this PROVES

    max_v f(v) ≥ (88 + 3√6)/100   (= 0.953484692283495…),

i.e. the round-1 closed-form conjecture is attained exactly; the matching
upper bound (that no vector exceeds W) remains with the certificate lanes.

THE WITNESS (round 2 move 1).  Let U = (HS) ⊗ (F·diag(1,ω̄,ω̄)) be the
order-3 ray-set cycler of the triple (ω = e^{2πi/3}) and g = I₂ ⊗ X₃Z₃
the Weyl stabilizer commuting with U.  Inside the 3-dimensional
e^{-iπ/12}-eigenspace of U, take the joint (U, g)-eigenbasis w₀, w₁, w₂
(g-eigenvalues 1, ω, ω²) — exact vectors with entries in Z[ζ₂₄] listed
below, with norms N₀ = N₂ = 3(3+√3), N₁ = 3(3−√3).  Then

    v* ∝ √(n_b/N₀) e^{-iπ/3} w₀ + √(n_c/N₁) e^{+iπ/3} w₁ + √(n_a/N₂) w₂,

    n_a = (13 + 2√30 − 3√5 − 2√6)/40,
    n_b = (13 − 2√30 + 3√5 − 2√6)/40    (√5-Galois conjugates),
    n_c = (7 + 2√6)/20 = (1+√6)²/20,      n_a + n_b + n_c = 1.

Its overlap profile against EVERY one of the three bases is the same
multiset {a, a, b, b, c, c} (threefold democracy) with

    a = (21 + 6√2 − 3√3 + √6)/120,
    b = (21 − 6√2 + 3√3 + √6)/120,
    c = (9 − √6)/60,

and Lemma 1 gives f(v*) = 1 − (36/5)[(a−1/6)² + (b−1/6)² + (c−1/6)²] = W.

FIELD.  Everything lives in K = Q(ζ₂₄)(√5), degree 16.  Only PAIRWISE
products of the coefficients enter the overlaps (the rank-1 coefficient
Gram Λ_kl), and every such product DENESTS into K:

    √(n_a n_b) = (1 + √6)/20,
    √(n_a n_c) = (−√2 + 3√3 + 3√10 + √15)/40,
    √(n_b n_c) = (+√2 − 3√3 + 3√10 + √15)/40   (√5-Galois conjugates),
    √(N₀N₁) = √(N₁N₂) = 3√6,  √(N₀N₂) = N₀.

(The denestings are verified IN-CODE by exact squaring.)  The
verification computes each overlap p = Σ_kl Λ_kl s̄_k s_l
(s_k = ⟨basis vector, w_k⟩ ∈ Z[ζ₂₄]) exactly in K and checks equality
with a, b, or c — 18 exact identities — then the Lemma-1 sum for W.

Existence of the witness needs no radical-sign bookkeeping.  The exact
stage checks that Λ is (i) Hermitian, (ii) REAL POSITIVE on the diagonal
(exact ordered-field arguments: N₀, N₁ > 0 by rational squaring bounds;
n_c = (1+√6)²/20 a square of a verified-real nonzero; n_a, n_b > 0 from
n_a n_b = ((1+√6)/20)² > 0 together with n_a + n_b = (13−2√6)/20 > 0),
(iii) vanishing 2×2 minors |Λ_kl|² = Λ_kk Λ_ll, (iv) phase-coherent
Λ₀₁Λ₁₂ = Λ₀₂Λ₁₁, with Λ₀₁, Λ₀₂ nonzero.  These force Λ = λ̄_k λ_l for
the explicit λ = (√Λ₀₀, Λ₀₁/√Λ₀₀, Λ₀₂/√Λ₀₀) — the coefficients on the
UNNORMALIZED w_k (so λ_k = e^{iθ_k}√(n_x/N_k)) — and v* = Σ λ_k w_k is
an actual unit vector (⟨v*,v*⟩ = Σ|λ_k|²N_k = Σ n_x = 1) realizing
exactly the verified overlaps.  The
exact stage ALSO verifies Lemma 1's hypotheses for the constructed
triple itself: each basis exactly orthonormal, each cross-basis overlap
modulus-squared exactly 1/6 (mutual unbiasedness).

Numerical cross-check against the wall-study optimizer is included as a
sanity stage, clearly separated from the exact stage.

Discovery provenance: 60-digit Newton polish of the stationarity equation
+ PSLQ (round 2 move 1); see projector-polytope-symmetry-orbit JSON and
the round-2 receipt.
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
                 / "d6-wall-attainment-exact-2026-06-11.json")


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
OMEGA = Cyc.zeta(8)


# ---------------------------------------------------------------------------
# K = Q(ζ₂₄)(√5), degree 16: L1 pairs (p + q√5) over Cyc
# ---------------------------------------------------------------------------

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
        return L1(s.p * o.p + Cyc.rat(5) * (s.q * o.q), s.p * o.q + s.q * o.p)

    def conj(s): return L1(s.p.conj(), s.q.conj())          # complex conj (√5 real)

    def inv(s) -> "L1":
        den = (s.p * s.p - Cyc.rat(5) * (s.q * s.q)).inv()  # (p−q√5)/(p²−5q²)
        return L1(s.p * den, -(s.q * den))

    def is_zero(s) -> bool: return s.p.is_zero() and s.q.is_zero()
    def __eq__(s, o) -> bool: return s.p == o.p and s.q == o.q

    def __complex__(s) -> complex:
        return complex(s.p) + complex(s.q) * math.sqrt(5)


def cyc_to_l1(c: Cyc) -> L1:
    return L1(c)


def _pos_quad(alpha: Fraction, beta: Fraction, d: int) -> bool:
    """Exact sign of the real number α + β√d (d > 0 a non-square)."""
    if alpha >= 0 and beta >= 0:
        return alpha > 0 or beta > 0
    if alpha <= 0 and beta <= 0:
        return False
    if alpha > 0:                       # beta < 0
        return alpha * alpha > d * beta * beta
    return d * beta * beta > alpha * alpha


# ---------------------------------------------------------------------------
# Exact data: moduli, profile values, joint eigenbasis, the three MUBs
# ---------------------------------------------------------------------------

INV40 = Fraction(1, 40)
SQRT30_L1 = L1(Cyc(), SQRT6)                                 # √30 = √5·√6
SQRT5_L1 = L1(Cyc(), C1)

# n_a = (13 + 2√30 − 3√5 − 2√6)/40 ; n_b its √5 ↔ −√5 conjugate ; n_c ∈ Q(√6)
N_A = L1(Cyc.rat(Fraction(13, 40)) - Cyc.rat(Fraction(2, 40)) * SQRT6,
         Cyc.rat(Fraction(2, 40)) * SQRT6 - Cyc.rat(Fraction(3, 40)))
N_B = L1(N_A.p, -N_A.q)
N_C = L1(Cyc.rat(Fraction(7, 20)) + Cyc.rat(Fraction(2, 20)) * SQRT6)

# profile values (all in Q(√2,√3) ⊂ Q(ζ₂₄))
A_VAL = (Cyc.rat(21) + Cyc.rat(6) * SQRT2 - Cyc.rat(3) * SQRT3 + SQRT6) * Cyc.rat(Fraction(1, 120))
B_VAL = (Cyc.rat(21) - Cyc.rat(6) * SQRT2 + Cyc.rat(3) * SQRT3 + SQRT6) * Cyc.rat(Fraction(1, 120))
C_VAL = (Cyc.rat(9) - SQRT6) * Cyc.rat(Fraction(1, 60))
W_EXACT = (Cyc.rat(88) + Cyc.rat(3) * SQRT6) * Cyc.rat(Fraction(1, 100))

# joint (U, g)-eigenbasis inside the e^{-iπ/12}-eigenspace of U
# (computed exactly by Gaussian elimination over Q(ζ₂₄); free variable = 1)
#   w0: g-eigenvalue 1,  N0 = 3(3+√3)
#   w1: g-eigenvalue ω,  N1 = 3(3−√3)
#   w2: g-eigenvalue ω², N2 = 3(3+√3)
def _z(*pows_coeffs) -> Cyc:
    out = Cyc()
    for coeff, p in pows_coeffs:
        out = out + Cyc([coeff * x for x in Cyc.zeta(p).a])
    return out


W0 = [_z((1, 0), (-1, 4), (-1, 6)), _z((1, 0), (-1, 4), (-1, 6)),
      _z((1, 2), (1, 4)), _z((-1, 4)), _z((-1, 4)), _z((1, 0))]
W1 = [_z((1, 4), (-1, 6)), _z((1, 0), (-1, 2), (-1, 4), (1, 6)),
      _z((1, 0), (-1, 2), (-1, 4), (1, 6)), _z((-1, 0), (1, 4)),
      _z((1, 0)), _z((1, 0))]
W2 = [_z((1, 2), (1, 4)), _z((-1, 0), (-1, 2), (1, 6)), _z((1, 2), (1, 4)),
      _z((1, 0)), _z((-1, 0), (1, 4)), _z((1, 0))]

N0 = Cyc.rat(9) + Cyc.rat(3) * SQRT3   # = 3(3+√3)
N1 = Cyc.rat(9) - Cyc.rat(3) * SQRT3   # = 3(3−√3)
N2 = N0

# Denested pairwise square roots (verified by exact squaring in main()):
#   √(n_a n_c) = (−√2 + 3√3 + 3√10 + √15)/40,  √(n_b n_c) its √5-conjugate
_inv40c = Cyc.rat(Fraction(1, 40))
SQRT_NA_NC = L1((-SQRT2 + Cyc.rat(3) * SQRT3) * _inv40c,
                (Cyc.rat(3) * SQRT2 + SQRT3) * _inv40c)
SQRT_NB_NC = L1((SQRT2 - Cyc.rat(3) * SQRT3) * _inv40c,
                (Cyc.rat(3) * SQRT2 + SQRT3) * _inv40c)
SQRT_NA_NB = L1((C1 + SQRT6) * Cyc.rat(Fraction(1, 20)))


def build_triple() -> list[list[list[Cyc]]]:
    """The three MUBs of C⁶ as exact column lists: Z2⊗Z3, X2⊗Q0, Y2⊗Q1."""
    inv_s2 = SQRT2.inv()
    inv_s3 = SQRT3.inv()
    z2 = [[C1, Cyc()], [Cyc(), C1]]
    x2 = [[inv_s2, inv_s2], [inv_s2, -inv_s2]]
    y2 = [[inv_s2, inv_s2], [ICYC * inv_s2, -(ICYC * inv_s2)]]
    z3 = [[C1 if j == m else Cyc() for m in range(3)] for j in range(3)]
    q0 = [[Cyc.zeta(8 * ((j * m) % 3)) * inv_s3 for m in range(3)] for j in range(3)]
    q1 = [[Cyc.zeta(8 * ((j * j + m * j) % 3)) * inv_s3 for m in range(3)] for j in range(3)]
    out = []
    for b2, b3 in [(z2, z3), (x2, q0), (y2, q1)]:
        cols = []
        for m2 in range(2):
            for m3 in range(3):
                c2 = [b2[j][m2] for j in range(2)]
                c3 = [b3[j][m3] for j in range(3)]
                cols.append([u * w for u in c2 for w in c3])
        out.append(cols)
    return out


def coefficient_gram() -> list[list[L1]]:
    """Λ_kl = λ̄_k λ_l for λ = (√(n_b/N0) e^{-iπ/3}, √(n_c/N1) e^{+iπ/3}, √(n_a/N2)).

    Diagonal: n_k/N_k.  Off-diagonal pairwise products (all denested in K):
      Λ01 = e^{i2π/3} √(n_b n_c)/√(N0 N1),  √(N0 N1) = 3√6;
      Λ02 = e^{iπ/3}  √(n_a n_b)/√(N0 N2),  √(N0 N2) = N0;
      Λ12 = e^{-iπ/3} √(n_a n_c)/√(N1 N2),  √(N1 N2) = 3√6.
    Phases: e^{iπ/3} = ζ⁴, e^{i2π/3} = ζ⁸ = ω.
    """
    inv_3s6 = L1((Cyc.rat(3) * SQRT6).inv())
    inv_n0 = L1(N0.inv())
    z4, z8 = L1(Cyc.zeta(4)), L1(Cyc.zeta(8))
    z4c, z8c = L1(Cyc.zeta(-4)), L1(Cyc.zeta(-8))

    lam = [[None] * 3 for _ in range(3)]
    lam[0][0] = N_B * L1(N0.inv())
    lam[1][1] = N_C * L1(N1.inv())
    lam[2][2] = N_A * L1(N2.inv())
    lam[0][1] = z8 * SQRT_NB_NC * inv_3s6
    lam[1][0] = z8c * SQRT_NB_NC * inv_3s6
    lam[0][2] = z4 * SQRT_NA_NB * inv_n0
    lam[2][0] = z4c * SQRT_NA_NB * inv_n0
    lam[1][2] = z4c * SQRT_NA_NC * inv_3s6
    lam[2][1] = z4 * SQRT_NA_NC * inv_3s6
    return lam


def main() -> int:
    # ---------- exact stage -------------------------------------------------
    triple = build_triple()
    eig = [W0, W1, W2]
    lam = coefficient_gram()

    # 0) Lemma-1 hypotheses for the triple itself, exactly:
    #    each basis orthonormal; every cross-basis |overlap|² = 1/6
    sixth_c = Cyc.rat(Fraction(1, 6))
    for cols in triple:
        for m in range(6):
            for mm in range(m, 6):
                ip = Cyc()
                for x, y in zip(cols[m], cols[mm]):
                    ip = ip + x.conj() * y
                assert ip == (C1 if m == mm else Cyc()), "basis not orthonormal"
    for b1 in range(3):
        for b2 in range(b1 + 1, 3):
            for m in range(6):
                for mm in range(6):
                    ip = Cyc()
                    for x, y in zip(triple[b1][m], triple[b2][mm]):
                        ip = ip + x.conj() * y
                    assert ip * ip.conj() == sixth_c, "triple not mutually unbiased"

    # 0b) basis sanity: norms, orthogonality, normalization Σ n_k = 1
    for w, n_claim in [(W0, N0), (W1, N1), (W2, N2)]:
        norm = Cyc()
        for x in w:
            norm = norm + x.conj() * x
        assert norm == n_claim, "eigenvector norm mismatch"
    for i in range(3):
        for j in range(i + 1, 3):
            ip = Cyc()
            for x, y in zip(eig[i], eig[j]):
                ip = ip + x.conj() * y
            assert ip.is_zero(), "eigenvectors not orthogonal"
    total = N_A + N_B + N_C
    assert total == L1.rat(1), "n_a + n_b + n_c ≠ 1"

    # denesting checks: the claimed pairwise roots square to the products
    assert (SQRT_NA_NB * SQRT_NA_NB - N_A * N_B).is_zero(), "√(n_a n_b) wrong"
    assert (SQRT_NA_NC * SQRT_NA_NC - N_A * N_C).is_zero(), "√(n_a n_c) wrong"
    assert (SQRT_NB_NC * SQRT_NB_NC - N_B * N_C).is_zero(), "√(n_b n_c) wrong"
    # consistency of the rank-1 Gram also needs √(n_a n_b)·√(n_a n_c)·√(n_b n_c)
    # = n_a n_b n_c (positive-root compatibility):
    prod = SQRT_NA_NB * SQRT_NA_NC * SQRT_NB_NC
    assert (prod - N_A * N_B * N_C).is_zero(), "root sign combination wrong"

    # Λ must be the Gram λ̄_k λ_l of an actual coefficient vector:
    # (i) Hermitian
    for k in range(3):
        for l in range(3):
            assert (lam[k][l].conj() - lam[l][k]).is_zero(), "Λ not Hermitian"
    # (ii) real POSITIVE diagonal — exact ordered-field arguments
    for k in range(3):
        assert (lam[k][k].conj() - lam[k][k]).is_zero(), "Λ diagonal not real"
    assert N0 == Cyc.rat(9) + Cyc.rat(3) * SQRT3 and _pos_quad(Fraction(9), Fraction(3), 3)
    assert N1 == Cyc.rat(9) - Cyc.rat(3) * SQRT3 and _pos_quad(Fraction(9), Fraction(-3), 3)
    one_plus = L1((C1 + SQRT6) * Cyc.rat(Fraction(1, 20)))      # (1+√6)/20
    assert not one_plus.is_zero() and (one_plus.conj() - one_plus).is_zero()
    assert (N_C - one_plus * one_plus * L1.rat(20)).is_zero(), "n_c ≠ (1+√6)²/20"
    assert (N_A * N_B - one_plus * one_plus).is_zero(), "n_a n_b ≠ ((1+√6)/20)²"
    assert (N_A.conj() - N_A).is_zero() and (N_B.conj() - N_B).is_zero()
    assert (N_A + N_B) == L1(Cyc.rat(Fraction(13, 20))
                             - Cyc.rat(Fraction(1, 10)) * SQRT6), "n_a+n_b form"
    assert _pos_quad(Fraction(13, 20), Fraction(-1, 10), 6), "n_a+n_b not positive"
    # (n_a n_b > 0 as the square of a real nonzero; with n_a + n_b > 0 and both
    # real, n_a > 0 and n_b > 0; with N_k > 0 the diagonal Λ_kk = n_k/N_k > 0.)
    # (iii) vanishing 2×2 minors and (iv) phase coherence, off-diagonals nonzero
    for k in range(3):
        for l in range(k + 1, 3):
            assert (lam[k][l] * lam[k][l].conj()
                    - lam[k][k] * lam[l][l]).is_zero(), "2×2 minor nonzero"
    assert (lam[0][1] * lam[1][2] - lam[0][2] * lam[1][1]).is_zero(), "phase incoherent"
    assert not lam[0][1].is_zero() and not lam[0][2].is_zero(), "off-diagonal vanishes"

    # 1) the 18 exact overlap identities
    claimed = {0: A_VAL, 1: B_VAL, 2: C_VAL}
    names = {0: "a", 1: "b", 2: "c"}
    profile_counts = []
    overlaps_table = []
    for bi, cols in enumerate(triple):
        counts = {0: 0, 1: 0, 2: 0}
        for ci, col in enumerate(cols):
            s = []
            for w in eig:
                ip = Cyc()
                for x, y in zip(col, w):
                    ip = ip + x.conj() * y
                s.append(cyc_to_l1(ip))
            p = L1.rat(0)
            for k in range(3):
                for l in range(3):
                    p = p + lam[k][l] * s[k].conj() * s[l]
            match = None
            for key, val in claimed.items():
                if (p - cyc_to_l1(val)).is_zero():
                    match = key
                    break
            assert match is not None, f"overlap (basis {bi}, col {ci}) ∉ {{a,b,c}}"
            counts[match] += 1
            overlaps_table.append({"basis": bi, "column": ci, "value": names[match]})
        assert counts == {0: 2, 1: 2, 2: 2}, f"basis {bi} profile not democratic"
        profile_counts.append(counts)

    # 2) Lemma-1 closed form: f = 1 − (36/5)Σ(x−1/6)² over {a,b,c} equals W
    sixth = Cyc.rat(Fraction(1, 6))
    ssum = Cyc()
    for val in (A_VAL, B_VAL, C_VAL):
        d = val - sixth
        ssum = ssum + d * d
    f_exact = Cyc.rat(1) - Cyc.rat(Fraction(36, 5)) * ssum
    assert f_exact == W_EXACT, "Lemma-1 sum ≠ (88+3√6)/100"

    # 2b) BONUS exact fact: each joint eigenvector ŵ_k = w_k/√N_k sits at
    #     feasibility EXACTLY 4/5 (coinciding with — not derived from — the
    #     product-ceiling value)
    four_fifths = Cyc.rat(Fraction(4, 5))
    inv_n = [N0.inv(), N1.inv(), N2.inv()]
    for k, w in enumerate(eig):
        ssum_k = Cyc()
        for cols in triple:
            for col in cols:
                ip = Cyc()
                for x, y in zip(col, w):
                    ip = ip + x.conj() * y
                p = ip * ip.conj() * inv_n[k]
                dlt = p - sixth_c
                ssum_k = ssum_k + dlt * dlt
        f_k = Cyc.rat(1) - Cyc.rat(Fraction(6, 5)) * ssum_k
        assert f_k == four_fifths, f"eigenvector {k} feasibility ≠ 4/5"

    # 3) symmetric functions of the profile (exact corollaries)
    e1 = A_VAL + B_VAL + C_VAL
    e2 = A_VAL * B_VAL + A_VAL * C_VAL + B_VAL * C_VAL
    e3 = A_VAL * B_VAL * C_VAL
    assert e1 == Cyc.rat(Fraction(1, 2))
    assert e2 == (Cyc.rat(36) + SQRT6) * Cyc.rat(Fraction(1, 480))
    assert e3 == (Cyc.rat(444) + Cyc.rat(59) * SQRT6) * Cyc.rat(Fraction(1, 144000))

    print("EXACT STAGE — all identities verified in Q(ζ₂₄)(√5):")
    print("  • joint eigenbasis: norms 3(3±√3), pairwise orthogonal")
    print("  • triple exactly orthonormal + mutually unbiased (Lemma-1 hypotheses)")
    print("  • coefficient Gram Λ: Hermitian, positive diagonal, rank-1 (a genuine vector)")
    print("  • 18/18 overlaps ∈ {a, b, c}; every basis sees {a,a,b,b,c,c}")
    print("  • f(v*) = 1 − (36/5)Σ(x−1/6)² = (88+3√6)/100 EXACTLY")
    print("  • each joint eigenvector ŵ_k sits at feasibility EXACTLY 4/5")
    print("  • e1 = 1/2, e2 = (36+√6)/480, e3 = (444+59√6)/144000")

    # ---------- numeric cross-check (sanity only) ---------------------------
    import numpy as np
    from mub6_projector_polytope_invariants import CHAINS
    from mub6_projector_polytope_wall_study import Room

    lam_diag = [math.sqrt(complex(x).real) for x in
                (complex(N_B) / complex(N0).real,
                 complex(N_C) / complex(N1).real,
                 complex(N_A) / complex(N2).real)]
    phases = [cmath.exp(-1j * math.pi / 3), cmath.exp(1j * math.pi / 3), 1.0]
    v_num = np.zeros(6, dtype=complex)
    for k, w in enumerate(eig):
        wx = np.array([complex(x) for x in w])
        v_num += lam_diag[k] * phases[k] * wx
    v_num /= np.linalg.norm(v_num)
    room = Room(6, CHAINS[6], "d=6 known triple")
    f_num = room.feasibility(v_num)
    w_num = (88 + 3 * math.sqrt(6)) / 100
    print(f"\nNUMERIC CROSS-CHECK: f(v*) = {f_num:.15f} vs W = {w_num:.15f} "
          f"(|Δ| = {abs(f_num - w_num):.2e})")
    assert abs(f_num - w_num) < 1e-12

    result = {
        "schema": "invariant_systems.mub6_d6_wall_attainment_exact.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "theorem": ("attainment: max feasibility after the d=6 triple "
                    "{Z2xZ3, X2xQ0, Y2xQ1} is >= (88+3*sqrt(6))/100, witnessed "
                    "by an explicit algebraic vector. This module proves the "
                    "lower-bound (attainment) half only; the matching global "
                    "upper bound max f <= W is certified separately by "
                    "mub6_global_wall_exact_certificate.py + "
                    "mub6_transport_closure_exact.py and independently checked "
                    "by verify_global_certificate.py, making max f = W a "
                    "two-sided exact theorem"),
        "witness": {
            "eigenspace": "dim-3 e^{-i pi/12}-eigenspace of U = (HS)x(F diag(1,w̄,w̄))",
            "joint_basis_g": "I2 x X3Z3 eigenvalues 1, w, w^2",
            "coefficients": "sqrt(n_b/N0) e^{-i pi/3}, sqrt(n_c/N1) e^{+i pi/3}, sqrt(n_a/N2)",
            "n_a": "(13 + 2*sqrt(30) - 3*sqrt(5) - 2*sqrt(6))/40",
            "n_b": "(13 - 2*sqrt(30) + 3*sqrt(5) - 2*sqrt(6))/40",
            "n_c": "(7 + 2*sqrt(6))/20",
            "norms": "N0 = N2 = 3(3+sqrt(3)), N1 = 3(3-sqrt(3))",
        },
        "profile": {
            "a": "(21 + 6*sqrt(2) - 3*sqrt(3) + sqrt(6))/120",
            "b": "(21 - 6*sqrt(2) + 3*sqrt(3) + sqrt(6))/120",
            "c": "(9 - sqrt(6))/60",
            "e1": "1/2", "e2": "(36 + sqrt(6))/480",
            "e3": "(444 + 59*sqrt(6))/144000",
            "field": "Q(sqrt(2), sqrt(3)); a,b conjugate, c fixed",
            "democratic": "every basis sees {a,a,b,b,c,c}",
        },
        "verification": {
            "arithmetic": "exact Fractions in Q(zeta_24)(sqrt5), degree 16",
            "identities_checked": ["triple orthonormality (exact)",
                                    "triple mutual unbiasedness (exact 1/6)",
                                    "3 eigenvector norms", "3 orthogonality",
                                    "sum n_k = 1", "4 radical denestings",
                                    "Lambda Hermitian + positive diagonal (exact ordered-field) + vanishing 2x2 minors + phase coherence + nonzero off-diagonals",
                                    "18 overlap identities",
                                    "3 per-basis democratic counts",
                                    "Lemma-1 sum = W", "e1, e2, e3",
                                    "joint eigenvectors at exactly 4/5"],
            "overlap_assignments": overlaps_table,
            "numeric_cross_check_abs_err": abs(f_num - w_num),
        },
        "non_claims": [
            "the_upper_bound_max_f_le_W_is_not_proven_here_certificate_lanes_own_it",
            "lemma_1_is_proved_in_PRODUCT_CEILING_LAW_md_not_re_derived_here",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"evidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
