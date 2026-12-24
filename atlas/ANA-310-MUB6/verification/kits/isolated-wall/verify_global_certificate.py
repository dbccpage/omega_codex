#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Minimal INDEPENDENT verifier for the d=6 global-wall exact certificate.

THEOREM CERTIFIED.  For the canonical MUB triple {Z2(x)Z3, X2(x)Q0,
Y2(x)Q1} of C^6 and every v in C^6:

    sum_{j=1..18} (|<w_j, v>|^2 - |v|^2/6)^2  >=  c |v|^4,
    c = (4 - sqrt6)/40 = (5/6)(1 - W),   W = (88 + 3 sqrt6)/100,

equivalently  max_{|v|=1} f(v) <= W  for the feasibility functional
f(v) = 1 - (6/5) sum_j (|<w_j,v>|^2 - 1/6)^2 (the exact algebraic
relation of the committed product-ceiling lemma).

WHAT THIS SCRIPT IS.  A self-contained, standard-library-only checker
(python3, `fractions.Fraction` + exact integers; no numpy, no sympy, no
imports from the construction pipeline).  It does NOT rebuild Q and does
not rerun any construction heuristic: it LOADS the stored exact
certificate matrix Q and the stored PSD witness (W block + 71 kernel
columns) from the committed evidence artifacts and re-proves, in exact
arithmetic, everything the theorem needs:

  [A] WELL-FORMEDNESS  of the stored Q over Q(sqrt2,sqrt3)
      (basis (1,sqrt2,sqrt3,sqrt6), one common integer denominator,
      upper triangle; Q is symmetric by definition of the format).
  [B] IDENTITY (full symbolic expansion, no sampling):
        ztilde(v)^T Q ztilde(v) = G_hom(v) * |v|^4   as polynomials,
      where G_hom(v) = sum_j (|<w_j,v>|^2 - |v|^2/6)^2 - c|v|^4 and
      ztilde is the published level-2 Veronese lift (441 real coords,
      conventions restated below).  Both sides are bidegree-(4,4) forms;
      they are expanded coefficient-by-coefficient on the monomial basis
      v^alpha conj(v)^beta (alpha, beta degree-4 multi-indices, 126 each).
      Since these monomials are linearly independent functions on C^6,
      coefficient equality is EQUIVALENT to the polynomial identity --
      this check is complete, not statistical.  The triple {w_j} is
      rebuilt from first principles inside this file (exact arithmetic
      over Q(sqrt2,sqrt3) re/im parts), with orthonormality and mutual
      unbiasedness re-proved exactly.
  [C] PSD OF Q (exact congruence + kernel-kill argument):
        (1) Q k = 0 exactly for the 71 stored kernel columns K
            (entries in Q(sqrt2,sqrt3,sqrt5));
        (2) S = W^T Q W is exactly symmetric, has strictly positive
            diagonal and is strictly diagonally dominant -- every
            comparison decided by EXACT sign certification of field
            elements (integer interval enclosures of sqrt2, sqrt3, sqrt6
            via math.isqrt, refined until strict);  by Gershgorin all
            eigenvalues of S are > 0;
        (3) [W | K] is invertible: its determinant is nonzero modulo a
            prime p == -1 (mod 120) under an explicit ring embedding of
            Q(sqrt2,sqrt3,sqrt5) (all denominators invertible mod p);
            a nonzero residue certifies a nonzero real determinant.
      Then every x in R^441 is x = W a + K b, and since Q = Q^T and
      QK = 0:  x^T Q x = a^T S a >= 0.  So Q is PSD with a 71-dim kernel.

  [B] + [C] give, for every v:  G_hom(v)|v|^4 = ztilde(v)^T Q ztilde(v)
  >= 0, hence G_hom(v) >= 0 for v != 0 (divide by |v|^4 > 0), which is
  the theorem.  QED.

WHAT THIS SCRIPT DOES NOT DEPEND ON.  The group theory, the invariant
basis, the float interior-point/AP stage, the Bareiss solve, the
exactification -- none of the construction pipeline is imported,
re-implemented or trusted.  Only the published COORDINATE CONVENTIONS
are shared (they are part of the statement, not of the construction):

  PAIRS21 = [(i,j) for i in range(6) for j in range(i,6)]      (21)
  s_p(v)  = v_i v_j        if i == j   (p = (i,j) in PAIRS21)
          = sqrt2 v_i v_j  if i <  j
  IU21    = row-major upper-triangle pairs (i<j) of 21          (210)
  ztilde_a(v) = |s_a|^2                            a in [0,21)
  ztilde_{21+k}  = sqrt2 Re(s_i conj(s_j))         (i,j) = IU21[k]
  ztilde_{231+k} = sqrt2 Im(s_i conj(s_j))         (i,j) = IU21[k]

INPUTS (relative to this file):
  evidence/global-wall-certificate-Q-exact.json[.gz]   (the stored Q;
      the .gz is a transparent gzip container -- the artifact is the
      decompressed JSON byte stream)
  evidence/global-wall-certificate-psd-witness.json    (W block, kernel)

USAGE:   python3 verify_global_certificate.py [--evidence-dir DIR]
Exit code 0 iff every check passes.  Expected runtime: tens of minutes
(pure-python exact big-integer arithmetic; the heavy steps are the two
exact congruence products S = W^T Q W and Q K).
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from fractions import Fraction

F0, F1 = Fraction(0), Fraction(1)

# ---------------------------------------------------------------------------
# exact arithmetic in F4 = Q(sqrt2, sqrt3), basis (1, sqrt2, sqrt3, sqrt6)
# ---------------------------------------------------------------------------
# multiplication of basis elements: B[i]*B[j] = MULT[i][j] = (k, m) meaning
# m * B[k]   (sqrt2*sqrt3 = sqrt6, sqrt2*sqrt6 = 2 sqrt3, ...)
F4_MULT = (((0, 1), (1, 1), (2, 1), (3, 1)),
           ((1, 1), (0, 2), (3, 1), (2, 2)),
           ((2, 1), (3, 1), (0, 3), (1, 3)),
           ((3, 1), (2, 2), (1, 3), (0, 6)))


def f4_mul(a, b):
    """Product of two F4 numbers as length-4 sequences (ints/Fractions)."""
    out = [0, 0, 0, 0]
    for i in range(4):
        ai = a[i]
        if not ai:
            continue
        for j in range(4):
            bj = b[j]
            if not bj:
                continue
            k, m = F4_MULT[i][j]
            out[k] += ai * bj * m
    return out


def f4_sign(comps):
    """Exact sign of comps[0] + comps[1] sqrt2 + comps[2] sqrt3 +
    comps[3] sqrt6 (integer components).  Integer interval enclosures
    r_d <= 2^p sqrt(d) <= r_d + 1 with r_d = isqrt(d 4^p), refined until
    the sign is strict.  Returns 0 only for the exact zero element."""
    c = [int(x) for x in comps]
    if not any(c):
        return 0
    p = 32
    while True:
        s = 1 << p
        tot = c[0] * s
        err = 0
        for x, d in ((c[1], 2), (c[2], 3), (c[3], 6)):
            if x:
                tot += x * math.isqrt(d * s * s)
                err += abs(x)          # each radical enclosed within 1/2^p
        if tot > err:
            return 1
        if tot < -err:
            return -1
        p *= 2
        if p > 1 << 22:
            raise AssertionError("sign refinement runaway (true zero?)")


def f4_lower_bound(comps, p: int = 96) -> Fraction:
    """Certified rational LOWER bound for an F4 element (int components)."""
    s = 1 << p
    tot = comps[0] * s
    for x, d in ((comps[1], 2), (comps[2], 3), (comps[3], 6)):
        r = math.isqrt(d * s * s)      # r <= s sqrt(d) <= r + 1
        tot += x * r if x >= 0 else x * (r + 1)
    return Fraction(tot, s)


# ---------------------------------------------------------------------------
# complex numbers over F4: pairs (re, im) of length-4 Fraction lists
# ---------------------------------------------------------------------------
def cf4(re=(0, 0, 0, 0), im=(0, 0, 0, 0)):
    return ([Fraction(x) for x in re], [Fraction(x) for x in im])


def cf4_mul(a, b):
    ar, ai = a
    br, bi = b
    re = [x - y for x, y in zip(f4_mul(ar, br), f4_mul(ai, bi))]
    im = [x + y for x, y in zip(f4_mul(ar, bi), f4_mul(ai, br))]
    return (re, im)


def cf4_add(a, b):
    return ([x + y for x, y in zip(a[0], b[0])],
            [x + y for x, y in zip(a[1], b[1])])


def cf4_conj(a):
    return (list(a[0]), [-x for x in a[1]])


def cf4_is(a, re=(0, 0, 0, 0), im=(0, 0, 0, 0)):
    return (all(x == y for x, y in zip(a[0], re))
            and all(x == y for x, y in zip(a[1], im)))


CF4_ZERO = cf4()
CF4_ONE = cf4(re=(1, 0, 0, 0))

# ---------------------------------------------------------------------------
# the canonical triple, rebuilt from first principles.
# Constants (all complex numbers with re/im in F4):
#   1/sqrt2 = sqrt2/2,  1/sqrt3 = sqrt3/3,  i,
#   omega = e^{2 pi i/3} = -1/2 + i sqrt3/2.
# Bases: Z2(x)Z3 = identity columns; X2(x)Q0; Y2(x)Q1 with
#   X2 = [[1,1],[1,-1]]/sqrt2,  Y2 = [[1,1],[i,-i]]/sqrt2,
#   Q0[j][m] = omega^{jm}/sqrt3,  Q1[j][m] = omega^{j^2+mj}/sqrt3,
# tensor columns indexed (m2, m3), entry rows j = 3*j2 + j3.
# ---------------------------------------------------------------------------
INV_S2 = cf4(re=(0, Fraction(1, 2), 0, 0))
INV_S3 = cf4(re=(0, 0, Fraction(1, 3), 0))
IMAG = cf4(im=(1, 0, 0, 0))
OMEGA = cf4(re=(Fraction(-1, 2), 0, 0, 0), im=(0, 0, Fraction(1, 2), 0))


def omega_pow(k):
    out = CF4_ONE
    for _ in range(k % 3):
        out = cf4_mul(out, OMEGA)
    return out


def build_triple():
    """Returns 18 columns (3 bases x 6), each a list of 6 cf4 entries."""
    z2 = [[CF4_ONE, CF4_ZERO], [CF4_ZERO, CF4_ONE]]
    x2 = [[INV_S2, INV_S2], [INV_S2, cf4_mul(cf4(re=(-1, 0, 0, 0)), INV_S2)]]
    minus_i = cf4_mul(cf4(re=(-1, 0, 0, 0)), IMAG)
    y2 = [[INV_S2, INV_S2], [cf4_mul(IMAG, INV_S2), cf4_mul(minus_i, INV_S2)]]
    z3 = [[CF4_ONE if j == m else CF4_ZERO for m in range(3)]
          for j in range(3)]
    q0 = [[cf4_mul(omega_pow(j * m), INV_S3) for m in range(3)]
          for j in range(3)]
    q1 = [[cf4_mul(omega_pow(j * j + m * j), INV_S3) for m in range(3)]
          for j in range(3)]
    cols = []
    for b2, b3 in ((z2, z3), (x2, q0), (y2, q1)):
        for m2 in range(2):
            for m3 in range(3):
                cols.append([cf4_mul(b2[j2][m2], b3[j3][m3])
                             for j2 in range(2) for j3 in range(3)])
    assert len(cols) == 18
    return cols


def check_triple_is_mub(cols) -> None:
    """Exact orthonormality of each basis + |<a,b>|^2 = 1/6 across bases."""
    def inner(u, w):                       # <u, w> = sum conj(u_i) w_i
        acc = CF4_ZERO
        for i in range(6):
            acc = cf4_add(acc, cf4_mul(cf4_conj(u[i]), w[i]))
        return acc
    for b in range(3):
        for m in range(6):
            for mm in range(m, 6):
                ip = inner(cols[6 * b + m], cols[6 * b + mm])
                want = CF4_ONE if m == mm else CF4_ZERO
                assert cf4_is(ip, want[0], want[1]), ("orthonormality", b, m, mm)
    sixth = (Fraction(1, 6), F0, F0, F0)
    for b1 in range(3):
        for b2 in range(b1 + 1, 3):
            for m in range(6):
                for mm in range(6):
                    ip = inner(cols[6 * b1 + m], cols[6 * b2 + mm])
                    mod2 = cf4_add(cf4_mul(ip, cf4_conj(ip)), CF4_ZERO)
                    assert all(x == 0 for x in mod2[1])
                    assert tuple(mod2[0]) == sixth, ("unbiasedness", b1, b2, m, mm)


# ---------------------------------------------------------------------------
# bidegree-(p,p) forms on C^6 as coefficient dicts
#   keys (alpha, beta): alpha, beta sorted index tuples (the monomial
#   v^alpha conj(v)^beta); values cf4 coefficients.
# ---------------------------------------------------------------------------
def form_mul(f, g):
    out = {}
    for (a1, b1), c1 in f.items():
        for (a2, b2), c2 in g.items():
            key = (tuple(sorted(a1 + a2)), tuple(sorted(b1 + b2)))
            prod = cf4_mul(c1, c2)
            if key in out:
                out[key] = cf4_add(out[key], prod)
            else:
                out[key] = prod
    return out


def form_add_inplace(f, g, scale=None):
    for key, c in g.items():
        v = cf4_mul(scale, c) if scale is not None else c
        if key in f:
            f[key] = cf4_add(f[key], v)
        else:
            f[key] = v


C_F4 = (Fraction(1, 10), F0, F0, Fraction(-1, 40))    # c = (4 - sqrt6)/40
W_F4 = (Fraction(88, 100), F0, F0, Fraction(3, 100))  # W = (88 + 3 sqrt6)/100
assert tuple(Fraction(5, 6) * ((F1 if k == 0 else F0) - W_F4[k])
             for k in range(4)) == C_F4, "c = (5/6)(1 - W) relation broken"


def build_rhs_form(cols):
    """G_hom(v) * |v|^4 as a (4,4)-form dict, exact Fractions.
    G_hom(v) = sum_j (|<w_j,v>|^2 - |v|^2/6)^2 - c |v|^4."""
    norm2 = {((i,), (i,)): CF4_ONE for i in range(6)}      # |v|^2
    n4 = form_mul(norm2, norm2)                            # |v|^4
    g = {}
    for w in cols:
        bj = {}
        for i in range(6):
            for k in range(6):
                c = cf4_mul(cf4_conj(w[i]), w[k])
                if any(c[0]) or any(c[1]):
                    bj[((i,), (k,))] = c
        for i in range(6):                                 # - |v|^2 / 6
            key = ((i,), (i,))
            dec = cf4(re=(Fraction(-1, 6), 0, 0, 0))
            bj[key] = cf4_add(bj[key], dec) if key in bj else dec
        form_add_inplace(g, form_mul(bj, bj))
    minus_c = cf4(re=tuple(-x for x in C_F4))
    form_add_inplace(g, n4, scale=minus_c)                 # - c |v|^4
    return form_mul(g, n4)                                 # G_hom * |v|^4


# ---------------------------------------------------------------------------
# stored-artifact loading + well-formedness
# ---------------------------------------------------------------------------
PAIRS21 = [(i, j) for i in range(6) for j in range(i, 6)]
IU21 = [(i, j) for i in range(21) for j in range(i + 1, 21)]
N_LIFT = 441


def open_maybe_gz(path: str):
    """Open path or path+'.gz' (gzip is a transparent container; the
    canonical artifact is the decompressed JSON byte stream)."""
    import gzip
    if os.path.exists(path):
        return open(path, "rt")
    if os.path.exists(path + ".gz"):
        return gzip.open(path + ".gz", "rt")
    raise FileNotFoundError(path)


def load_q_artifact(path: str) -> dict:
    with open_maybe_gz(path) as fh:
        art = json.load(fh)
    assert art.get("field") == "Q(sqrt2,sqrt3)", "unexpected field"
    assert art.get("basis") == ["1", "sqrt2", "sqrt3", "sqrt6"], "basis order"
    assert int(art.get("n", 0)) == N_LIFT, "dimension"
    den = int(art["denominator"])
    assert den > 0, "denominator must be positive"
    seen = set()
    tri = []
    maxbits = 1
    for e in art["entries"]:
        i, j = int(e[0]), int(e[1])
        comps = tuple(int(x) for x in e[2:6])
        assert 0 <= i <= j < N_LIFT, ("index out of range", i, j)
        assert (i, j) not in seen, ("duplicate entry", i, j)
        assert any(comps), ("explicit zero entry", i, j)
        seen.add((i, j))
        tri.append((i, j, comps))
        for x in comps:
            b = abs(x).bit_length()
            if b > maxbits:
                maxbits = b
    return {"den": den, "tri": tri, "nnz_upper": len(tri),
            "max_comp_bits": maxbits, "meta": art.get("provenance", {})}


def load_psd_witness(path: str) -> dict:
    with open(path, "r") as fh:
        art = json.load(fh)
    w = art["W"]["entries"]
    assert len(w) == N_LIFT and all(len(r) == 370 for r in w), "W shape"
    w = [[int(x) for x in row] for row in w]
    k = art["kernel"]["columns"]
    assert len(k) == N_LIFT and all(len(r) == 71 for r in k), "K shape"
    assert all(len(c) == 8 for r in k for c in r), "K component count"
    k = [[[int(x) for x in c] for c in row] for row in k]
    dens = [int(x) for x in art["kernel"]["dens"]]
    assert len(dens) == 71 and all(d > 0 for d in dens), "kernel dens"
    assert art["kernel"]["basis"] == ["1", "sqrt2", "sqrt3", "sqrt6",
                                      "sqrt5", "sqrt10", "sqrt15", "sqrt30"]
    wb = max(abs(x).bit_length() for row in w for x in row)
    kb = max((abs(x).bit_length() for row in k for c in row for x in c),
             default=1)
    return {"W": w, "K": k, "dens": dens, "w_bits": wb, "k_bits": kb}


# ---------------------------------------------------------------------------
# [B] LHS: full symbolic expansion of ztilde(v)^T Q ztilde(v)
# ---------------------------------------------------------------------------
# ztilde_a as a sparse combination  ztilde_a = sum L_a[(p,q)] s_p conj(s_q):
#   a < 21:    {(a,a): 1}
#   a = 21+k:  {(i,j): sqrt2/2, (j,i): sqrt2/2}            (i,j) = IU21[k]
#   a = 231+k: {(i,j): -i sqrt2/2, (j,i): +i sqrt2/2}
# (from Re z = (z + conj z)/2, Im z = -i(z - conj z)/2, conj(s_i conj s_j)
#  = s_j conj(s_i)).  Together with s_p = w_p v_{p0} v_{p1} (w_p = sqrt2
# off-diagonal) each product ztilde_a ztilde_b lands on monomials
# v^alpha conj(v)^beta with an explicit F4 weight.
HALF_S2_RE = cf4(re=(0, Fraction(1, 2), 0, 0))
MINUS_I_HALF_S2 = cf4(im=(0, Fraction(-1, 2), 0, 0))
PLUS_I_HALF_S2 = cf4(im=(0, Fraction(1, 2), 0, 0))


def build_ztilde_terms():
    terms = [[(a, a, CF4_ONE)] for a in range(21)]
    for (i, j) in IU21:
        terms.append([(i, j, HALF_S2_RE), (j, i, HALF_S2_RE)])
    for (i, j) in IU21:
        terms.append([(i, j, MINUS_I_HALF_S2), (j, i, PLUS_I_HALF_S2)])
    assert len(terms) == N_LIFT
    return terms


LHS_SCALE = 4    # weights below have denominators dividing 4


def build_lhs_form(qa: dict) -> dict:
    """Expand sum_{a,b} Q_ab ztilde_a ztilde_b on the monomial basis.
    Returns dict {(alpha, beta): [re0..re3, im0..im3] ints}; true
    coefficient = ints / (LHS_SCALE * den)."""
    terms = build_ztilde_terms()
    e2 = [0 if i == j else 1 for (i, j) in PAIRS21]   # sqrt2 power of s_p
    out: dict = {}
    t0 = time.time()
    for n_done, (a, b, comps) in enumerate(qa["tri"]):
        mult = 1 if a == b else 2                     # Q symmetric
        for (p, q, ca) in terms[a]:
            for (r, t, cb) in terms[b]:
                w = cf4_mul(ca, cb)
                e = e2[p] + e2[r] + e2[q] + e2[t]
                sq = [0, 0, 0, 0]
                sq[e % 2] = (1 << (e // 2)) * mult * LHS_SCALE
                wre = f4_mul(w[0], sq) if any(w[0]) else None
                wim = f4_mul(w[1], sq) if any(w[1]) else None
                key = (tuple(sorted(PAIRS21[p] + PAIRS21[r])),
                       tuple(sorted(PAIRS21[q] + PAIRS21[t])))
                acc = out.get(key)
                if acc is None:
                    acc = [0] * 8
                    out[key] = acc
                for wpart, off in ((wre, 0), (wim, 4)):
                    if wpart is None:
                        continue
                    for cw in range(4):
                        x = wpart[cw]
                        if not x:
                            continue
                        assert x.denominator == 1, "weight scale broken"
                        xi = x.numerator
                        for cq in range(4):
                            nq = comps[cq]
                            if nq:
                                k, m = F4_MULT[cq][cw]
                                acc[off + k] += nq * (xi * m)
        if n_done % 20000 == 0:
            print(f"  [B] LHS expansion {n_done}/{len(qa['tri'])} "
                  f"t={time.time()-t0:.0f}s", flush=True)
    return out


def check_identity(lhs: dict, rhs: dict, den: int) -> int:
    """Exact coefficient-by-coefficient comparison.  LHS values are ints
    over LHS_SCALE*den; RHS values are cf4 Fractions.  Returns the number
    of monomial coefficients compared."""
    den_l = LHS_SCALE * den
    keys = set(lhs) | set(rhs)
    zero8 = [0] * 8
    for key in keys:
        li = lhs.get(key, zero8)
        rc = rhs.get(key)
        rvals = (list(rc[0]) + list(rc[1])) if rc is not None else zero8
        for c in range(8):
            rv = Fraction(rvals[c])
            # li[c]/den_l == rv  <=>  li[c]*rv.den == rv.num*den_l
            assert li[c] * rv.denominator == rv.numerator * den_l, \
                ("IDENTITY coefficient mismatch", key, c)
    return len(keys)


# ---------------------------------------------------------------------------
# [C] PSD: packed big-integer linear algebra (signed-digit packing)
# ---------------------------------------------------------------------------
# The 4 F4 components of each Q entry are packed into one integer
#   P = n0 + n1*2^SH + n2*2^(2 SH) + n3*2^(3 SH).
# All downstream operations are integer dot products with SMALL vectors;
# as long as every accumulated per-component value stays < 2^(SH-1) in
# absolute value, the components are recovered uniquely by balanced
# base-2^SH digit extraction.  This is exact integer arithmetic, merely
# laid out to cut interpreter overhead 4x.

def pack4(comps, sh):
    return (comps[0] + (comps[1] << sh) + (comps[2] << (2 * sh))
            + (comps[3] << (3 * sh)))


def unpack4(x, sh):
    half, mask = 1 << (sh - 1), (1 << sh) - 1
    out = []
    for _ in range(3):
        d = ((x + half) & mask) - half
        out.append(d)
        x = (x - d) >> sh
    assert abs(x) < half, "packing overflow (digit too large)"
    out.append(x)
    return out


def build_packed_q(qa: dict, sh: int):
    rows = [[0] * N_LIFT for _ in range(N_LIFT)]
    for (i, j, comps) in qa["tri"]:
        v = pack4(comps, sh)
        rows[i][j] = v
        rows[j][i] = v
    return rows


def check_kernel(prows, kmat, sh) -> None:
    """Q K = 0 exactly: for every kernel column k (E8 entries), every row
    a, and both sqrt5-halves, the combined F4 product components vanish."""
    t0 = time.time()
    for col in range(71):
        acc = [[0] * 8 for _ in range(N_LIFT)]
        for half in (0, 1):
            for cj in range(4):
                kvec = [kmat[b][col][4 * half + cj] for b in range(N_LIFT)]
                if not any(kvec):
                    continue
                for a in range(N_LIFT):
                    dot = sum(map(int.__mul__, prows[a], kvec))
                    if dot:
                        digits = unpack4(dot, sh)
                        for cq in range(4):
                            if digits[cq]:
                                k, m = F4_MULT[cq][cj]
                                acc[a][4 * half + k] += m * digits[cq]
        for a in range(N_LIFT):
            assert not any(acc[a]), ("Q K != 0", col, a)
        if col % 8 == 0:
            print(f"  [C1] kernel column {col}/71 t={time.time()-t0:.0f}s",
                  flush=True)


def compute_s_and_gershgorin(prows, wmat, sh) -> dict:
    """S = W^T Q W exactly (packed), symmetry asserted; strict positive
    diagonal + strict diagonal dominance via exact sign certification."""
    t0 = time.time()
    wcols = [[wmat[b][j] for b in range(N_LIFT)] for j in range(370)]
    s_packed = []
    for j in range(370):
        wj = wcols[j]
        tcol = [sum(map(int.__mul__, prows[a], wj)) for a in range(N_LIFT)]
        s_packed.append([sum(map(int.__mul__, wcols[i], tcol))
                         for i in range(370)])
        if j % 16 == 0:
            print(f"  [C2] S column {j}/370 t={time.time()-t0:.0f}s",
                  flush=True)
    s_mat = [[unpack4(s_packed[j][i], sh) for j in range(370)]
             for i in range(370)]
    s_packed = None                    # free ~0.5 GB
    for i in range(370):
        for j in range(i + 1, 370):
            assert s_mat[i][j] == s_mat[j][i], ("S not symmetric", i, j)
    print(f"  [C2] S assembled+symmetric t={time.time()-t0:.0f}s", flush=True)
    worst = None                       # (margin, diag) with min margin/diag
    for i in range(370):
        assert f4_sign(s_mat[i][i]) == 1, ("diagonal not positive", i)
        row_abs = [0, 0, 0, 0]
        for j in range(370):
            if j == i:
                continue
            comps = s_mat[i][j]
            sgn = f4_sign(comps)
            if sgn:
                for c in range(4):
                    row_abs[c] += sgn * comps[c]
        margin = [s_mat[i][i][c] - row_abs[c] for c in range(4)]
        assert f4_sign(margin) == 1, ("diagonal dominance fails at row", i)
        # margin_i/diag_i < margin_w/diag_w  <=>  (all four quantities > 0)
        # sign(margin_i*diag_w - margin_w*diag_i) == -1, exact in F4
        if worst is None or f4_sign(
                [a - b for a, b in zip(f4_mul(margin, worst[1]),
                                       f4_mul(worst[0], s_mat[i][i]))]) == -1:
            worst = (margin, s_mat[i][i], i)
        if i % 64 == 0:
            print(f"  [C2] gershgorin row {i}/370 t={time.time()-t0:.0f}s",
                  flush=True)
    return {"worst": worst, "seconds": round(time.time() - t0, 1)}


# ---------------------------------------------------------------------------
# [C3] det([W | K]) != 0 via an explicit embedding into F_p
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 3.3e24 (fixed witness set)."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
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


def embedding_primes(count: int, below: int = 1 << 26):
    """Primes p == -1 (mod 120): then 2, 3, 5 are quadratic residues and
    p == 3 (mod 4), so sqrt(a) = a^((p+1)/4) mod p."""
    out, n = [], below - (below % 120) - 1
    while len(out) < count and n > 120:
        if is_prime(n):
            out.append(n)
        n -= 120
    return out


def det_nonzero_mod_p(wmat, kmat, dens, p: int) -> bool:
    """Gaussian elimination mod p on the embedded 441x441 [W | K]."""
    r2 = pow(2, (p + 1) // 4, p)
    r3 = pow(3, (p + 1) // 4, p)
    r5 = pow(5, (p + 1) // 4, p)
    assert r2 * r2 % p == 2 and r3 * r3 % p == 3 and r5 * r5 % p == 5
    bas = [1, r2, r3, r2 * r3 % p]
    bas += [x * r5 % p for x in bas]
    rows = []
    for b in range(N_LIFT):
        row = [x % p for x in wmat[b]]
        for col in range(71):
            assert dens[col] % p, "kernel denominator not invertible mod p"
            v = sum(c * bb for c, bb in zip(kmat[b][col], bas)) % p
            row.append(v * pow(dens[col] % p, p - 2, p) % p)
        rows.append(row)
    for c in range(N_LIFT):
        piv = next((r for r in range(c, N_LIFT) if rows[r][c]), None)
        if piv is None:
            return False
        if piv != c:
            rows[c], rows[piv] = rows[piv], rows[c]
        inv = pow(rows[c][c], p - 2, p)
        rows[c] = [x * inv % p for x in rows[c]]
        base = rows[c]
        for r in range(c + 1, N_LIFT):
            f = rows[r][c]
            if f:
                rows[r] = [(x - f * y) % p for x, y in zip(rows[r], base)]
    return True


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    evdir = os.path.join(here, "evidence")
    if "--evidence-dir" in sys.argv:
        evdir = sys.argv[sys.argv.index("--evidence-dir") + 1]
    t_all = time.time()
    print("== MUB6 global-wall certificate: INDEPENDENT verification ==")
    print("   stdlib-only; no construction code imported; Q is LOADED,")
    print("   never rebuilt.", flush=True)

    # [A] load + well-formedness
    t0 = time.time()
    qa = load_q_artifact(os.path.join(
        evdir, "global-wall-certificate-Q-exact.json"))
    pw = load_psd_witness(os.path.join(
        evdir, "global-wall-certificate-psd-witness.json"))
    print(f"[A] PASS  well-formed Q: {qa['nnz_upper']} stored upper-triangle "
          f"entries, denominator {len(str(qa['den']))} digits, max component "
          f"{qa['max_comp_bits']} bits; W 441x370, K 441x71x8 "
          f"({time.time()-t0:.0f}s)", flush=True)

    # [B] identity by full symbolic expansion
    t0 = time.time()
    cols = build_triple()
    check_triple_is_mub(cols)
    print("[B]       canonical triple rebuilt; orthonormality + mutual "
          "unbiasedness exact", flush=True)
    rhs = build_rhs_form(cols)
    print(f"[B]       RHS form expanded: {len(rhs)} monomial coefficients "
          f"({time.time()-t0:.0f}s)", flush=True)
    lhs = build_lhs_form(qa)
    n_keys = check_identity(lhs, rhs, qa["den"])
    print(f"[B] PASS  IDENTITY ztilde^T Q ztilde = G_hom |v|^4: all "
          f"{n_keys} bidegree-(4,4) coefficients match exactly "
          f"({time.time()-t0:.0f}s)", flush=True)
    lhs = rhs = None                   # free the coefficient dictionaries

    # [C] exact PSD
    sh = (qa["max_comp_bits"]
          + 2 * max(pw["w_bits"], pw["k_bits"]) + 2 * 9 + 8)
    prows = build_packed_q(qa, sh)
    print(f"[C]       Q packed for exact congruence (digit width {sh} bits)",
          flush=True)
    t0 = time.time()
    check_kernel(prows, pw["K"], sh)
    print(f"[C1] PASS Q K = 0 exactly for all 71 kernel columns "
          f"({time.time()-t0:.0f}s)", flush=True)
    t0 = time.time()
    g = compute_s_and_gershgorin(prows, pw["W"], sh)
    margin, diag, row = g["worst"]
    rel_lb = f4_lower_bound(margin) / f4_lower_bound(diag)
    print(f"[C2] PASS S = W^T Q W symmetric, positive diagonal, STRICTLY "
          f"diagonally dominant (370/370 rows) ({time.time()-t0:.0f}s)")
    print(f"          worst margin at row {row}: exact F4 element with "
          f"component bit-lengths "
          f"{[abs(x).bit_length() for x in margin]};")
    print(f"          certified rational lower bound margin/diag "
          f">= {float(rel_lb):.6e}", flush=True)
    t0 = time.time()
    det_ok, det_p = False, None
    for p in embedding_primes(8):
        if det_nonzero_mod_p(pw["W"], pw["K"], pw["dens"], p):
            det_ok, det_p = True, p
            break
    assert det_ok, "[W|K] determinant vanished mod 8 embedding primes"
    print(f"[C3] PASS det[W | K] != 0 (nonzero residue mod p = {det_p}; "
          f"certifies invertibility over R) ({time.time()-t0:.0f}s)", flush=True)

    print("\n== VERDICT: ALL CHECKS PASS ==")
    print("   Q loaded from the committed artifact is symmetric PSD with the")
    print("   71-dim kernel killed exactly, and ztilde^T Q ztilde equals")
    print("   G_hom(v)|v|^4 as polynomials.  Hence for every v in C^6:")
    print("     sum_j (|<w_j,v>|^2 - |v|^2/6)^2 >= (4-sqrt6)/40 |v|^4,")
    print("   i.e. max_{|v|=1} f(v) <= W = (88+3 sqrt6)/100.")
    print(f"   total runtime {time.time()-t_all:.0f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
