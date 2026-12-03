#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Exact witness ztilde vector z* in E8 = Q(sqrt2,sqrt3,sqrt5) (real, deg 8).

v* = sum_k lambda_k w_k (attainment module); individual lambda_k need
nested radicals, but ztilde(v*) only needs PAIRWISE products:
  mu_kl  = lambda_k lambda_l        (no bar)   = ph2_k * Lambda_kl,
  Lambda = coefficient_gram() = conj(lambda)_k lambda_l,
  ph2    = (zeta^-8, zeta^8, 1)     (squares of the witness phases),
all of which DENEST into K = Q(zeta24)(sqrt5) (verified exactly here).

z* entries are degree-(2,2) in (v*, conj v*) => products of two pairwise
products => exact in K; real (asserted componentwise) => in the real
subfield E8.  Output: (441, 8) object Fraction components.
"""
from __future__ import annotations

from fractions import Fraction

import numpy as np

from mub6_d6_wall_attainment_exact import (
    Cyc, L1, W0, W1, W2, coefficient_gram, cyc_to_l1)
from mub6_xspace_level2_certificate import PAIRS21, IU21
import mub6_gw_exact_core as core

F0 = Fraction(0)


def l1_to_e8(x: L1) -> tuple:
    """L1 (= p + q*sqrt5, p,q in Cyc) -> 8 real components (1,s2,s3,s6,
    s5,s10,s15,s30); asserts the value is real."""
    p_re, p_im = core.cyc_to_cf4(x.p)
    q_re, q_im = core.cyc_to_cf4(x.q)
    assert all(c == 0 for c in p_im) and all(c == 0 for c in q_im), \
        "l1_to_e8: value not real"
    return tuple(p_re) + tuple(q_re)


def l1_pair(x: L1) -> tuple:
    """L1 -> (re-E8, im-E8) component tuples."""
    p_re, p_im = core.cyc_to_cf4(x.p)
    q_re, q_im = core.cyc_to_cf4(x.q)
    return tuple(p_re) + tuple(q_re), tuple(p_im) + tuple(q_im)


def build_witness_products() -> dict:
    """mu[k][l] = lambda_k lambda_l, lam_bar[k][l] = conj(lambda_k) lambda_l
    (both L1); exact symmetry/Hermiticity asserted."""
    lam = coefficient_gram()                       # conj(l_k) l_l
    ph2 = [L1(Cyc.zeta(-8)), L1(Cyc.zeta(8)), L1(Cyc.rat(1))]
    mu = [[ph2[k] * lam[k][l] for l in range(3)] for k in range(3)]
    for k in range(3):
        for l in range(3):
            assert (mu[k][l] - mu[l][k]).is_zero(), "mu not symmetric"
            assert (lam[k][l].conj() - lam[l][k]).is_zero()
    return {"mu": mu, "lam": lam}


def build_zstar() -> dict:
    """Exact z* = ztilde(v*): (441, 8) Fractions + float view + int form."""
    prods = build_witness_products()
    mu, lam = prods["mu"], prods["lam"]
    eig = [[cyc_to_l1(x) for x in w] for w in (W0, W1, W2)]
    # pair-products P[i][j] = v*_i v*_j  and  H[i][j] = conj(v*_i) v*_j
    pmat = [[L1.rat(0) for _ in range(6)] for _ in range(6)]
    hmat = [[L1.rat(0) for _ in range(6)] for _ in range(6)]
    for i in range(6):
        for j in range(6):
            for k in range(3):
                for l in range(3):
                    pmat[i][j] = pmat[i][j] + mu[k][l] * eig[k][i] * eig[l][j]
                    hmat[i][j] = hmat[i][j] + lam[k][l] \
                        * eig[k][i].conj() * eig[l][j]
    sq2 = L1(Cyc.zeta(3) + Cyc.zeta(-3))
    # s_p = w_p * v_i v_j  (pair p = (i,j), w_p = sqrt2 off-diagonal)
    s_vec = []
    for (i, j) in PAIRS21:
        x = pmat[i][j]
        if i != j:
            x = sq2 * x
        s_vec.append(x)
    # ss*_{pq} = s_p conj(s_q); conj(s_q) needs conj(v_i v_j) = conj entries:
    # conj(P[i][j]) works because conj is exact in L1
    z = np.empty((441, 8), dtype=object)
    for p in range(21):
        val = s_vec[p] * s_vec[p].conj()
        z[p, :] = l1_to_e8(val)
    for k, (i, j) in enumerate(zip(*IU21)):
        prod = s_vec[i] * s_vec[j].conj()
        re8, im8 = l1_pair(prod)
        z[21 + k, :] = re8
        z[231 + k, :] = im8
    # apply the sqrt2 weights on off-diagonal coords: sqrt2 * (a + b*s2 +
    # c*s3 + e*s6) = 2b + a*s2 + 2e*s3 + c*s6  (and same on the sqrt5 half)
    for row in list(range(21, 441)):
        a = z[row].copy()
        z[row, 0], z[row, 1] = 2 * a[1], a[0]
        z[row, 2], z[row, 3] = 2 * a[3], a[2]
        z[row, 4], z[row, 5] = 2 * a[5], a[4]
        z[row, 6], z[row, 7] = 2 * a[7], a[6]
    zf = core.e8_to_float(
        np.array([[float(x) for x in r] for r in z], dtype=np.float64))
    flat = [Fraction(x) for x in z.reshape(-1)]
    num, den = core.fraction_array_to_int(flat, (441, 8))
    return {"frac": z, "float": zf, "num": num, "den": den}
