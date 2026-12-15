#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Exact (4,4)-form coefficient transport for the global-wall certificate.
Both sides of the certificate identity are bidegree-(4,4) forms on C^6,
written as Hermitian coefficient matrices on Sym^4(C^6) (dim 126):

  LHS  ztilde(v)^T Q ztilde(v)      ->  c_L(Q)  (linear in Q, exact)
  RHS  G_hom(v) * |v|^4             ->  c_R     (exact, from the exact triple)

with q_m(v) = kappa_m v^alpha (kappa_m = sqrt(4!/alpha!)) the Sym^4
coordinates, F(v) = sum_{r,c} C[r,c] q_r(v) conj(q_c(v)).

Derivation (the transport lemma, verified exactly at random rational
points downstream):
  ztilde_a(v) = <E_a, s s*> = sum_ij conj(E_a)_ij s_i conj(s_j),
  s = Sym^2 coords of v, so
  z^T Q z = sum_{(ik),(jl)} c2[(ik),(jl)] (s_i s_k) conj(s_j s_l),
  c2[(ik),(jl)] = sum_ab Q_ab conj(E_a)_ij conj(E_b)_kl,
  and s_i s_k = P4w(ik) q_{m(ik)}  collapses c2 onto Sym^4.

All arithmetic: F4 = Q(sqrt2,sqrt3) components, int64 (with guards) for
the per-seed transport, Fractions (object arrays) for the fixed RHS.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction

import numpy as np

from mub6_d6_wall_attainment_exact import Cyc, build_triple, SQRT6
from mub6_xspace_level2_certificate import PAIRS21, IU21
import mub6_gw_exact_core as core
import mub6_gw_exact_group as G

F0, F1 = Fraction(0), Fraction(1)
MON4 = list(itertools.combinations_with_replacement(range(6), 4))   # 126
MON4_IDX = {m: k for k, m in enumerate(MON4)}
_KAPPA_SQ_F4 = {1: (1, 0, 0, 0), 4: (2, 0, 0, 0), 6: (0, 0, 0, 1),
                12: (0, 0, 2, 0), 24: (0, 0, 0, 2)}


def _kappa_f4(mon: tuple) -> tuple:
    mult = 1
    for _, grp in itertools.groupby(mon):
        mult *= math.factorial(len(list(grp)))
    k2 = 24 // mult
    t = _KAPPA_SQ_F4[k2]
    sq = core.f4_mul(np.array(t, dtype=np.int64), np.array(t, dtype=np.int64))
    assert list(sq) == [k2, 0, 0, 0], (mon, k2, list(sq))  # kappa^2 == k2
    return tuple(Fraction(x) for x in t)


def build_p4_tables() -> dict:
    """For each ordered pair (p, r) of Sym^2 indices (21*21 = 441 'slots'):
    target Sym^4 monomial index and exact F4 weight P4w = w_p*w_r/kappa_m.
    Returns int64 weight table at a common denominator."""
    w_pair = [F1 if i == j else None for (i, j) in PAIRS21]   # sqrt2 marker
    m_of = np.empty(441, dtype=np.int64)
    wts = []
    for p, (i, j) in enumerate(PAIRS21):
        for r, (k, l) in enumerate(PAIRS21):
            mon = tuple(sorted((i, j, k, l)))
            m_of[p * 21 + r] = MON4_IDX[mon]
            # w_p * w_r in F4: count sqrt2 factors
            n_s2 = (0 if i == j else 1) + (0 if k == l else 1)
            wpr = [F0] * 4
            if n_s2 == 0:
                wpr[0] = F1
            elif n_s2 == 1:
                wpr[1] = F1
            else:
                wpr[0] = Fraction(2)
            kinv = core.f4_scalar_inv(_kappa_f4(mon))
            prod = core.f4_mul(np.array(wpr, dtype=object),
                               np.array(kinv, dtype=object))
            wts.append(tuple(prod))
    den = 1
    for t in wts:
        d = core.frac_lcm(t)
        den = den * d // math.gcd(den, d)
    w_int = np.array([[int(x * den) for x in t] for t in wts],
                     dtype=np.int64)
    return {"m_of": m_of, "w_int": w_int, "den": den}


# --- c_L: per-Q transport to Sym^4 Hermitian coefficient matrix ---
class CLTransport:
    """Precomputes index/weight machinery; transform(Q_num) is exact int64.

    c_L[mr, mc] (complex-F4) with row = unbarred Sym^4 index.  Scaled
    result: returns ints; true c_L = ints / (q_den * 4 * p4den^2)."""

    def __init__(self) -> None:
        t = G.herm_entry_tables()
        self.ei, self.ej, self.ev = t["i"], t["j"], t["v"]
        p4 = build_p4_tables()
        self.m_of, self.w_int, self.p4den = p4["m_of"], p4["w_int"], p4["den"]
        # per (x,y) entry-slot combo: fixed scatter targets in the 126x126
        # output and fixed complex-F4 weight factors
        self.combos = []
        for x in range(2):
            for y in range(2):
                ik = self.ei[:, x][:, None] * 21 + self.ei[None, :, y]
                jl = self.ej[:, x][:, None] * 21 + self.ej[None, :, y]
                tgt = (self.m_of[ik] * 126 + self.m_of[jl]).ravel()
                evc = self.ev.copy()
                evc[:, :, 1, :] *= -1                 # conj of entry values
                wv = core.cf4_mul(evc[:, x][:, None], evc[None, :, y])
                wp = core.f4_mul(self.w_int[ik][..., None, :],
                                 self.w_int[jl][..., None, :])  # real F4
                wfull = core.f4c_mul_realq(wp, wv)    # (441,441,2,4)
                core.guard(wfull)
                order = np.argsort(tgt, kind="stable")
                tgt_sorted = tgt[order]
                starts = np.flatnonzero(
                    np.r_[True, tgt_sorted[1:] != tgt_sorted[:-1]])
                self.combos.append({
                    "w": wfull.reshape(-1, 2, 4), "order": order,
                    "uniq": tgt_sorted[starts], "starts": starts})

    def transform(self, q_num: np.ndarray) -> np.ndarray:
        """q_num: (441,441,4) int64 -> scaled c_L ints (126,126,2,4).
        Overflow-safe: products are guarded int64; group sums are done on
        exact hi/lo 31-bit splits and recombined as objects, then converted
        back to int64 with an explicit bound check (raises on overflow)."""
        out = np.zeros((126 * 126, 2, 4), dtype=object)
        qflat = q_num.reshape(-1, 1, 4)
        for cb in self.combos:
            vals = core.f4c_mul_realq(qflat, cb["w"])  # (N,2,4)
            core.guard(vals)
            hi = vals >> 31
            lo = vals - (hi << 31)
            vs_hi = hi[cb["order"]]
            vs_lo = lo[cb["order"]]
            s_hi = np.add.reduceat(vs_hi, cb["starts"], axis=0)
            s_lo = np.add.reduceat(vs_lo, cb["starts"], axis=0)
            out[cb["uniq"]] += s_hi.astype(object) * (1 << 31) + s_lo
        assert int(np.abs(out).max()) < core.INT64_GUARD, "c_L overflow"
        return out.astype(np.int64).reshape(126, 126, 2, 4)


# --- exact RHS: c_R from the exact triple, exact M, exact c ---
C_F4 = (Fraction(1, 10), F0, F0, Fraction(-1, 40))       # c = (4-sqrt6)/40
W_F4 = (Fraction(88, 100), F0, F0, Fraction(3, 100))     # W = (88+3sqrt6)/100
# exact relation c = (5/6)(1 - W)
assert tuple(Fraction(5, 6) * (Fraction(1 if k == 0 else 0) - W_F4[k])
             for k in range(4)) == C_F4


def triple_cols_cf4() -> list:
    """18 columns of the exact triple as object arrays (6, 2, 4) Fractions."""
    cols = []
    for basis in build_triple():
        for col in basis:
            arr = np.empty((6, 2, 4), dtype=object)
            for i, x in enumerate(col):
                re, im = core.cyc_to_cf4(x)
                arr[i, 0, :] = re
                arr[i, 1, :] = im
            cols.append(arr)
    assert len(cols) == 18
    return cols


def _cf4o_conj(a):
    out = a.copy()
    out[..., 1, :] = -out[..., 1, :]
    return out


def build_t_mats(cols) -> list:
    """T_j = w w* - I/6 as object (6,6,2,4)."""
    out = []
    for w in cols:
        t = core.cf4_mul(w[:, None], _cf4o_conj(w[None, :]))
        for i in range(6):
            t[i, i, 0, 0] -= Fraction(1, 6)
        out.append(t)
    return out


def build_g2(t_mats) -> np.ndarray:
    """G2 (21,21,2,4) object: G_hom = sum_pq G2[p,q] s_p conj(s_q)."""
    f2 = np.zeros((36, 36, 2, 4), dtype=object)
    f2[...] = F0
    for t in t_mats:
        # F2[(j,l),(i,k)] += T_ij * T_kl
        tt = core.cf4_mul(t[:, :, None, None], t[None, None, :, :])
        # axes: (i, j, k, l) -> row (j*6+l), col (i*6+k)
        tt = np.transpose(tt, (1, 3, 0, 2, 4, 5)).reshape(36, 36, 2, 4)
        f2 += tt
    pair6 = [(i, j) for i in range(6) for j in range(i, 6)]   # 21, matches
    half_s2 = (F0, Fraction(1, 2), F0, F0)                    # 1/sqrt2
    g2 = np.zeros((21, 21, 2, 4), dtype=object)
    g2[...] = F0
    for p, (j, l) in enumerate(pair6):
        reps_p = [(j, l)] if j == l else [(j, l), (l, j)]
        for q, (i, k) in enumerate(pair6):
            reps_q = [(i, k)] if i == k else [(i, k), (k, i)]
            acc = np.zeros((2, 4), dtype=object)
            acc[...] = F0
            for (ja, la) in reps_p:
                for (ia, ka) in reps_q:
                    acc = acc + f2[ja * 6 + la, ia * 6 + ka]
            w = np.array([F1 if j == l else None], dtype=object)
            if j != l:
                acc = core.f4c_mul_realq(
                    np.array(half_s2, dtype=object)[None, :][None], acc[None])[0]
            if i != k:
                acc = core.f4c_mul_realq(
                    np.array(half_s2, dtype=object)[None, :][None], acc[None])[0]
            g2[p, q] = acc
    for p in range(21):
        for c4 in range(4):
            g2[p, p, 0, c4] -= C_F4[c4]
    return g2


def build_c_r() -> dict:
    """Exact c_R (126,126,2,4) object Fractions + integer form."""
    cols = triple_cols_cf4()
    g2 = build_g2(build_t_mats(cols))
    p4 = build_p4_tables()
    w_fr = [tuple(Fraction(int(x), p4["den"]) for x in row)
            for row in p4["w_int"]]
    m_of = p4["m_of"]
    c_r = np.zeros((126, 126, 2, 4), dtype=object)
    c_r[...] = F0
    for p in range(21):
        for q in range(21):
            base = g2[p, q]
            if not any(base[r, c] for r in range(2) for c in range(4)):
                continue
            for k in range(21):
                wpk = np.array(w_fr[p * 21 + k], dtype=object)
                wqk = np.array(w_fr[q * 21 + k], dtype=object)
                wt = core.f4_mul(wpk, wqk)
                val = core.f4c_mul_realq(wt[None, None, :], base[None])[0]
                c_r[m_of[p * 21 + k], m_of[q * 21 + k]] += val
    # Hermitian check
    for r in range(126):
        for c in range(r, 126):
            assert list(c_r[r, c, 0]) == list(c_r[c, r, 0]), (r, c)
            assert list(c_r[r, c, 1]) == [-x for x in c_r[c, r, 1]], (r, c)
    flat = [x for x in c_r.reshape(-1)]
    num, den = core.fraction_array_to_int(flat, (126, 126, 2, 4))
    return {"frac": c_r, "num": num, "den": den, "g2": g2}


# --- exact M = C^T C and the 12M = A + B*sqrt3 statement ---
IU6 = np.triu_indices(6, k=1)
SQRT2_F4 = np.array((F0, F1, F0, F0), dtype=object)


def herm6_coords(t) -> np.ndarray:
    """Object (6,6,2,4) Hermitian -> (36,4) real F4 coords, herm_to_real order."""
    out = np.empty((36, 4), dtype=object)
    for i in range(6):
        assert not any(t[i, i, 1]), "diagonal not real"
        out[i] = t[i, i, 0]
    for k, (i, j) in enumerate(zip(*IU6)):
        out[6 + k] = core.f4_mul(SQRT2_F4, t[i, j, 0])
        out[21 + k] = core.f4_mul(SQRT2_F4, t[i, j, 1])
    return out


def build_m_exact() -> dict:
    cols = triple_cols_cf4()
    c18 = np.stack([herm6_coords(t) for t in build_t_mats(cols)])  # (18,36,4)
    m = np.zeros((36, 36, 4), dtype=object)
    m[...] = F0
    for j in range(18):
        m += core.f4_mul(c18[j][:, None], c18[j][None, :])
    # field form: components 1 and sqrt2 and sqrt6 vanish; 12M integer
    assert not any(x for x in m[..., 1].reshape(-1)), "sqrt2 component"
    assert not any(x for x in m[..., 3].reshape(-1)), "sqrt6 component"
    a_int = np.empty((36, 36), dtype=object)
    b_int = np.empty((36, 36), dtype=object)
    for r in range(36):
        for c in range(36):
            xa, xb = 12 * m[r, c, 0], 12 * m[r, c, 2]
            assert xa.denominator == 1 and xb.denominator == 1, (r, c)
            a_int[r, c] = int(xa)
            b_int[r, c] = int(xb)
    # exact idempotency M^2 = M (projector onto the configuration span)
    m2 = G.f4_matmul(m, m)
    assert all((m2[r, c, k] == m[r, c, k]) for r in range(36)
               for c in range(36) for k in range(4)), "M^2 != M"
    return {"m": m, "A": a_int, "B": b_int}


# --- exact evaluators at rational points (transport-independent) ---
def rand_rational_vec(rng, denom: int = 16, spread: int = 8) -> np.ndarray:
    """Object (6,2) complex rational vector with small entries."""
    v = np.empty((6, 2), dtype=object)
    for i in range(6):
        v[i, 0] = Fraction(int(rng.integers(-spread, spread + 1)), denom)
        v[i, 1] = Fraction(int(rng.integers(-spread, spread + 1)), denom)
    return v


def _vec_to_cf4(v) -> np.ndarray:
    out = np.zeros((6, 2, 4), dtype=object)
    out[...] = F0
    for i in range(6):
        out[i, 0, 0] = v[i, 0]
        out[i, 1, 0] = v[i, 1]
    return out


def s_exact(v) -> np.ndarray:
    """Sym^2 coords (21,2,4) object of rational v."""
    vc = _vec_to_cf4(v)
    out = np.empty((21, 2, 4), dtype=object)
    for p, (i, j) in enumerate(PAIRS21):
        prod = core.cf4_mul(vc[i][None], vc[j][None])[0]
        if i != j:
            prod = core.f4c_mul_realq(SQRT2_F4[None, None, :], prod[None])[0]
        out[p] = prod
    return out


def ztilde_exact(v) -> np.ndarray:
    """(441,4) object real F4: herm coords of s s*."""
    s = s_exact(v)
    sc = _cf4o_conj(s)
    out = np.empty((441, 4), dtype=object)
    for a in range(21):
        out[a] = core.cf4_mul(s[a][None], sc[a][None])[0][0]   # real part
    for k, (i, j) in enumerate(zip(*IU21)):
        prod = core.cf4_mul(s[i][None], sc[j][None])[0]
        out[21 + k] = core.f4_mul(SQRT2_F4, prod[0])
        out[231 + k] = core.f4_mul(SQRT2_F4, prod[1])
    return out


def q4_exact(v) -> np.ndarray:
    """Sym^4 coords (126,2,4) object."""
    vc = _vec_to_cf4(v)
    p4 = build_p4_tables()
    out = np.empty((126, 2, 4), dtype=object)
    for m, mon in enumerate(MON4):
        prod = vc[mon[0]][None]
        for i in mon[1:]:
            prod = core.cf4_mul(prod, vc[i][None])
        kap = np.array(_kappa_f4(mon), dtype=object)
        out[m] = core.f4c_mul_realq(kap[None, None, :], prod)[0]
    return out


def g_hom_exact(v, cols=None) -> np.ndarray:
    """(4,) object F4: G_hom(v) = sum_j (|<w_j,v>|^2 - |v|^2/6)^2 - c|v|^4.
    Direct from the exact triple — no transports, no M."""
    if cols is None:
        cols = triple_cols_cf4()
    vc = _vec_to_cf4(v)
    nrm2 = sum(v[i, 0] * v[i, 0] + v[i, 1] * v[i, 1] for i in range(6))
    acc = np.zeros(4, dtype=object)
    acc[...] = F0
    for w in cols:
        amp = np.zeros((2, 4), dtype=object)
        amp[...] = F0
        for i in range(6):
            amp = amp + core.cf4_mul(_cf4o_conj(w[i][None]), vc[i][None])[0]
        m2 = (core.f4_mul(amp[0], amp[0])
              + core.f4_mul(amp[1], amp[1]))          # |amp|^2, real F4
        m2[0] -= Fraction(nrm2, 6)
        acc = acc + core.f4_mul(m2, m2)
    cvec = np.array(C_F4, dtype=object)
    acc = acc - (nrm2 * nrm2) * cvec
    return acc


def form_value_exact(cmat_num, cmat_den, q4) -> np.ndarray:
    """(4,) object F4: sum_{r,c} C[r,c] q4_r conj(q4_c); C Hermitian =>
    result real (asserted)."""
    n = cmat_num.shape[0]
    qc = _cf4o_conj(q4)
    acc_re = np.zeros(4, dtype=object)
    acc_re[...] = F0
    acc_im = np.zeros(4, dtype=object)
    acc_im[...] = F0
    # vectorized: tmp[c] = sum_r C[r,c] q4_r  -> then sum_c tmp[c]*conj(q4_c)
    cre, cim = cmat_num[..., 0, :], cmat_num[..., 1, :]
    qre, qim = q4[:, 0, :], q4[:, 1, :]
    tre = np.zeros((n, 4), dtype=object)
    tim = np.zeros((n, 4), dtype=object)
    for r in range(n):
        if not any(qre[r]) and not any(qim[r]):
            continue
        tre += core.f4_mul(cre[r], qre[r][None]) - core.f4_mul(cim[r], qim[r][None])
        tim += core.f4_mul(cre[r], qim[r][None]) + core.f4_mul(cim[r], qre[r][None])
    for c in range(n):
        acc_re += core.f4_mul(tre[c], qc[c, 0]) - core.f4_mul(tim[c], qc[c, 1])
        acc_im += core.f4_mul(tre[c], qc[c, 1]) + core.f4_mul(tim[c], qc[c, 0])
    assert not any(acc_im), "form value not real"
    return acc_re / Fraction(cmat_den) if cmat_den != 1 else acc_re
