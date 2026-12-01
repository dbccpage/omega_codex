#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Exact PSD certification and final exact checks for the global wall.

PSD argument (all exact):
  - Q z* = 0 and Q k_i = 0 for 71 exact kernel columns k_i = O_g z* (E8)
    — verified DIRECTLY by exact integer matvecs (no invariance argument);
  - S = W^T Q W exact (W rational, 370 columns from the float eigenbasis);
  - S is strictly diagonally dominant with positive diagonal (exact integer
    sign certification with scaled-radical integer enclosures)  =>  S PSD;
  - [W | K71] invertible (determinant nonzero mod p, exact since a nonzero
    residue certifies a nonzero integer determinant in the embedded field);
  - every x in R^441 = W a + K b  =>  x^T Q x = a^T S a >= 0.   QED.
"""
from __future__ import annotations

import math
import time
from fractions import Fraction

import numpy as np

import mub6_gw_exact_core as core
import mub6_gw_exact_group as G

_RAD_CACHE: dict[int, tuple] = {}


def _scaled_radicals(prec_bits: int) -> tuple:
    """Integer enclosures: r_d = floor(sqrt(d) * 2^prec) for d in 2,3,6,5,10,15,30."""
    if prec_bits not in _RAD_CACHE:
        sc = 1 << (2 * prec_bits)
        _RAD_CACHE[prec_bits] = tuple(math.isqrt(d * sc)
                                      for d in (2, 3, 6, 5, 10, 15, 30))
    return _RAD_CACHE[prec_bits]


def int_sign(comps, prec_bits: int = 64) -> int:
    """Exact sign of comps[0] + comps[1]*s2 + ... over the E8 basis
    (len 4 = F4 or len 8 = E8), integer components.  Scaled-integer
    enclosure with escalation; exact zero only when all components zero."""
    cs = [int(x) for x in comps]
    if all(x == 0 for x in cs):
        return 0
    rads = (1,) + _scaled_radicals(prec_bits)[:len(cs) - 1]
    while True:
        sc = 1 << prec_bits
        tot = cs[0] * sc
        err = 0
        for x, r in zip(cs[1:], rads[1:]):
            tot += x * r
            err += abs(x)               # each radical enclosed within 1
        if tot > err:
            return 1
        if tot < -err:
            return -1
        prec_bits *= 2
        rads = (1,) + _scaled_radicals(prec_bits)[:len(cs) - 1]
        assert prec_bits < 1 << 22, "sign escalation runaway (true zero?)"


def int_abs(comps, prec_bits: int = 64):
    s = int_sign(comps, prec_bits)
    return [s * int(x) for x in comps], s


def assemble_q_object(basis_num: np.ndarray, y: list[Fraction]) -> dict:
    """Q_exact = sum_a y_a basis_num[a] / basis_den  ->  object ints + den.
    Returns Q_num (441,441,4) object, common denominator D_y (y at lcm)."""
    d_y = 1
    for f in y:
        d_y = d_y * f.denominator // math.gcd(d_y, f.denominator)
    nums = [int(f * d_y) for f in y]
    acc = np.zeros((441, 441, 4), dtype=object)
    t0 = time.time()
    for a, na in enumerate(nums):
        if na:
            acc += na * basis_num[a].astype(object)
        if a % 64 == 0:
            print(f"  Q assemble {a}/{len(nums)} t={time.time()-t0:.0f}s",
                  flush=True)
    return {"num": acc, "den_y": d_y, "y_nums": nums}


def f4_obj_matvec_e8(q_num: np.ndarray, k_num: np.ndarray) -> np.ndarray:
    """(441,441,4) object F4 @ (441, n, 8) int64 E8 -> (441, n, 8) object."""
    from mub6_gw_exact_basis import core_f4_table
    out = np.zeros((q_num.shape[0], k_num.shape[1], 8), dtype=object)
    for half in (0, 4):
        for ci in range(4):
            qc = q_num[..., ci]
            for cj in range(4):
                kc = k_num[:, :, half + cj]
                if not kc.any():
                    continue
                prod = qc @ kc.astype(object)
                for ck, w in core_f4_table(ci, cj):
                    out[:, :, half + ck] += w * prod
    return out


def kernel_columns_exact(z_num: np.ndarray, z_den: int,
                         n_cols: int = 71) -> dict:
    """71 exact kernel columns k = O_g z* (E8 ints), chosen float-greedily
    for independence among the 432 orbit images."""
    from mub6_gw_exact_basis import core_f4_table
    z_num = z_num.astype(np.int64)
    core.guard(z_num)
    cols_int = []
    cols_float = []
    dens = []
    chosen = []
    basis_acc = np.zeros((0, 441))
    for idx in range(432):
        onum, oden = G.load_o(idx)
        k8 = np.zeros((441, 8), dtype=np.int64)
        for half in (0, 4):
            for ci in range(4):
                oc = onum[..., ci]
                if not oc.any():
                    continue
                for cj in range(4):
                    zc = z_num[:, half + cj]
                    if not zc.any():
                        continue
                    prod = oc @ zc
                    for ck, w in core_f4_table(ci, cj):
                        k8[:, half + ck] += w * prod
        core.guard(k8)
        kf = core.e8_to_float(k8) / (oden * z_den)
        r = kf - basis_acc.T @ (basis_acc @ kf) if len(basis_acc) else kf
        if np.linalg.norm(r) > 1e-6 * np.linalg.norm(kf):
            basis_acc = np.vstack([basis_acc, r / np.linalg.norm(r)])
            cols_int.append(k8)
            cols_float.append(kf)
            dens.append(oden * z_den)
            chosen.append(idx)
            if len(cols_int) == n_cols:
                break
    return {"int": np.stack(cols_int, axis=1), "dens": dens,
            "float": np.array(cols_float).T, "chosen": chosen}


def s_matrix_exact(q_num: np.ndarray, w_int: np.ndarray) -> np.ndarray:
    """S = W^T Q W exact: (370,370,4) object; W rational ints (441,370)."""
    t0 = time.time()
    wo = w_int.astype(object)
    out = np.empty((w_int.shape[1], w_int.shape[1], 4), dtype=object)
    for c in range(4):
        t1 = q_num[..., c] @ wo
        out[..., c] = wo.T @ t1
        print(f"  S comp {c} done t={time.time()-t0:.0f}s", flush=True)
    return out


def gershgorin_certify(s_num: np.ndarray) -> dict:
    """Exact weak diagonal dominance with positive diagonal of the F4
    object matrix S (n,n,4).  Returns certification report."""
    n = s_num.shape[0]
    t0 = time.time()
    diag_sign = [int_sign(s_num[i, i]) for i in range(n)]
    assert all(s == 1 for s in diag_sign), "diagonal not strictly positive"
    worst_margin_float = None
    margins_ok = 0
    for i in range(n):
        row_abs = [0, 0, 0, 0]
        for j in range(n):
            if j == i:
                continue
            comps = s_num[i, j]
            if all(int(x) == 0 for x in comps):
                continue
            ac, _ = int_abs(comps)
            for c in range(4):
                row_abs[c] += ac[c]
        margin = [int(s_num[i, i][c]) - row_abs[c] for c in range(4)]
        sgn = int_sign(margin)
        assert sgn == 1, f"row {i}: dominance fails"
        margins_ok += 1
        from fractions import Fraction
        dia = abs(int(s_num[i, i, 0])) or 1
        mf = (float(Fraction(int(margin[0]), dia))
              + float(Fraction(int(margin[1]), dia)) * core.SQ2F
              + float(Fraction(int(margin[2]), dia)) * core.SQ3F
              + float(Fraction(int(margin[3]), dia)) * core.SQ2F * core.SQ3F)
        worst_margin_float = mf if worst_margin_float is None \
            else min(worst_margin_float, mf)
        if i % 64 == 0:
            print(f"  gershgorin row {i}/{n} t={time.time()-t0:.0f}s",
                  flush=True)
    return {"rows_certified": margins_ok,
            "worst_margin_relative_to_diag": worst_margin_float,
            "seconds": round(time.time() - t0, 1)}


def det_nonzero_mod_p(wk_modp: np.ndarray, p: int) -> bool:
    """Gaussian elimination mod p; True iff det != 0 mod p."""
    a = wk_modp.copy() % p
    n = a.shape[0]
    for c in range(n):
        piv = np.flatnonzero(a[c:, c])
        if len(piv) == 0:
            return False
        r = c + int(piv[0])
        if r != c:
            a[[c, r]] = a[[r, c]]
        inv = pow(int(a[c, c]), p - 2, p)
        a[c] = a[c] * inv % p
        rest = np.flatnonzero(a[c + 1:, c])
        for rr in rest:
            i = c + 1 + int(rr)
            a[i] = (a[i] - int(a[i, c]) * a[c]) % p
    return True
