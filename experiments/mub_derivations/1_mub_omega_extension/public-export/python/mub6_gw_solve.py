#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Exact affine system (identity + pinning) and the interior float solve.

Unknowns: rational y over the exact invariant generating set {Q_a}.
Constraints (all EXACT rational rows):
  identity: sum_a y_a c_L(Q_a) = c_R       (rank ~53-56 on the 293-dim span)
  pinning:  sum_a y_a (Q_a z*) = 0  in E8  (rank ~82; with exact invariance
            of the Q_a this kills the full 71-dim maximizer-orbit span)
Float-guided row selection -> exact Fraction RREF -> particular solution
y_p + null basis N (manifold dim expected 158).  Then alternating
projections IN the manifold coordinates push to an eps-interior PSD point,
and the free parameters are rationalized at denominator 10^12.
"""
from __future__ import annotations

import time
from fractions import Fraction

import numpy as np

import mub6_gw_exact_core as core
import mub6_gw_exact_group as G


def identity_rows_int(basis_num: np.ndarray, ct) -> np.ndarray:
    """(n_seeds, 126*126*8) int64; true row = ints / (basis_den * 4 * p4den^2)."""
    n = basis_num.shape[0]
    out = np.empty((n, 126 * 126 * 8), dtype=np.int64)
    t0 = time.time()
    for a in range(n):
        cl = ct.transform(basis_num[a])
        out[a] = cl.reshape(-1)
        if a % 60 == 0:
            print(f"  c_L rows {a}/{n} t={time.time()-t0:.0f}s", flush=True)
    return out


def pinning_rows_int(basis_num: np.ndarray, z_num: np.ndarray) -> np.ndarray:
    """(n_seeds, 441*8) int64; true row = ints / (basis_den * z_den).
    Q_a (F4) times z* (E8): F4 x E8 -> E8 componentwise via the F4 table
    acting on each sqrt5 half."""
    n = basis_num.shape[0]
    z_num = z_num.astype(np.int64)
    core.guard(z_num)
    out = np.zeros((n, 441, 8), dtype=object)
    from mub6_gw_exact_basis import core_f4_table
    for a in range(n):
        q = basis_num[a]                          # (441,441,4)
        for half in (0, 4):
            zh = z_num[:, half:half + 4]          # (441,4)
            for ci in range(4):
                qc = q[..., ci]
                if not qc.any():
                    continue
                qh = qc >> 31
                ql = qc - (qh << 31)
                for cj in range(4):
                    zc = zh[:, cj]
                    if not zc.any():
                        continue
                    core.guard(ql * int(zc.max() if zc.max() > 0 else 1))
                    prod = (qh @ zc).astype(object) * (1 << 31) + ql @ zc
                    for ck, w in core_f4_table(ci, cj):
                        out[a, :, half + ck] += w * prod
    assert int(np.abs(out).max()) < core.INT64_GUARD, "pinning overflow"
    return out.astype(np.int64).reshape(n, -1)


def greedy_row_select(rows_float: np.ndarray, target_rank: int,
                      pool: int = 6000, tol: float = 1e-10,
                      rng_seed: int = 9) -> list[int]:
    """Select coordinate indices whose constraint rows (columns of the
    float matrix (n_unknowns, n_coords)) greedily span the row space."""
    n_unk, n_coords = rows_float.shape
    rng = np.random.default_rng(rng_seed)
    norms = np.linalg.norm(rows_float, axis=0)
    scale = norms.max()
    cand = np.flatnonzero(norms > scale * 1e-9)
    if len(cand) > pool:
        cand = rng.choice(cand, size=pool, replace=False)
    a = rows_float[:, cand]                       # (n_unk, n_cand)
    sel: list[int] = []
    basis = np.zeros((0, n_unk))
    res = a.copy()
    for _ in range(target_rank):
        nn = np.linalg.norm(res, axis=0)
        j = int(np.argmax(nn))
        if nn[j] < scale * tol:
            break
        v = res[:, j] / nn[j]
        sel.append(int(cand[j]))
        basis = np.vstack([basis, v])
        res -= np.outer(v, v @ res)
    return sel


def float_rank_of(mat: np.ndarray, rel_tol: float = 1e-9) -> int:
    sv = np.linalg.svd(mat, compute_uv=False)
    return int(np.sum(sv > sv[0] * rel_tol))


def exact_rref(rows: list[list[Fraction]], rhs: list[Fraction]) -> dict:
    """Exact solve of [rows | rhs]: fraction-free Bareiss forward elimination
    (integer, no gcd churn) + Fraction back-elimination on the echelon.
    Returns rank, pivot columns, consistency, particular solution y_p
    (free vars = 0) and null basis (one vector per free variable)."""
    import math as _math
    n_rows = len(rows)
    n_cols = len(rows[0])
    m: list[list[int]] = []
    for r, b in zip(rows, rhs):
        den = 1
        for x in (*r, b):
            den = den * x.denominator // _math.gcd(den, x.denominator)
        ints = [int(x * den) for x in (*r, b)]
        g = 0
        for x in ints:
            g = _math.gcd(g, abs(x))
        if g > 1:
            ints = [x // g for x in ints]
        m.append(ints)
    piv_cols: list[int] = []
    prev_piv = 1
    k = 0
    for c in range(n_cols):
        cand = [i for i in range(k, n_rows) if m[i][c] != 0]
        if not cand:
            continue
        best = min(cand, key=lambda i: abs(m[i][c]))
        m[k], m[best] = m[best], m[k]
        pk = m[k][c]
        for i in range(k + 1, n_rows):
            if m[i][c] or True:
                mic = m[i][c]
                row_i, row_k = m[i], m[k]
                m[i] = [(pk * row_i[j] - mic * row_k[j]) // prev_piv
                        for j in range(n_cols + 1)]
        piv_cols.append(c)
        prev_piv = pk
        k += 1
        if k == n_rows:
            break
    rank = k
    consistent = all(m[i][n_cols] == 0 for i in range(rank, n_rows))
    # Fraction back-elimination on the rank x (n_cols+1) echelon part
    ech = [[Fraction(x) for x in m[i]] for i in range(rank)]
    for i in range(rank):
        pv = ech[i][piv_cols[i]]
        ech[i] = [x / pv for x in ech[i]]
    for i in range(rank - 1, -1, -1):
        for ii in range(i):
            f = ech[ii][piv_cols[i]]
            if f:
                ech[ii] = [x - f * y for x, y in zip(ech[ii], ech[i])]
    free_cols = [c for c in range(n_cols) if c not in set(piv_cols)]
    y_p = [Fraction(0)] * n_cols
    if consistent:
        for i, c in enumerate(piv_cols):
            y_p[c] = ech[i][n_cols]
    null = []
    for fc in free_cols:
        v = [Fraction(0)] * n_cols
        v[fc] = Fraction(1)
        for i, c in enumerate(piv_cols):
            v[c] = -ech[i][fc]
        null.append(v)
    return {"rank": rank, "pivot_cols": piv_cols, "consistent": consistent,
            "y_p": y_p, "null": null, "free_cols": free_cols}


def assemble_exact_system(id_rows_int, id_scale: int, cr_num, cr_den: int,
                          pin_rows_int, pin_scale: int,
                          sel_id: list[int], sel_pin: list[int]) -> dict:
    """Selected exact rows -> Fractions.  identity: sum y_a A/id_scale = cr/cr_den;
    pinning: sum y_a P/pin_scale = 0."""
    rows: list[list[Fraction]] = []
    rhs: list[Fraction] = []
    cr_flat = cr_num.reshape(-1)
    for idx in sel_id:
        rows.append([Fraction(int(id_rows_int[a, idx]), id_scale)
                     for a in range(id_rows_int.shape[0])])
        rhs.append(Fraction(int(cr_flat[idx]), cr_den))
    for idx in sel_pin:
        rows.append([Fraction(int(pin_rows_int[a, idx]), pin_scale)
                     for a in range(pin_rows_int.shape[0])])
        rhs.append(Fraction(0))
    return {"rows": rows, "rhs": rhs, "n_id": len(sel_id),
            "n_pin": len(sel_pin)}


# --- float interior solve on the exact manifold ----------------------------

def kernel_float_basis() -> np.ndarray:
    """(441, 71) float orthonormal basis of the maximizer-orbit ztilde span,
    from the exact group's float shadows applied to the float witness."""
    import pickle
    from mub6_d6_stabilizer_orbit_census import witness_numeric
    from mub6_xspace_level2_certificate import ztilde_from_unit
    grp = pickle.loads((G.CACHE_DIR / "exact_group.pkl").read_bytes())
    v, _, _ = witness_numeric()
    vecs = [m @ v for m in grp["unitaries_float"]]
    vecs += [m @ np.conj(v) for m in grp["antis_float"]]
    rays = np.array([w / np.linalg.norm(w) for w in vecs])
    z = ztilde_from_unit(rays)                       # (432, 441)
    u, s, vt = np.linalg.svd(z, full_matrices=False)
    k = int(np.sum(s > s[0] * 1e-9))
    return vt[:k].T, k


def interior_ap(q_p: np.ndarray, b_stack: np.ndarray, u_k: np.ndarray,
                eps: float, max_iters: int = 4000,
                tol: float = 5e-13) -> dict:
    """AP between the affine manifold {Q_p + sum t_i B_i} and
    {X : X u_k = 0, other eigenvalues >= eps}.  b_stack: (n_t, 194481)
    orthonormal rows (in Frobenius coords).  Returns t, diagnostics."""
    t = -(b_stack @ q_p.reshape(-1))     # start at the min-norm manifold point
    x = q_p.copy()
    gap_hist = []
    t0 = time.time()
    for it in range(max_iters):
        xm = (q_p + (t @ b_stack).reshape(441, 441))
        vals, vecs = np.linalg.eigh(xm)
        wk = np.linalg.norm(u_k.T @ vecs, axis=0) ** 2
        lam = np.where(wk > 0.5, 0.0, np.maximum(vals, eps))
        x = (vecs * lam) @ vecs.T
        d = (x - q_p).reshape(-1)
        t = b_stack @ d
        gap = float(np.linalg.norm((q_p + (t @ b_stack).reshape(441, 441))
                                   - x))
        gap_hist.append(gap)
        if gap < tol:
            break
        if it >= 600 and it % 100 == 0:
            if gap > 0.97 * gap_hist[it - 500]:
                break                                # stalled
    xm = q_p + (t @ b_stack).reshape(441, 441)
    vals, vecs = np.linalg.eigh(xm)
    wk = np.linalg.norm(u_k.T @ vecs, axis=0) ** 2
    nonk = vals[wk <= 0.5]
    kvals = vals[wk > 0.5]
    return {"t": t, "iters": it + 1, "gap": gap,
            "min_nonkernel_eig": float(nonk.min()),
            "max_kernel_abs_eig": float(np.abs(kvals).max()),
            "n_kernel": int(np.sum(wk > 0.5)),
            "lambda_max": float(vals.max()),
            "seconds": round(time.time() - t0, 1)}


def rationalize_t(t: np.ndarray, denom_pow: int = 12) -> list[Fraction]:
    d = 10 ** denom_pow
    return [Fraction(int(round(x * d)), d) for x in t]


# --- exact linear algebra over F4 = Q(sqrt2, sqrt3) ------------------------

def f4_rref(rows: np.ndarray) -> dict:
    """Fraction-free Bareiss forward elimination over the ring Z[sqrt2,sqrt3].
    rows: object array (n_rows, n_cols+1, 4) — last column is the RHS, all
    components integers.  Returns echelon (object), pivot columns, rank,
    consistency flag."""
    m = rows.copy()
    n_rows, n_tot = m.shape[0], m.shape[1]
    n_cols = n_tot - 1
    prev = (1, 0, 0, 0)
    piv_cols: list[int] = []
    k = 0
    t0 = time.time()
    for c in range(n_cols):
        if piv_cols and len(piv_cols) % 15 == 0 and c == max(piv_cols) + 1:
            print(f"    [f4_rref] {len(piv_cols)} pivots, col {c}, "
                  f"t={time.time()-t0:.0f}s", flush=True)
        nz = [i for i in range(k, n_rows) if any(m[i, c])]
        if not nz:
            continue
        best = min(nz, key=lambda i: max(abs(int(x)) for x in m[i, c]))
        if best != k:
            m[[k, best]] = m[[best, k]]
        pk = tuple(int(x) for x in m[k, c])
        if k + 1 < n_rows:
            below = m[k + 1:]
            pkv = np.array(pk, dtype=object).reshape(1, 1, 4)
            upd = core.f4_mul(pkv, below) \
                - core.f4_mul(below[:, c, :].reshape(-1, 1, 4),
                              m[k].reshape(1, -1, 4))
            m[k + 1:] = core.f4_ring_div(upd, prev)
        prev = pk
        piv_cols.append(c)
        k += 1
        if k == n_rows:
            break
    rank = k
    consistent = not m[rank:, n_cols, :].any() if rank < n_rows else True
    return {"echelon": m, "pivot_cols": piv_cols, "rank": rank,
            "consistent": consistent}


def f4_backsolve(rr: dict, n_cols: int, free_assign: dict) -> list:
    """One exact solution of the F4 system: free columns from free_assign
    (4-tuples of Fractions; default zero), pivot columns by back-substitution.
    Returns list of 4-tuples of Fractions, length n_cols."""
    from mub6_gw_exact_core import f4_frac_mul, f4_scalar_inv
    m, piv_cols, rank = rr["echelon"], rr["pivot_cols"], rr["rank"]
    zero = (Fraction(0),) * 4
    x = [free_assign.get(j, zero) if j not in set(piv_cols) else None
         for j in range(n_cols)]
    for i in range(rank - 1, -1, -1):
        c = piv_cols[i]
        acc = list(Fraction(int(v)) for v in m[i, n_cols])
        for j in range(c + 1, n_cols):
            xj = x[j]
            if xj is None or not any(xj):
                continue
            if not any(m[i, j]):
                continue
            prod = f4_frac_mul(tuple(Fraction(int(v)) for v in m[i, j]), xj)
            for d in range(4):
                acc[d] -= prod[d]
        inv = f4_scalar_inv(tuple(Fraction(int(v)) for v in m[i, c]))
        x[c] = f4_frac_mul(tuple(acc), inv)
    return x


def f4_row_check(row: np.ndarray, rhs, x: list) -> bool:
    """Exact check sum_j row[j]*x[j] == rhs for one F4 row (object ints)."""
    from mub6_gw_exact_core import f4_frac_mul
    acc = [Fraction(0)] * 4
    for j, xj in enumerate(x):
        if xj is None or not any(xj) or not any(row[j]):
            continue
        prod = f4_frac_mul(tuple(Fraction(int(v)) for v in row[j]), xj)
        for d in range(4):
            acc[d] += prod[d]
    return all(acc[d] == Fraction(int(rhs[d])) for d in range(4))
