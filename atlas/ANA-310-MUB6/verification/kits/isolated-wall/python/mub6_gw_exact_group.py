#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Exact 432-element symmetry group and its exact 441x441 ztilde action.

Rebuilds the census group (216 unitary + 216 antiunitary product Cliffords,
mod phase) in EXACT Q(zeta24) arithmetic (Cyc from the attainment module),
with float shadows only for dedup keys and tagging (construction-level
trust: every exact object is re-verified exactly downstream).

For each element g the orthogonal matrix O_g on ztilde-space (herm coords
of Herm(21), ordering = the xspace module's [diag, sqrt2*Re, sqrt2*Im])
is computed exactly over F4 = Q(sqrt2,sqrt3) as int64 components plus an
integer denominator, and verified exactly: O_g^T O_g = I via mod-p checks
with an a-priori magnitude bound (a proof, not a heuristic).
"""
from __future__ import annotations

import math
import pickle
from fractions import Fraction
from pathlib import Path

import numpy as np

from mub6_d6_wall_attainment_exact import Cyc, SQRT2, SQRT3, ICYC
from mub6_d6_stabilizer_orbit_census import (
    canon_key, basis_perm, qubit_factor_bases, qutrit_factor_bases)
from mub6_xspace_level2_certificate import PAIRS21, IU21
import mub6_gw_exact_core as core

CACHE_DIR = Path("/tmp/mub6_gw_exact_cache")
C0, C1 = Cyc(), Cyc.rat(1)
HALF = Cyc.rat(Fraction(1, 2))
INV_S2 = SQRT2 * HALF                       # 1/sqrt2
INV_S3 = SQRT3 * Cyc.rat(Fraction(1, 3))    # 1/sqrt3


def cmat(rows):
    return tuple(tuple(x for x in r) for r in rows)


def cmul(a, b):
    n, k, m = len(a), len(b), len(b[0])
    out = [[Cyc() for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for l in range(k):
            x = a[i][l]
            if not x.is_zero():
                for j in range(m):
                    if not b[l][j].is_zero():
                        out[i][j] = out[i][j] + x * b[l][j]
    return cmat(out)


def ckron(a, b):
    na, nb = len(a), len(b)
    return cmat([[a[i // nb][j // nb] * b[i % nb][j % nb]
                  for j in range(na * nb)] for i in range(na * nb)])


def cconj(a):
    return cmat([[x.conj() for x in r] for r in a])


def to_float(a) -> np.ndarray:
    return np.array([[complex(x) for x in r] for r in a])


def exact_generators() -> dict:
    h2 = cmat([[INV_S2, INV_S2], [INV_S2, -INV_S2]])
    s2 = cmat([[C1, C0], [C0, ICYC]])
    w = [[Cyc.zeta(8 * ((j * m) % 3)) * INV_S3 for m in range(3)]
         for j in range(3)]
    f3 = cmat(w)
    d3 = cmat([[Cyc.zeta(8 * ((j * j) % 3)) if j == m else C0
                for m in range(3)] for j in range(3)])
    x3 = cmat([[C1 if (j - m) % 3 == 1 else C0 for m in range(3)]
               for j in range(3)])
    z3 = cmat([[Cyc.zeta(8 * j) if j == m else C0 for m in range(3)]
               for j in range(3)])
    return {"H2": h2, "S2": s2, "F3": f3, "D3": d3, "X3": x3, "Z3": z3}


def exact_bfs(gens: list, cap: int) -> dict[bytes, tuple]:
    """BFS closure mod phase; dict canon_key(float shadow) -> exact matrix."""
    d = len(gens[0])
    eye = cmat([[C1 if i == j else C0 for j in range(d)] for i in range(d)])
    elems = {canon_key(to_float(eye)): eye}
    frontier = [eye]
    while frontier:
        fresh = []
        for a in frontier:
            for g in gens:
                p = cmul(g, a)
                k = canon_key(to_float(p))
                if k not in elems:
                    assert len(elems) < cap, "exact BFS cap exceeded"
                    elems[k] = p
                    fresh.append(p)
        frontier = fresh
    return elems


def build_exact_group() -> dict:
    """216 exact unitaries + 216 exact antiunitary matrices (mod phase),
    replicating the census construction with exact arithmetic.
    Returns dict with lists 'unitaries', 'antis' (tuples of Cyc rows) and
    float shadows."""
    gens = exact_generators()
    qb, qt = qubit_factor_bases(), qutrit_factor_bases()
    qc = exact_bfs([gens["H2"], gens["S2"]], cap=200)
    qtc = exact_bfs([gens["F3"], gens["D3"], gens["X3"], gens["Z3"]],
                    cap=2000)
    assert len(qc) == 24 and len(qtc) == 216

    def tagged(elems, bases, anti):
        out = []
        for m in elems.values():
            p = basis_perm(to_float(m), bases, anti=anti)
            if p is not None:
                out.append((m, p))
        return out

    qu_t, qt_t = tagged(qc, qb, False), tagged(qtc, qt, False)
    qu_a, qt_a = tagged(qc, qb, True), tagged(qtc, qt, True)

    def matched(pairs_a, pairs_b):
        seen: dict[bytes, tuple] = {}
        for a, pa in pairs_a:
            for b, pb in pairs_b:
                if pa == pb:
                    m = ckron(a, b)
                    k = canon_key(to_float(m))
                    if k not in seen:
                        seen[k] = m
        return list(seen.values())

    unitaries = matched(qu_t, qt_t)
    antis = matched(qu_a, qt_a)
    assert len(unitaries) == 216 and len(antis) == 216, (
        len(unitaries), len(antis))
    return {"unitaries": unitaries, "antis": antis,
            "unitaries_float": [to_float(m) for m in unitaries],
            "antis_float": [to_float(m) for m in antis]}


def exact_sym2(g) -> list:
    """21x21 Cyc matrix S with s(g v) = S s(v); replicates sym2_mat."""
    s = [[None] * 21 for _ in range(21)]
    sq2h = SQRT2 * HALF
    for col, (k, l) in enumerate(PAIRS21):
        w1 = HALF if k == l else sq2h
        for row, (i, j) in enumerate(PAIRS21):
            t = g[i][k] * g[j][l] + g[j][k] * g[i][l]
            e = t * w1
            if i != j:
                e = e * SQRT2
            s[row][col] = e
    return s


# herm-basis entry tables (Ehat = 2*E so entries are F4-integers):
#   a < 21: (a,a) value 2;  a in [21,231): (i,j),(j,i) value sqrt2;
#   a in [231,441): (i,j) value i*sqrt2, (j,i) value -i*sqrt2.
def herm_entry_tables() -> dict:
    ei = np.zeros((441, 2), dtype=np.int64)
    ej = np.zeros((441, 2), dtype=np.int64)
    ev = np.zeros((441, 2, 2, 4), dtype=np.int64)   # (a, entry, re/im, F4)
    for a in range(21):
        ei[a] = [a, a]
        ej[a] = [a, a]
        ev[a, 0, 0, 0] = 2                          # value 2; second slot zero
    for k, (i, j) in enumerate(zip(*IU21)):
        a = 21 + k
        ei[a] = [i, j]
        ej[a] = [j, i]
        ev[a, 0, 0, 1] = 1                          # sqrt2 at (i,j)
        ev[a, 1, 0, 1] = 1                          # sqrt2 at (j,i)
        b = 231 + k
        ei[b] = [i, j]
        ej[b] = [j, i]
        ev[b, 0, 1, 1] = 1                          # i*sqrt2 at (i,j)
        ev[b, 1, 1, 1] = -1                         # -i*sqrt2 at (j,i)
    return {"i": ei, "j": ej, "v": ev}


def cf4_conj(a: np.ndarray) -> np.ndarray:
    out = a.copy()
    out[..., 1, :] *= -1
    return out


def f4_matmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Exact F4 matrix product; a (n,k,4), b (k,m,4) int64/object."""
    a0, a1, a2, a3 = (a[..., c] for c in range(4))
    b0, b1, b2, b3 = (b[..., c] for c in range(4))
    return np.stack([
        a0 @ b0 + 2 * (a1 @ b1) + 3 * (a2 @ b2) + 6 * (a3 @ b3),
        a0 @ b1 + a1 @ b0 + 3 * (a2 @ b3 + a3 @ b2),
        a0 @ b2 + a2 @ b0 + 2 * (a1 @ b3 + a3 @ b1),
        a0 @ b3 + a3 @ b0 + a1 @ b2 + a2 @ b1], axis=-1)


def cyc_unitarity_check(g) -> None:
    n = len(g)
    for i in range(n):
        for j in range(n):
            ip = Cyc()
            for k in range(n):
                ip = ip + g[k][i].conj() * g[k][j]
            assert ip == (C1 if i == j else C0), "exact unitarity failed"


def build_o_exact(g, anti: bool, tables: dict) -> tuple[np.ndarray, int]:
    """Exact O_g (441,441,4) int64 F4 components + denominator."""
    s21 = exact_sym2(g)
    u, d_s = core.cyc_mat_to_int_cf4(s21)        # (21,21,2,4), den d_s
    # exact unitarity of S: S^dagger S = d_s^2 I (complex-F4 matmul via stack)
    a_re = np.swapaxes(u[..., 0, :], 0, 1)          # A^T
    b_re = np.swapaxes(u[..., 1, :], 0, 1)          # B^T
    re_part = f4_matmul(a_re, u[..., 0, :]) + f4_matmul(b_re, u[..., 1, :])
    im_part = f4_matmul(a_re, u[..., 1, :]) - f4_matmul(b_re, u[..., 0, :])
    eye_scaled = np.zeros_like(re_part)
    eye_scaled[np.arange(21), np.arange(21), 0] = d_s * d_s
    assert np.array_equal(re_part, eye_scaled), "S not exactly unitary (re)"
    assert not im_part.any(), "S not exactly unitary (im)"

    ei, ej, ev = tables["i"], tables["j"], tables["v"]
    ia, ja = (ej, ei) if anti else (ei, ej)      # anti: E_a -> E_a^T
    acc = np.zeros((441, 441, 2, 4), dtype=np.int64)
    evc = cf4_conj(ev)
    for x in range(2):
        for y in range(2):
            xm = u[ei[:, x][:, None], ia[:, y][None, :]]
            ym = cf4_conj(u[ej[:, x][:, None], ja[:, y][None, :]])
            wv = core.cf4_mul(evc[:, x][:, None], ev[:, y][None, :])
            acc += core.cf4_mul(core.cf4_mul(xm, ym), wv)
    core.guard(acc)
    assert not acc[..., 1, :].any(), "O_g has nonzero imaginary part"
    num = acc[..., 0, :].copy()
    den = 4 * d_s * d_s
    g0 = int(np.gcd.reduce(np.abs(num[num != 0]).ravel(), initial=den))
    g0 = math.gcd(g0, den)
    if g0 > 1:
        num //= g0
        den //= g0
    return num, den


def o_modp_orth_check(num: np.ndarray, den: int, p: int) -> None:
    bas = core.f4_basis_mod(p, 4)
    op = (num[..., 0] + bas[1] * num[..., 1] + bas[2] * num[..., 2]
          + bas[3] * num[..., 3]) % p
    r = (op.T @ op) % p
    expect = np.zeros((441, 441), dtype=np.int64)
    expect[np.arange(441), np.arange(441)] = (den * den) % p
    assert np.array_equal(r, expect), "mod-p orthogonality failed"


def build_all_o(progress_every: int = 24) -> dict:
    """Build/cache the exact group and all 432 exact O_g (npz per element).
    Returns metadata dict."""
    import time
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    gp = CACHE_DIR / "exact_group.pkl"
    if gp.exists():
        grp = pickle.loads(gp.read_bytes())
    else:
        grp = build_exact_group()
        gp.write_bytes(pickle.dumps(grp))
    tables = herm_entry_tables()
    p_check = core.gen_primes(1)[0]
    dens = []
    t0 = time.time()
    for idx in range(432):
        f = CACHE_DIR / f"o_{idx:03d}.npz"
        if f.exists():
            with np.load(f) as z:
                dens.append(int(z["den"]))
            continue
        anti = idx >= 216
        g = grp["antis"][idx - 216] if anti else grp["unitaries"][idx]
        cyc_unitarity_check(g)
        num, den = build_o_exact(g, anti, tables)
        o_modp_orth_check(num, den, p_check)
        np.savez_compressed(f, num=num, den=np.int64(den))
        dens.append(den)
        if idx % progress_every == 0:
            print(f"  O_g {idx}/432 built (den={den}) "
                  f"t={time.time()-t0:.0f}s", flush=True)
    lcm = 1
    for d in dens:
        lcm = lcm * d // math.gcd(lcm, d)
    return {"dens": dens, "lcm_den": lcm, "n": 432,
            "modp_prime": p_check}


def load_o(idx: int) -> tuple[np.ndarray, int]:
    with np.load(CACHE_DIR / f"o_{idx:03d}.npz") as z:
        return z["num"].astype(np.int64), int(z["den"])
