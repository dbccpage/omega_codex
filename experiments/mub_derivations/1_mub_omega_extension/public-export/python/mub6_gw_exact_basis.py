#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Exact invariant basis of Sym(441)^G by group-averaging sparse seeds.

Seed s = (a,b): E_ab = e_a e_b^T + e_b e_a^T (a<b) or e_a e_a^T.  Exact
Reynolds image: avg(s) = (1/432) sum_g O_g E_ab O_g^T = (1/432) sum_g
(col_a col_b^T + col_b col_a^T), col_x = O_g[:, x] — accumulated as int64
F4 components at the common denominator LCM of the per-element O_g
denominators, so every basis element is EXACT: ints / (432 * LCM^2).

Float views are produced for rank checks and the numerical solve; rank
saturation at 293 (= dim Sym(441)^G, exact character integral from the
committed evidence) is verified in float (construction-level; soundness
of the final certificate never relies on it).
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np

import mub6_gw_exact_core as core
import mub6_gw_exact_group as G

CACHE_DIR = G.CACHE_DIR


def pick_seeds(n_seeds: int, seed: int = 20260612) -> np.ndarray:
    """Rank-1 dense integer seed vectors u (n, 441): Reynolds images of
    u u^T are generic in the invariant space (single-ENTRY seeds collapse
    to a 78-dim subspace — measured 2026-06-12 — because invariant
    matrices only see entry-classes; dense rank-1 seeds fix this at the
    same outer-product cost)."""
    rng = np.random.default_rng(seed + 78)
    return rng.integers(-3, 4, size=(n_seeds, 441)).astype(np.int64)


def accumulate_averages(seeds: list[tuple[int, int]],
                        progress_every: int = 36) -> dict:
    """Stream over the 432 cached exact O_g; accumulate the Reynolds images
    of all seeds at common denominator LCM.  Returns int64 array
    (n_seeds, 441, 441, 4) plus denominator 432 * LCM^2."""
    meta = json.loads((CACHE_DIR / "o_meta.json").read_text())
    dens = meta["dens"]
    lcm = meta["lcm_den"]
    n = seeds.shape[0]
    acc = np.zeros((n, 441, 441, 4), dtype=np.int64)
    t0 = time.time()
    for idx in range(432):
        num, den = G.load_o(idx)
        scale = lcm // den
        o_s = num * scale                       # int64, |entries| <= lcm
        core.guard(o_s)
        cu = np.stack([o_s[..., c] @ seeds.T for c in range(4)],
                      axis=-1)                  # (441, n, 4) = O u per comp
        core.guard(cu)
        ca = cb = cu
        # outer products per F4-component pair, accumulated via mult table
        for ci in range(4):
            if not ca[:, :, ci].any():
                continue
            for cj in range(4):
                if not cb[:, :, cj].any():
                    continue
                prod = np.einsum("as,bs->sab", ca[:, :, ci], cb[:, :, cj])
                for ck, w in core_f4_table(ci, cj):
                    if w == 1:
                        acc[..., ck] += prod
                    else:
                        acc[..., ck] += w * prod
        if idx % progress_every == 0:
            print(f"  avg accumulate {idx}/432 t={time.time()-t0:.0f}s",
                  flush=True)
    core.guard(acc)
    # (O u)(O u)^T terms are already symmetric; verify exactly
    assert np.array_equal(acc, np.swapaxes(acc, 1, 2)), "averages not sym"
    den_total = 432 * lcm * lcm
    return {"num": acc, "den": den_total, "lcm": lcm, "seeds": seeds}


_F4_TABLE = {
    # (ci, cj) -> [(ck, weight)] from the F4 multiplication rules
    (0, 0): [(0, 1)], (1, 1): [(0, 2)], (2, 2): [(0, 3)], (3, 3): [(0, 6)],
    (0, 1): [(1, 1)], (1, 0): [(1, 1)],
    (0, 2): [(2, 1)], (2, 0): [(2, 1)],
    (0, 3): [(3, 1)], (3, 0): [(3, 1)],
    (1, 2): [(3, 1)], (2, 1): [(3, 1)],
    (1, 3): [(2, 2)], (3, 1): [(2, 2)],
    (2, 3): [(1, 3)], (3, 2): [(1, 3)],
}


def core_f4_table(ci: int, cj: int):
    return _F4_TABLE[(ci, cj)]


def basis_float_view(num: np.ndarray, den: int) -> np.ndarray:
    """(n,441,441,4) int64 / den -> float (n, 441*441), C-order flat."""
    n = num.shape[0]
    out = np.empty((n, 441 * 441), dtype=np.float64)
    for k in range(n):
        out[k] = (num[k].astype(np.float64) @ core.F4_FLOAT).ravel() / den
    return out


def float_rank(flat: np.ndarray, rel_tol: float = 1e-9) -> dict:
    sv = np.linalg.svd(flat, compute_uv=False)
    r = int(np.sum(sv > sv[0] * rel_tol))
    return {"rank": r, "sv_max": float(sv[0]),
            "sv_at_rank": float(sv[r - 1]),
            "sv_after_rank": float(sv[r]) if r < len(sv) else None}


def build_basis(n_seeds: int = 330) -> dict:
    """Build (or load) the exact invariant generating set; float rank check.
    Cached at CACHE_DIR/basis.npz."""
    f = CACHE_DIR / "basis.npz"
    if f.exists():
        with np.load(f) as z:
            return {"num": z["num"], "den": int(z["den"]),
                    "seeds": z["seeds"],
                    "rank_info": json.loads(str(z["rank_info"]))}
    seeds = pick_seeds(n_seeds)
    out = accumulate_averages(seeds)
    num, den = out["num"], out["den"]
    # gcd-reduce each element independently? keep ONE common denominator for
    # simplicity of downstream bookkeeping; record per-element gcd as check
    flat = basis_float_view(num, den)
    info = float_rank(flat)
    print(f"  basis float rank: {info['rank']} (expect 293), "
          f"sv gap {info['sv_at_rank']:.2e} -> {info['sv_after_rank']:.2e}")
    np.savez_compressed(f, num=num, den=np.int64(den),
                        seeds=out["seeds"], rank_info=json.dumps(info))
    return {"num": num, "den": den, "seeds": out["seeds"], "rank_info": info}


def invariance_spot_check(num: np.ndarray, den: int, n_check: int = 2) -> float:
    """Float check that random basis elements commute with random O_g."""
    rng = np.random.default_rng(5)
    worst = 0.0
    for _ in range(n_check):
        k = int(rng.integers(num.shape[0]))
        gi = int(rng.integers(432))
        onum, oden = G.load_o(gi)
        of = core.f4_to_float(onum, oden)
        qf = core.f4_to_float(num[k], den)
        worst = max(worst, float(np.abs(of @ qf @ of.T - qf).max()))
    return worst
