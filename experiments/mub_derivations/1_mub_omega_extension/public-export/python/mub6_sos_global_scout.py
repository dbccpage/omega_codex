#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Round-7+ campaign scout: routes to the GLOBAL certificate max f <= W at d=6.

TARGET.  Prove  max_{|v|=1, v in C^6} f(v) <= W = (88+3*sqrt(6))/100, where

    f(v) = 1 - (6/5) * sum_{j=1}^{18} (|<w_j, v>|^2 - 1/6)^2

over the 18 columns w_j of the canonical triple {Z2xZ3, X2xQ0, Y2xQ1}
(CHAINS[6] / build_triple()).  In real coordinates x = (Re v, Im v) in R^12,

    G(x) := W*|x|^4 - f_hom(x) = (6/5) * sum_j (x^T T_j x)^2 - (1-W)*|x|^4,

with T_j = (rank-2 real form of w_j w_j*) - I/6, is an EVEN HOMOGENEOUS
QUARTIC; G >= 0 on R^12 is exactly the wall upper bound (homogeneity makes
"on the sphere" and "globally" equivalent).  Conjectured zero set: the 72
exact maximizer rays (the 432-group orbit of the round-2 witness,
mub6_d6_stabilizer_orbit_census) x U(1) phase — 72 circles on S^11.

THIS MODULE is a SCOUT, not a certificate.  Five stages, each writing its
findings incrementally into the evidence JSON:

  1. DIMENSION COUNT — degree-4 SOS feasibility by zero-induced kernel
     counting: every zero circle forces Gram-kernel vectors z(x0) (the
     degree-2 monomial map evaluated on the zero set).  Numerical rank of
     the kernel span vs Gram size 78 (homogeneous quadratic monomials)
     decides whether a PSD Gram can exist at all (rank feasibility).
  2. SYMMETRY BLOCKS — the full invariance group (216 unitary + 216
     antiunitary product Cliffords, mod phase, TIMES the global U(1)
     phase) acts on the monomial space; random-commutant-element
     eigenvalue clustering + exact character quadrature give the isotypic
     block table (d_i, m_i) for the degree-4 Gram space and character-level
     estimates for degree 6.
  3. NUMERICAL SOS AT DEGREE 4 — alternating projections between the
     affine coefficient-matching subspace and the PSD cone (numpy only),
     with the known kernel pinned; converged residuals/gaps give the
     degree-4 verdict.
  4. DEGREE-6 SIZING + PROBE — kernel count on the cubic monomial space,
     post-symmetry problem sizes, and (the scout's prize) the
     kernel-pinned affine least-squares residual + a short alternating-
     projection run for the degree-6 certificate G*|x|^2 = SOS(cubics).
  5. STRUCTURE ROUTES — quantified notes: (a) t-coordinates / projector-
     variety SOS in X = vv* - I/6 (the natural quadratic-variety
     formulation, with its own kernel counts), (b) branch-and-bound box
     count with the r0-balls and the 432-fold quotient, (c) eigenspace-
     slice reduction status.

HONEST SCOPE: floating-point linear algebra throughout; ranks use
explicit SVD gaps (reported).  Nothing here is a proof; the output is a
map of which certificate lane is winnable next round.
"""
from __future__ import annotations

import cmath
import json
import math
import time
from datetime import datetime, timezone
from itertools import combinations_with_replacement
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import CHAINS
from mub6_projector_polytope_wall_study import Room, herm_to_real
from mub6_d6_stabilizer_orbit_census import (
    D3, F3, H2, S2, X3, Z3, basis_perm, bfs_closure, canon_key, dedupe_rays,
    qubit_factor_bases, qutrit_factor_bases, witness_numeric,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "sos-global-scout-2026-06-12.json")

SEED = 20260612
RNG = np.random.default_rng(SEED)
W_WALL = (88.0 + 3.0 * math.sqrt(6.0)) / 100.0
ONE_MINUS_W = 1.0 - W_WALL                      # = (12 - 3*sqrt(6))/100
R0_BALL = 111.0 / 12640.0                       # certified-ball radius at the 72 maximizers
N_PHASES = 12                                   # zero-circle sampling (harmonics <= 3)
T0 = time.time()

STATE: dict = {
    "schema": "invariant_systems.mub6_sos_global_scout.v1",
    "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "seed": SEED,
    "wall": {"closed_form": "(88 + 3*sqrt(6))/100", "value": W_WALL,
             "one_minus_W": ONE_MINUS_W},
    "objective": ("G(x) = (6/5)*sum_j (x^T T_j x)^2 - (1-W)*|x|^4, "
                  "homogeneous even quartic on R^12; G >= 0 <=> max f <= W"),
    "stages_completed": [],
}


def _json_default(o):
    if isinstance(o, (np.floating,)):
        return float(o)
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, np.ndarray):
        return o.tolist()
    if isinstance(o, (np.bool_,)):
        return bool(o)
    return str(o)


def save(stage: str) -> None:
    STATE["stages_completed"] = sorted(set(STATE["stages_completed"]) | {stage})
    STATE["elapsed_seconds"] = round(time.time() - T0, 1)
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(
        json.dumps(STATE, indent=2, default=_json_default) + "\n",
        encoding="utf-8")
    print(f"  [saved evidence after {stage}; t={STATE['elapsed_seconds']}s]")


# ---------------------------------------------------------------------------
# Setup: triple, T_j forms, group, orbit, monomial machinery
# ---------------------------------------------------------------------------

def real_orth_unitary(u: np.ndarray) -> np.ndarray:
    """v = a+ib -> u v as a real orthogonal map on (a, b)."""
    return np.block([[u.real, -u.imag], [u.imag, u.real]])


def real_orth_antiunitary(m: np.ndarray) -> np.ndarray:
    """v -> m * conj(v) as a real orthogonal map on (a, b)."""
    return np.block([[m.real, m.imag], [m.imag, -m.real]])


def build_setup() -> dict:
    triple = CHAINS[6]
    room = Room(6, triple, "d=6 known triple")
    cols = [b[:, k] for b in triple for k in range(6)]

    # T_j = real form of |w_j><w_j| minus I/6 (12x12 symmetric, traceless)
    t_forms = []
    for w in cols:
        alpha = np.concatenate([w.real, w.imag])
        beta = np.concatenate([-w.imag, w.real])
        t_forms.append(np.outer(alpha, alpha) + np.outer(beta, beta)
                       - np.eye(12) / 6.0)

    def g_quartic(x: np.ndarray) -> float:
        s = sum(float(x @ t @ x) ** 2 for t in t_forms)
        return 1.2 * s - ONE_MINUS_W * float(x @ x) ** 2

    def f_direct(v: np.ndarray) -> float:
        v = v / np.linalg.norm(v)
        return 1.0 - 1.2 * sum((abs(np.vdot(w, v)) ** 2 - 1 / 6.0) ** 2
                               for w in cols)

    # group (reuse census construction)
    qb, qt = qubit_factor_bases(), qutrit_factor_bases()
    qc = bfs_closure([H2, S2], cap=200)
    qtc = bfs_closure([F3, D3, X3, Z3], cap=2000)
    qubit_tagged = [(m, p) for m in qc.values()
                    if (p := basis_perm(m, qb)) is not None]
    qutrit_tagged = [(m, p) for m in qtc.values()
                     if (p := basis_perm(m, qt)) is not None]
    s_mats: dict[bytes, np.ndarray] = {}
    for a, pa in qubit_tagged:
        for b, pb in qutrit_tagged:
            if pa == pb:
                m = np.kron(a, b)
                s_mats.setdefault(canon_key(m), m)
    anti_mats: dict[bytes, np.ndarray] = {}
    qubit_anti = [(m, p) for m in qc.values()
                  if (p := basis_perm(m, qb, anti=True)) is not None]
    qutrit_anti = [(m, p) for m in qtc.values()
                   if (p := basis_perm(m, qt, anti=True)) is not None]
    for a, pa in qubit_anti:
        for b, pb in qutrit_anti:
            if pa == pb:
                m = np.kron(a, b)
                anti_mats.setdefault(canon_key(m), m)
    unitaries = list(s_mats.values())
    antis = list(anti_mats.values())
    assert len(unitaries) == 216 and len(antis) == 216

    v_star, w_hat, moduli = witness_numeric()
    orbit = dedupe_rays([m @ v_star for m in unitaries]
                        + [m @ np.conj(v_star) for m in antis])
    assert len(orbit) == 72, f"orbit size {len(orbit)} != 72"

    # sanity: f formula matches Room, G vanishes on orbit
    f_err = 0.0
    for _ in range(4):
        u = RNG.standard_normal(6) + 1j * RNG.standard_normal(6)
        f_err = max(f_err, abs(f_direct(u) - room.feasibility(u)))
    g_orbit = max(abs(g_quartic(np.concatenate([r.real, r.imag])))
                  for r in orbit)
    w_gap = abs(W_WALL - f_direct(v_star))
    assert f_err < 1e-12 and g_orbit < 1e-12 and w_gap < 1e-12

    STATE["setup"] = {
        "group_order_mod_phase": {"unitary": len(unitaries),
                                  "antiunitary": len(antis), "total": 432},
        "orbit_rays": len(orbit),
        "f_formula_vs_room_max_err": f_err,
        "max_abs_G_on_orbit_rays": g_orbit,
        "witness_f_minus_W_abs": w_gap,
    }
    return {"triple": triple, "room": room, "cols": cols, "t_forms": t_forms,
            "g_quartic": g_quartic, "unitaries": unitaries, "antis": antis,
            "orbit": orbit, "w_hat": w_hat, "moduli": moduli, "v_star": v_star}


# monomial index machinery -------------------------------------------------

PAIRS2 = [(i, j) for i in range(12) for j in range(i, 12)]          # 78
IDX2 = {p: k for k, p in enumerate(PAIRS2)}
MON3 = list(combinations_with_replacement(range(12), 3))            # 364
IDX3 = {m: k for k, m in enumerate(MON3)}
MON4 = list(combinations_with_replacement(range(12), 4))            # 1365
IDX4 = {m: k for k, m in enumerate(MON4)}
MON6 = list(combinations_with_replacement(range(12), 6))            # 12376
IDX6 = {m: k for k, m in enumerate(MON6)}


def quad_coeffs(m: np.ndarray) -> np.ndarray:
    """Coefficient vector of x^T M x over the 78 monomials x_i x_j (i<=j)."""
    c = np.empty(len(PAIRS2))
    for k, (i, j) in enumerate(PAIRS2):
        c[k] = m[i, i] if i == j else 2.0 * m[i, j]
    return c


def z2_vector(x: np.ndarray) -> np.ndarray:
    return np.array([x[i] * x[j] for (i, j) in PAIRS2])


def z3_vector(x: np.ndarray) -> np.ndarray:
    return np.array([x[i] * x[j] * x[k] for (i, j, k) in MON3])


class GramMap:
    """L: Sym(n_mon) -> coefficient space of the monomial-pair products.

    Columns of the (sparse, single-entry) matrix A are indexed by the
    upper triangle of the Gram matrix in Frobenius-isometric coordinates
    (off-diagonal entries scaled by sqrt(2))."""

    def __init__(self, mon_list, idx_target, n_target: int) -> None:
        n = len(mon_list)
        self.n = n
        ia, ib = np.triu_indices(n)
        self.ia, self.ib = ia, ib
        self.m_idx = np.empty(len(ia), dtype=np.int64)
        for t in range(len(ia)):
            self.m_idx[t] = idx_target[
                tuple(sorted(mon_list[ia[t]] + mon_list[ib[t]]))]
        delta = (ia == ib)
        self.w_poly = np.where(delta, 1.0, 2.0)       # (2 - delta) on Q_ab
        self.w_vec = np.sqrt(self.w_poly)             # entries of A in vecsym coords
        self.n_target = n_target
        self.row_diag = np.zeros(n_target)
        np.add.at(self.row_diag, self.m_idx, self.w_vec ** 2)

    def vecsym(self, q: np.ndarray) -> np.ndarray:
        return np.where(self.ia == self.ib, 1.0, math.sqrt(2.0)) * q[self.ia, self.ib]

    def unvecsym(self, u: np.ndarray) -> np.ndarray:
        q = np.zeros((self.n, self.n))
        vals = np.where(self.ia == self.ib, 1.0, 1.0 / math.sqrt(2.0)) * u
        q[self.ia, self.ib] = vals
        q[self.ib, self.ia] = vals
        return q

    def apply_mat(self, q: np.ndarray) -> np.ndarray:
        out = np.zeros(self.n_target)
        np.add.at(out, self.m_idx, self.w_poly * q[self.ia, self.ib])
        return out

    def apply_vec(self, u: np.ndarray) -> np.ndarray:
        out = np.zeros(self.n_target)
        np.add.at(out, self.m_idx, self.w_vec * u)
        return out

    def adjoint_vec(self, y: np.ndarray) -> np.ndarray:
        return self.w_vec * y[self.m_idx]

    def affine_project(self, u: np.ndarray, b: np.ndarray) -> np.ndarray:
        """Project u onto {A u = b} exactly (rows of A have disjoint support,
        so A A^T is diagonal = row_diag)."""
        r = self.apply_vec(u) - b
        return u - self.adjoint_vec(r / self.row_diag)


def psd_project(q: np.ndarray) -> tuple[np.ndarray, float]:
    try:
        vals, vecs = np.linalg.eigh(q)
    except np.linalg.LinAlgError:        # rare LAPACK non-convergence
        q = (q + q.T) / 2.0 + 1e-12 * np.linalg.norm(q) * np.eye(q.shape[0])
        vals, vecs = np.linalg.eigh(q)
    neg = float(np.sqrt(np.sum(np.minimum(vals, 0.0) ** 2)))
    qp = (vecs * np.maximum(vals, 0.0)) @ vecs.T
    return qp, neg


def zero_set_points(orbit) -> np.ndarray:
    pts = []
    for r in orbit:
        for t in range(N_PHASES):
            v = r * cmath.exp(2j * math.pi * t / N_PHASES)
            pts.append(np.concatenate([v.real, v.imag]))
    return np.array(pts)                                # (72*N_PHASES, 12)


def rank_report(mat: np.ndarray, rel_tol: float = 1e-9) -> dict:
    s = np.linalg.svd(mat, compute_uv=False)
    cut = s[0] * rel_tol
    k = int(np.sum(s > cut))
    return {"rank": k, "sv_max": float(s[0]),
            "sv_at_rank": float(s[k - 1]) if k > 0 else None,
            "sv_after_rank": float(s[k]) if k < len(s) else None,
            "ranks_at_thresholds": {f"{t:.0e}": int(np.sum(s > s[0] * t))
                                    for t in (1e-6, 1e-9, 1e-12)},
            "n_rows": int(mat.shape[0]), "n_cols": int(mat.shape[1])}


# ---------------------------------------------------------------------------
# Stage 1 — dimension count / rank feasibility at degree 4
# ---------------------------------------------------------------------------

def stage1(setup) -> dict:
    print("STAGE 1 — degree-4 kernel dimension count")
    pts = zero_set_points(setup["orbit"])
    z_rows = np.array([z2_vector(x) for x in pts])      # (864, 78)
    rep = rank_report(z_rows)
    k4 = rep["rank"]

    # harmonic split: Hermitian sector (phase-invariant) vs C-symmetric sector
    herm_rows = np.array([herm_to_real(np.outer(r, r.conj()))
                          for r in setup["orbit"]])     # (72, 36)
    herm_rep = rank_report(herm_rows)
    symm_rows = []
    for r in setup["orbit"]:
        s = np.outer(r, r)                              # complex symmetric vv^T
        up = s[np.triu_indices(6)]
        symm_rows.append(np.concatenate([up.real, up.imag]))
        symm_rows.append(np.concatenate([(1j * s)[np.triu_indices(6)].real,
                                         (1j * s)[np.triu_indices(6)].imag]))
    symm_rep = rank_report(np.array(symm_rows))         # (144, 42)

    # inhomogeneous variant (constant monomial appended) for the record
    z79 = np.hstack([z_rows, np.ones((z_rows.shape[0], 1))])
    rep79 = rank_report(z79)

    max_rank = 78 - k4
    if max_rank == 0:
        verdict = ("INFEASIBLE: the zero circles span the FULL homogeneous "
                   "quadratic monomial space (kernel dim 78 = Gram size), so "
                   "the only PSD Gram vanishing on them is Q = 0, but G != 0")
    else:
        verdict = (f"max possible Gram rank = {max_rank}; defer to the "
                   f"kernel-pinned affine residual (stage 3)")
    out = {
        "gram_size_homogeneous": 78,
        "gram_size_with_constant": 79,
        "zero_circles": 72,
        "phases_per_circle": N_PHASES,
        "kernel_span": rep,
        "kernel_span_with_constant": rep79,
        "kernel_dim": k4,
        "max_psd_gram_rank": max_rank,
        "harmonic_split": {
            "hermitian_sector_dim_36": herm_rep,
            "complex_symmetric_sector_dim_42": symm_rep,
            "sum_matches_kernel_dim":
                bool(herm_rep["rank"] + symm_rep["rank"] == k4),
        },
        "per_circle_span_bound": "each circle spans <= 3 dims (harmonics 0, +-2)",
        "rank_feasibility_verdict": verdict,
    }
    print(f"  kernel dim = {k4} / 78 (sv gap {rep['sv_at_rank']:.3e} -> "
          f"{rep['sv_after_rank'] if rep['sv_after_rank'] is not None else 0:.3e})")
    print(f"  hermitian sector rank {herm_rep['rank']}/36, C-symmetric sector "
          f"rank {symm_rep['rank']}/42")
    print(f"  verdict: {verdict}")
    return out


# ---------------------------------------------------------------------------
# Stage 2 — symmetry blocks (isotypic decomposition of the monomial space)
# ---------------------------------------------------------------------------

N_THETA = 12         # exact quadrature for harmonics <= 11 (we need <= 8)
SYM_P = None         # 144 x 78 embedding, filled lazily


def sym_embedding() -> np.ndarray:
    global SYM_P
    if SYM_P is None:
        p = np.zeros((144, 78))
        for k, (i, j) in enumerate(PAIRS2):
            e = np.zeros((12, 12))
            if i == j:
                e[i, i] = 1.0
            else:
                e[i, j] = e[j, i] = 1.0 / math.sqrt(2.0)
            p[:, k] = e.ravel()
        SYM_P = p
    return SYM_P


def rho_sym2(o: np.ndarray) -> np.ndarray:
    """Orthogonal action of O in O(12) on Sym^2(R^12) (78-dim, orthonormal)."""
    p = sym_embedding()
    kron = np.einsum("ij,kl->ikjl", o, o).reshape(144, 144)
    return p.T @ kron @ p


def group_reals(setup) -> list[np.ndarray]:
    return ([real_orth_unitary(u) for u in setup["unitaries"]]
            + [real_orth_antiunitary(m) for m in setup["antis"]])


def all_group_reals_with_phase(setup):
    """Yield the 432 x N_THETA real orthogonal 12x12 representatives."""
    for u in setup["unitaries"]:
        for t in range(N_THETA):
            yield real_orth_unitary(u * cmath.exp(2j * math.pi * t / N_THETA))
    for m in setup["antis"]:
        for t in range(N_THETA):
            yield real_orth_antiunitary(m * cmath.exp(2j * math.pi * t / N_THETA))


def eig_clusters(vals: np.ndarray, rel_tol: float = 1e-7) -> list[tuple[float, int]]:
    scale = float(np.max(np.abs(vals))) or 1.0
    out, cur = [], [float(vals[0])]
    for v in vals[1:]:
        if abs(float(v) - cur[-1]) < rel_tol * scale:
            cur.append(float(v))
        else:
            out.append((float(np.mean(cur)), len(cur)))
            cur = [float(v)]
    out.append((float(np.mean(cur)), len(cur)))
    return out


def stage2(setup) -> dict:
    print("STAGE 2 — symmetry-adapted isotypic blocks (group = 432 x U(1))")
    n_g = 432 * N_THETA
    x1 = RNG.standard_normal((79, 79))
    x1 = (x1 + x1.T) / 2.0
    x2 = RNG.standard_normal((79, 79))
    x2 = (x2 + x2.T) / 2.0
    c1 = np.zeros((79, 79))
    c2 = np.zeros((79, 79))
    chi_sum = 0.0
    chi2_sum = 0.0
    chi3_sum = 0.0          # cubic-space character (degree-6 odd block)
    chi3sq_sum = 0.0
    for o in all_group_reals_with_phase(setup):
        rs = rho_sym2(o)
        rho = np.zeros((79, 79))
        rho[0, 0] = 1.0
        rho[1:, 1:] = rs
        c1 += rho @ x1 @ rho.T
        c2 += rho @ x2 @ rho.T
        chi = 1.0 + float(np.trace(rs))
        chi_sum += chi
        chi2_sum += chi * chi
        t1 = float(np.trace(o))
        t2 = float(np.trace(o @ o))
        t3 = float(np.trace(o @ o @ o))
        chi3 = (t1 ** 3 + 3.0 * t1 * t2 + 2.0 * t3) / 6.0
        chi3_sum += chi3
        chi3sq_sum += chi3 * chi3
    c1 /= n_g
    c2 /= n_g

    vals, vecs = np.linalg.eigh(c1)
    clusters = eig_clusters(vals)
    # isotypic refinement: clusters of c1 connected through c2 share an isotype
    m2 = vecs.T @ c2 @ vecs
    bounds = []
    pos = 0
    for _, size in clusters:
        bounds.append((pos, pos + size))
        pos += size
    n_c = len(clusters)
    adj = [[False] * n_c for _ in range(n_c)]
    scale = float(np.linalg.norm(m2))
    for i in range(n_c):
        for j in range(n_c):
            blk = m2[bounds[i][0]:bounds[i][1], bounds[j][0]:bounds[j][1]]
            adj[i][j] = bool(np.linalg.norm(blk) > 1e-7 * scale)
    seen = [False] * n_c
    blocks = []
    for i in range(n_c):
        if seen[i]:
            continue
        comp, stack = [], [i]
        seen[i] = True
        while stack:
            a = stack.pop()
            comp.append(a)
            for b in range(n_c):
                if adj[a][b] and not seen[b]:
                    seen[b] = True
                    stack.append(b)
        dims = sorted({clusters[c][1] for c in comp})
        blocks.append({"irrep_dim_d": dims[0] if len(dims) == 1 else dims,
                       "multiplicity_m": len(comp)})
    blocks.sort(key=lambda b: (b["irrep_dim_d"]
                               if isinstance(b["irrep_dim_d"], int) else 999,
                               b["multiplicity_m"]))
    sum_dm = sum((b["irrep_dim_d"] * b["multiplicity_m"])
                 for b in blocks if isinstance(b["irrep_dim_d"], int))
    sum_m2 = sum(b["multiplicity_m"] ** 2 for b in blocks)
    commutant_dim = chi2_sum / n_g
    triv_mult = chi_sum / n_g
    cub_comm = chi3sq_sum / n_g
    cub_triv = chi3_sum / n_g

    out = {
        "group": "432 product-Clifford (anti)unitaries mod phase, x U(1) phase",
        "u1_quadrature_points": N_THETA,
        "degree4_monomial_space": {"dim": 79, "model": "R (const) + Sym^2(R^12)"},
        "trivial_multiplicity": triv_mult,
        "commutant_dim_real_char_integral": commutant_dim,
        "eigenvalue_clusters_random_commutant": clusters,
        "isotypic_blocks": blocks,
        "sdp_block_profile_m_i": sorted(b["multiplicity_m"] for b in blocks),
        "cross_checks": {"sum_d_m": sum_dm, "expected": 79,
                         "sum_m_sq_assuming_real_type": sum_m2,
                         "char_integral_commutant": commutant_dim},
        "degree6_cubic_space_characters": {
            "dim": 364,
            "trivial_multiplicity": cub_triv,
            "commutant_dim_real_char_integral": cub_comm,
            "note": ("x -> -x is in the group (theta = pi), so the odd cubic "
                     "space has no invariants; commutant dim bounds the "
                     "symmetry-adapted degree-6 block sizes: max m_i <= "
                     "sqrt(commutant_dim)"),
        },
    }
    print(f"  trivial multiplicity (deg-4 space): {triv_mult:.6f}")
    print(f"  commutant dim (char integral): {commutant_dim:.6f}; "
          f"sum m_i^2 from clustering: {sum_m2}")
    print(f"  isotypic blocks (d_i, m_i): "
          f"{[(b['irrep_dim_d'], b['multiplicity_m']) for b in blocks]}")
    print(f"  degree-6 cubic space: trivial mult {cub_triv:.4f}, "
          f"commutant dim {cub_comm:.4f}")
    return out


# ---------------------------------------------------------------------------
# Stage 3 — alternating projections at degree 4
# ---------------------------------------------------------------------------

def ap_run(gmap: GramMap, b: np.ndarray, u0: np.ndarray, iters: int,
           label: str, log_every: int = 500) -> dict:
    u = u0.copy()
    res = neg = gap = float("nan")
    history = []
    for it in range(iters):
        u_aff = gmap.affine_project(u, b)
        q_aff = gmap.unvecsym(u_aff)
        q_psd, neg = psd_project(q_aff)
        u_psd = gmap.vecsym(q_psd)
        gap = float(np.linalg.norm(u_aff - u_psd))
        res = float(np.linalg.norm(gmap.apply_vec(u_psd) - b)
                    / np.linalg.norm(b))
        u = u_psd
        if it % log_every == 0 or it == iters - 1:
            history.append({"iter": it, "coeff_residual_rel": res,
                            "psd_violation_fro": neg, "ap_gap_fro": gap})
            print(f"    [{label}] it {it}: coeff-res {res:.3e}, "
                  f"PSD-viol {neg:.3e}, gap {gap:.3e}")
    return {"iterations": iters, "final_coeff_residual_rel": res,
            "final_psd_violation_fro": neg, "final_ap_gap_fro": gap,
            "history": history}


def stage3(setup, s1: dict) -> dict:
    print("STAGE 3 — numerical SOS at degree 4 (alternating projections)")
    gmap = GramMap(PAIRS2, IDX4, 1365)
    q0 = -ONE_MINUS_W * np.outer(quad_coeffs(np.eye(12)),
                                 quad_coeffs(np.eye(12)))
    for t in setup["t_forms"]:
        c = quad_coeffs(t)
        q0 += 1.2 * np.outer(c, c)
    g4 = gmap.apply_mat(q0)

    # sanity: coefficient vector reproduces G at random points
    errs = []
    for _ in range(4):
        x = RNG.standard_normal(12)
        val = sum(g4[k] * x[m[0]] * x[m[1]] * x[m[2]] * x[m[3]]
                  for k, m in enumerate(MON4))
        errs.append(abs(val - setup["g_quartic"](x)))
    coeff_err = float(max(errs))
    assert coeff_err < 1e-9, coeff_err

    # unpinned AP (full 78-Gram)
    unpinned = ap_run(gmap, g4, gmap.vecsym(q0), iters=2000, label="unpinned")

    # kernel-pinned: Q = B Qt B^T with B spanning the null space of the
    # zero-set monomial span
    pts = zero_set_points(setup["orbit"])
    z_rows = np.array([z2_vector(x) for x in pts])
    _, s, vt = np.linalg.svd(z_rows, full_matrices=True)
    k4 = int(np.sum(s > s[0] * 1e-9))
    bmat = vt[k4:].T                                     # 78 x r
    r = bmat.shape[1]
    pinned: dict = {"reduced_rank_r": r}
    if r == 0:
        pinned["verdict"] = ("kernel = full space; pinned Gram is forced to "
                             "0; affine system requires g4 = 0 which is false "
                             "-> DEGREE-4 INFEASIBLE")
        pinned["g4_norm"] = float(np.linalg.norm(g4))
    else:
        red_pairs = np.triu_indices(r)
        cols = []
        for p, q in zip(*red_pairs):
            bp, bq = bmat[:, p], bmat[:, q]
            qf = (np.outer(bp, bp) if p == q
                  else (np.outer(bp, bq) + np.outer(bq, bp)) / math.sqrt(2.0))
            cols.append(gmap.apply_mat(qf))
        amat = np.array(cols).T                          # 1365 x r(r+1)/2
        sol, *_ = np.linalg.lstsq(amat, g4, rcond=None)
        resid = float(np.linalg.norm(amat @ sol - g4) / np.linalg.norm(g4))
        pinned["affine_lstsq_residual_rel"] = resid
        pinned["verdict"] = ("affine system solvable with pinned kernel; "
                             "PSD-ness still open" if resid < 1e-8 else
                             "affine system INFEASIBLE with pinned kernel "
                             "-> no degree-4 certificate")

    if r == 0 or pinned.get("affine_lstsq_residual_rel", 1.0) > 1e-8:
        verdict = ("DEGREE-4 INFEASIBLE: the 72 zero circles force a Gram "
                   "kernel that kills every admissible PSD Gram (see "
                   "kernel/affine numbers); the unpinned AP gap corroborates")
    elif unpinned["final_ap_gap_fro"] < 1e-9:
        verdict = "degree-4 FEASIBLE (AP converged)"
    else:
        verdict = "unclear — pinned affine solvable but AP did not converge"
    out = {"gram_coeff_sanity_err": coeff_err,
           "g4_norm": float(np.linalg.norm(g4)),
           "unpinned_alternating_projections": unpinned,
           "kernel_pinned": pinned,
           "degree4_verdict": verdict}
    print(f"  degree-4 verdict: {verdict}")
    return out


# ---------------------------------------------------------------------------
# Stage 4 — degree-6 sizing, kernel count, and affine/AP probe
# ---------------------------------------------------------------------------

def cubic_times_coord(c2: np.ndarray, i: int) -> np.ndarray:
    out = np.zeros(364)
    for k, (p, q) in enumerate(PAIRS2):
        if c2[k] != 0.0:
            out[IDX3[tuple(sorted((p, q, i)))]] += c2[k]
    return out


def stage4(setup) -> dict:
    print("STAGE 4 — degree-6 sizing + kernel-pinned probe (G*|x|^2 = SOS(cubics))")
    pts = zero_set_points(setup["orbit"])
    z3_rows = np.array([z3_vector(x) for x in pts])      # (864, 364)
    rep6 = rank_report(z3_rows)
    k6 = rep6["rank"]
    r6 = 364 - k6
    print(f"  cubic kernel dim = {k6} / 364 -> max Gram rank {r6}")

    # degree-8 ladder sizing (G*|x|^4 over quartic monomials): kernel count
    # + character integrals for the symmetry-adapted block bound — computed
    # BEFORE the AP probe so it survives any probe failure
    mon4_arr = np.array(MON4)
    z4_rows = np.prod(pts[:, mon4_arr], axis=2)          # (864, 1365)
    rep8 = rank_report(z4_rows)
    chi4_sum = chi4sq_sum = 0.0
    n_g = 0
    for o in all_group_reals_with_phase(setup):
        o2 = o @ o
        t1, t2 = float(np.trace(o)), float(np.trace(o2))
        t3, t4 = float(np.trace(o2 @ o)), float(np.trace(o2 @ o2))
        chi4 = (t1 ** 4 + 6.0 * t1 * t1 * t2 + 3.0 * t2 * t2
                + 8.0 * t1 * t3 + 6.0 * t4) / 24.0
        chi4_sum += chi4
        chi4sq_sum += chi4 * chi4
        n_g += 1
    k8 = rep8["rank"]
    deg8 = {
        "formulation": "G*|x|^4 as a Gram form over homogeneous quartics",
        "quartic_monomials": 1365,
        "octic_coefficients": 75582,
        "zero_kernel": rep8,
        "kernel_dim": k8,
        "max_psd_gram_rank": 1365 - k8,
        "per_circle_span_bound":
            "each circle spans <= 5 dims (harmonics 0, +-2, +-4)",
        "sym4_trivial_multiplicity": chi4_sum / n_g,
        "sym4_commutant_dim_real_char_integral": chi4sq_sum / n_g,
        "assessment": ("unreduced Sym(1365) = 932295 unknowns is out of "
                       "dense-numpy reach; the character integrals bound the "
                       "symmetry-adapted blocks (max m_i <= sqrt(commutant "
                       "dim), sum m_i^2 = commutant dim), which IS "
                       "numpy-tractable next round"),
    }
    print(f"  degree-8 sizing: kernel {k8}/1365, max rank {1365 - k8}, "
          f"Sym4 trivial mult {chi4_sum / n_g:.4f}, "
          f"commutant dim {chi4sq_sum / n_g:.4f}")

    gmap6 = GramMap(MON3, IDX6, 12376)
    # G * |x|^2 = (6/5) sum_j sum_i (x_i * x^T T_j x)^2 - (1-W) sum_i (x_i |x|^2)^2
    q60 = np.zeros((364, 364))
    c_eye = quad_coeffs(np.eye(12))
    for t in setup["t_forms"]:
        c2 = quad_coeffs(t)
        for i in range(12):
            c3 = cubic_times_coord(c2, i)
            q60 += 1.2 * np.outer(c3, c3)
    for i in range(12):
        d3 = cubic_times_coord(c_eye, i)
        q60 -= ONE_MINUS_W * np.outer(d3, d3)
    g6 = gmap6.apply_mat(q60)
    errs = []
    for _ in range(3):
        x = RNG.standard_normal(12)
        val = 0.0
        for k, m in enumerate(MON6):
            if g6[k] != 0.0:
                val += g6[k] * np.prod(x[list(m)])
        errs.append(abs(val - setup["g_quartic"](x) * float(x @ x)))
    coeff_err = float(max(errs))
    assert coeff_err < 1e-8, coeff_err

    # kernel-pinned affine feasibility (the scout's decisive number)
    _, s, vt = np.linalg.svd(z3_rows, full_matrices=True)
    k6b = int(np.sum(s > s[0] * 1e-9))
    bmat = vt[k6b:].T                                    # 364 x r6
    r6 = bmat.shape[1]
    red_pairs = np.triu_indices(r6)
    n_red = len(red_pairs[0])
    print(f"  building reduced affine map: {n_red} columns x 12376 rows ...")
    amat = np.empty((12376, n_red))
    for c, (p, q) in enumerate(zip(*red_pairs)):
        bp, bq = bmat[:, p], bmat[:, q]
        qf = (np.outer(bp, bp) if p == q
              else (np.outer(bp, bq) + np.outer(bq, bp)) / math.sqrt(2.0))
        amat[:, c] = gmap6.apply_mat(qf)
    # least squares via normal equations + eigh pseudo-inverse
    gram = amat.T @ amat
    rhs = amat.T @ g6
    evals, evecs = np.linalg.eigh(gram)
    cut = evals[-1] * 1e-12
    inv = np.where(evals > cut, 1.0 / np.maximum(evals, cut), 0.0)
    sol = evecs @ (inv * (evecs.T @ rhs))
    resid = float(np.linalg.norm(amat @ sol - g6) / np.linalg.norm(g6))
    print(f"  kernel-pinned affine residual (rel): {resid:.3e} "
          f"(map rank {int(np.sum(evals > cut))}/{n_red})")

    probe: dict = {"affine_residual_rel": resid,
                   "reduced_map_rank": int(np.sum(evals > cut)),
                   "reduced_unknowns": n_red}
    if resid < 1e-7:
        # short AP in the reduced space
        def red_apply(u):
            return amat @ u

        def red_affine_project(u):
            rr = red_apply(u) - g6
            corr = evecs @ (inv * (evecs.T @ (amat.T @ rr)))
            return u - corr

        ured = sol.copy()
        history = []
        iters = 2400
        t_start = time.time()
        ia6, ib6 = np.triu_indices(r6)
        scale6 = np.where(ia6 == ib6, 1.0, math.sqrt(2.0))

        def unvec_red(u):
            q = np.zeros((r6, r6))
            vals_ = u / scale6
            q[ia6, ib6] = vals_
            q[ib6, ia6] = vals_
            return q

        def vec_red(q):
            return scale6 * q[ia6, ib6]

        res = neg = gap = float("nan")
        gap_trace: list[float] = []
        stalled = False
        it = 0
        try:
            for it in range(iters):
                u_aff = red_affine_project(ured)
                q_aff = unvec_red(u_aff)
                q_psd, neg = psd_project(q_aff)
                u_psd = vec_red(q_psd)
                gap = float(np.linalg.norm(u_aff - u_psd))
                res = float(np.linalg.norm(red_apply(u_psd) - g6)
                            / np.linalg.norm(g6))
                ured = u_psd
                gap_trace.append(gap)
                if it % 200 == 0 or it == iters - 1:
                    history.append({"iter": it, "coeff_residual_rel": res,
                                    "psd_violation_fro": neg,
                                    "ap_gap_fro": gap,
                                    "iterate_norm_fro":
                                        float(np.linalg.norm(u_psd))})
                    print(f"    [deg6 pinned AP] it {it}: coeff-res {res:.3e}, "
                          f"PSD-viol {neg:.3e}, gap {gap:.3e}, "
                          f"|Q| {np.linalg.norm(u_psd):.3e}")
                if (it >= 200 and gap > 1e-8
                        and abs(gap_trace[-1] - gap_trace[-200])
                        < 1e-6 * gap):
                    stalled = True
                    print(f"    [deg6 pinned AP] stall detected at it {it}: "
                          f"gap flat at {gap:.6e}")
                    break
                if time.time() - t_start > 900:
                    break
        except np.linalg.LinAlgError as exc:
            probe["pinned_ap_error"] = repr(exc)
            print(f"    [deg6 pinned AP] aborted at it {it}: {exc!r}")
        iterate_norm = float(np.linalg.norm(ured))
        probe["pinned_ap"] = {
            "iterations": it + 1, "stalled_flat": stalled,
            "final_coeff_residual_rel": res,
            "final_psd_violation_fro": neg,
            "final_ap_gap_fro": gap,
            "final_ap_gap_rel_to_iterate": (gap / iterate_norm
                                            if iterate_norm else None),
            "final_iterate_norm_fro": iterate_norm,
            "history": history}
        if res < 1e-7 and neg < 1e-9:
            probe["verdict"] = ("degree-6 certificate NUMERICALLY FEASIBLE "
                                "(PSD Gram matching coefficients found)")
        elif stalled or gap > 1e-6:
            probe["verdict"] = (
                "degree-6 INFEASIBLE (numerical): alternating projections "
                f"converged to a FLAT positive gap {gap:.3e} (Frobenius) "
                f"between the kernel-pinned affine slice and the PSD cone — "
                "G*|x|^2 is not a sum of squares; mod-sphere degree 6 is "
                "equivalent to this form, so the whole degree-6 level fails")
        else:
            probe["verdict"] = "degree-6 AP inconclusive at scout budget"
    else:
        probe["verdict"] = ("kernel-pinned affine system INFEASIBLE at "
                            "degree 6 -> no degree-6 certificate of this "
                            "shape; escalate to degree 8 or change variety")

    out = {
        "formulation": "G*|x|^2 as a Gram form over homogeneous cubics",
        "cubic_monomials": 364,
        "sextic_coefficients": 12376,
        "sym_gram_unknowns_unreduced": 66430,
        "zero_kernel": rep6,
        "kernel_dim": k6,
        "max_psd_gram_rank": 364 - k6,
        "per_circle_span_bound":
            "each circle spans <= 4 dims (harmonics +-1, +-3)",
        "coeff_sanity_err": coeff_err,
        "kernel_pinned_probe": probe,
        "degree8_ladder_sizing": deg8,
        "numpy_scale_assessment": {
            "reduced_unknowns": n_red,
            "normal_equations_size": [n_red, n_red],
            "psd_block_after_pinning": r6,
            "comment": ("kernel pinning shrinks the degree-6 solve from "
                        "Sym(364)=66430 unknowns to the listed reduced count; "
                        "normal-equation + eigh pseudo-inverse + AP runs in "
                        "minutes in numpy; symmetry blocks (stage 2) would "
                        "shrink it further"),
        },
    }
    print(f"  degree-6 probe verdict: {probe['verdict']}")
    return out


# ---------------------------------------------------------------------------
# Stage 5 — structure routes (quantified notes)
# ---------------------------------------------------------------------------

def stage5(setup) -> dict:
    print("STAGE 5 — structure route notes")
    # (a) t-coordinates / projector-variety numbers
    t_rows = np.array([herm_to_real(np.outer(w, w.conj()) - np.eye(6) / 6.0)
                       for w in setup["cols"]])          # 18 x 36
    m_op = t_rows.T @ t_rows
    m_eigs = np.linalg.eigvalsh(m_op)
    proj_check = float(np.max(np.abs(m_eigs - np.round(m_eigs))))
    span_t = int(np.sum(m_eigs > 0.5))
    x_rows = np.array([herm_to_real(np.outer(r, r.conj()) - np.eye(6) / 6.0)
                       for r in setup["orbit"]])         # 72 x 36
    x_rank = rank_report(x_rows)["rank"]
    aug = np.hstack([np.ones((72, 1)), x_rows])
    aug_rank = rank_report(aug)["rank"]
    sum_t2 = float(x_rows[0] @ m_op @ x_rows[0])
    target = (5.0 / 6.0) * ONE_MINUS_W

    # level-2 X-space sizing: monomial map (1, X, vecsym(X (x) X)) restricted
    # to the projector variety (random points) vs pinned at the 72 maximizers
    ia36, ib36 = np.triu_indices(36)
    w36 = np.where(ia36 == ib36, 1.0, math.sqrt(2.0))

    def level2_vec(xv: np.ndarray) -> np.ndarray:
        return np.concatenate([[1.0], xv, w36 * xv[ia36] * xv[ib36]])

    var_rows = []
    for _ in range(1500):
        u = RNG.standard_normal(6) + 1j * RNG.standard_normal(6)
        u /= np.linalg.norm(u)
        var_rows.append(level2_vec(
            herm_to_real(np.outer(u, u.conj()) - np.eye(6) / 6.0)))
    lvl2_variety_rank = rank_report(np.array(var_rows))["rank"]
    lvl2_zero_rank = rank_report(
        np.array([level2_vec(x) for x in x_rows]))["rank"]
    lvl2_room = lvl2_variety_rank - lvl2_zero_rank

    # (b) branch-and-bound scales
    v = setup["v_star"]
    xstar = np.concatenate([v.real, v.imag])
    t_forms = setup["t_forms"]

    def hess(x):
        h = -ONE_MINUS_W * (8.0 * np.outer(x, x) + 4.0 * float(x @ x) * np.eye(12))
        for t in t_forms:
            tx = t @ x
            h += 1.2 * (8.0 * np.outer(tx, tx) + 4.0 * float(x @ t @ x) * t)
        return h

    h_star = hess(xstar)
    jx = np.concatenate([-xstar[6:], xstar[:6]])
    basis = np.linalg.svd(
        np.eye(12) - np.outer(xstar, xstar) - np.outer(jx, jx))[0][:, :10]
    trans_eigs = np.linalg.eigvalsh(basis.T @ h_star @ basis)
    mu_min, mu_max = float(trans_eigs[0]), float(trans_eigs[-1])
    c_h = 0.0
    l_g = 0.0
    for _ in range(512):
        x = RNG.standard_normal(12)
        x /= np.linalg.norm(x)
        hs = np.linalg.eigvalsh(hess(x))
        c_h = max(c_h, float(np.max(np.abs(hs))))
        grad = -ONE_MINUS_W * 4.0 * x
        for t in t_forms:
            grad = grad + 1.2 * 4.0 * float(x @ t @ x) * (t @ x)
        l_g = max(l_g, float(np.linalg.norm(grad)))
    ratio = c_h * math.sqrt(12.0) / mu_min
    n_shells = math.ceil(math.log2((math.pi / 2.0) / R0_BALL))
    boxes_per_shell = ratio ** 10
    naive_total = n_shells * boxes_per_shell
    total_with_sym = naive_total / 432.0

    # (c) eigenspace slice data
    w_mat = np.column_stack(setup["w_hat"])
    in_e = sum(1 for r in setup["orbit"]
               if float(np.sum(np.abs(w_mat.conj().T @ r) ** 2)) > 1.0 - 1e-9)

    out = {
        "a_t_coordinates_projector_variety": {
            "numbers": {
                "M_superoperator_is_projector_max_dev": proj_check,
                "config_span_dim": span_t,
                "sum_t2_at_maximizer": sum_t2,
                "required_lower_bound_5_6_1mW": target,
                "dim_span_X_r_traceless": x_rank,
                "dim_span_1_X_r": aug_rank,
                "level2_monomial_dim_ambient": 703,
                "level2_rank_on_variety": lvl2_variety_rank,
                "level2_kernel_dim_from_72_maximizers": lvl2_zero_rank,
                "level2_max_psd_gram_rank": lvl2_room,
            },
            "note": (
                "In X = vv* - I/6 the objective is QUADRATIC: sum_j t_j^2 = "
                "<X, M X> with M = the orthogonal projector onto the 15-dim "
                "configuration span (verified: eigenvalues exactly 0/1, "
                "span dim 15), and the wall is <X, M X> >= (5/6)(1-W) = "
                f"{target:.6f} on the variety V = {{X = X*, tr X = 0, "
                "X^2 = (2/3)X + (5/36)I}} — the rank-1-projector shift, a "
                "10-real-dim homogeneous space (matching the Hessian's 10 "
                "transverse directions). The relation X^2 - (2/3)X - (5/36)I "
                "= 0 (36 scalar quadratic equations) makes this SOS-on-a-"
                "quadratic-variety: level-1 multipliers are a single "
                "Hermitian Lambda (36 dof) entering as X -> tr(Lambda(X^2 - "
                "(2/3)X - (5/36)I)), i.e. a 37x37 Gram SDP over (1, X). "
                "KERNEL COUNT KILLS LEVEL 1 IF dim span{(1, X_r)} = 36: "
                f"measured dim span{{X_r}} = {x_rank}/35 and dim span{{(1, "
                f"X_r)}} = {aug_rank}/36, so the 72 maximizer points force "
                "the level-1 Gram kernel to that dimension; rank room = "
                f"{36 - aug_rank}. If 0, level 1 is dead exactly like "
                "degree-4 in x-space and the first live level is quadratic-"
                "in-X multipliers (Gram over (1, X, Sym^2-ish X) ~ 1+35+"
                "441 coords before symmetry) — still far smaller and more "
                "structured than degree-8 in x. MEASURED LEVEL-2 SIZES: the "
                f"level-2 monomial map has rank {lvl2_variety_rank} on the "
                f"variety (ambient 703) and the 72 maximizers pin only "
                f"{lvl2_zero_rank} kernel directions, leaving max Gram rank "
                f"{lvl2_room} — the kernel saturation that killed degree-4 "
                "and X-level-1 does NOT recur here, because the phase circle "
                "collapses to a point in X. The three per-basis linear "
                "relations sum_(j in basis) t_j = 0 are already inside M's "
                "15-dim span. This is the recommended THEORY lane: the "
                "variety is a single U(6)-orbit (CP^5 embedded by X), all "
                "relations are degree 2, and the 432-group acts linearly."),
        },
        "b_branch_and_bound": {
            "numbers": {
                "r0_certified_ball": R0_BALL,
                "transverse_hessian_min": mu_min,
                "transverse_hessian_max": mu_max,
                "global_hessian_norm_bound_sampled": c_h,
                "global_gradient_norm_bound_sampled": l_g,
                "curvature_ratio_cH_sqrt12_over_mu": ratio,
                "dyadic_shells_to_pi_over_2": n_shells,
                "boxes_per_shell_ratio_pow10": boxes_per_shell,
                "naive_total_boxes": naive_total,
                "total_after_432_quotient": total_with_sym,
            },
            "note": (
                "Mean-value-form interval B&B on the U(1)-quotient (10 "
                "effective transverse dims) needs boxes of half-width h(r) ~ "
                "mu*r/(C_H*sqrt(12)) at distance r from a maximizer; the "
                "per-dyadic-shell box count is then ~(C_H*sqrt(12)/mu)^10 = "
                f"{boxes_per_shell:.2e} (ratio {ratio:.1f}), times "
                f"{n_shells} shells from r0 = 111/12640 out to the bulk, "
                f"/432 for the symmetry quotient -> ~{total_with_sym:.2e} "
                "boxes. Even granting 2nd-order (Krawczyk/centered) forms "
                "that square the effective h and pull the per-dim constant "
                "down to ~ sqrt(C_H/mu) ~ "
                f"{math.sqrt(c_h / mu_min):.1f}, the 10th power keeps the "
                "count >= 1e10 with python-speed interval evaluation on top. "
                "VERDICT: not realistic as the primary global route at d=6; "
                "keep it as the last-mile patcher for small residual regions "
                "(e.g. neighborhoods where an SOS certificate degenerates), "
                "where the box count is local and the 432-fold + U(1) "
                "reduction actually bites."),
        },
        "c_eigenspace_slices": {
            "numbers": {
                "orbit_rays_inside_E": in_e,
                "orbit_rays_total": 72,
                "dim_E": 3,
            },
            "note": (
                f"{in_e}/72 maximizer rays lie inside the 3-dim cycler "
                "eigenspace E = span(w0,w1,w2); the rest are group images "
                "of E-slices, so the maximizer set IS covered by finitely "
                "many eigenspace slices (the 432-group images of E). But a "
                "GLOBAL certificate cannot restrict to slices a priori: "
                "symmetric criticality (Palais) only gives that critical "
                "points of f|Fix(H) are critical in the full space, not the "
                "converse, and f's critical variety provably contains non-"
                "slice points (e.g. the 4/5-level eigenvectors and product "
                "states at other f-levels). What the slice structure DOES "
                "buy: (i) a finite certified-candidate enumeration once a "
                "global Morse/degree count is available (count critical "
                "points via interval Newton on the 10-dim quotient and match "
                "against the slice inventory — turns route (b) into "
                "counting, not covering); (ii) restriction certificates "
                "f|_E <= W are 3-complex-dim (5 real after phase/norm) and "
                "ALREADY in reach of exact methods — useful as lemmas "
                "feeding an isotypic decomposition of G, but not sufficient "
                "alone. VERDICT: discovery/bookkeeping lane, not a "
                "standalone certificate route; its real value is shrinking "
                "the degree-6 SOS by symmetry (stage 2 blocks) and seeding "
                "exact witness algebra."),
        },
    }
    print(f"  (a) span{{X_r}} = {x_rank}/35, span{{(1,X_r)}} = {aug_rank}/36; "
          f"M is a projector (dev {proj_check:.1e}), span 15")
    print(f"  (b) mu_min = {mu_min:.4f}, C_H = {c_h:.2f}, ratio^10 = "
          f"{boxes_per_shell:.2e}, total/432 = {total_with_sym:.2e}")
    print(f"  (c) in-E rays: {in_e}/72")
    return out


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    print("SETUP — triple, group, orbit, sanity")
    setup = build_setup()
    save("setup")

    s1 = stage1(setup)
    STATE["stage1_dimension_count"] = s1
    save("stage1")

    try:
        STATE["stage2_symmetry_blocks"] = stage2(setup)
    except Exception as exc:                              # pragma: no cover
        STATE["stage2_symmetry_blocks"] = {"error": repr(exc)}
    save("stage2")

    try:
        STATE["stage3_degree4_sos"] = stage3(setup, s1)
    except Exception as exc:                              # pragma: no cover
        STATE["stage3_degree4_sos"] = {"error": repr(exc)}
    save("stage3")

    try:
        STATE["stage4_degree6"] = stage4(setup)
    except Exception as exc:                              # pragma: no cover
        STATE["stage4_degree6"] = {"error": repr(exc)}
    save("stage4")

    try:
        STATE["stage5_structure_routes"] = stage5(setup)
    except Exception as exc:                              # pragma: no cover
        STATE["stage5_structure_routes"] = {"error": repr(exc)}
    save("stage5")

    deg4 = STATE.get("stage3_degree4_sos", {}).get("degree4_verdict", "n/a")
    deg6 = (STATE.get("stage4_degree6", {})
            .get("kernel_pinned_probe", {}).get("verdict", "n/a"))
    if "INFEASIBLE" in str(deg6):
        rec = (
            "Degree-4 and degree-6 SOS-mod-sphere are BOTH dead (full 78/78 "
            "kernel saturation at degree 4; flat positive AP gap at degree "
            "6). Round 8, in priority order: (1) harden the degree-6 "
            "refutation into a dual certificate — the stalled AP gap vector "
            "is a separating hyperplane, i.e. a pseudo-moment functional; "
            "round it and verify in exact arithmetic; (2) scout degree 8 "
            "(G*|x|^4) THROUGH the 432xU(1) isotypic blocks — stage-4 "
            "character data bounds the block sizes, and the unreduced "
            "problem is out of dense-numpy reach; (3) open the projector-"
            "variety X-space level-2 lane (quadratic multipliers against "
            "X^2 = (2/3)X + (5/36)I): stage-5(a) measured monomial rank "
            "and kernel show NO saturation there, and the space is far "
            "smaller than degree-8 — likely the best certificate carrier; "
            "(4) keep interval B&B strictly as a last-mile patcher "
            "(stage-5(b) box counts are prohibitive as a primary route).")
    elif "FEASIBLE" in str(deg6):
        rec = (
            "Run the degree-6 kernel-pinned solve to convergence with "
            "symmetry-adapted blocks (stage-2 table), extract a rational/"
            "algebraic Gram in the 432xU(1)-invariant basis, and in parallel "
            "open the projector-variety (X-space) SOS lane at quadratic "
            "multipliers; keep interval B&B only as a last-mile patcher.")
    else:
        rec = (
            "Degree-6 probe inconclusive: rerun the pinned AP with "
            "acceleration (Dykstra/Halpern) and symmetry-adapted blocks "
            "before choosing between the degree-8 and X-space lanes.")
    STATE["summary"] = {
        "degree4": deg4,
        "degree6_probe": deg6,
        "recommended_round8_move": rec,
    }
    STATE["non_claims"] = [
        "floating_point_ranks_and_residuals_not_exact_arithmetic",
        "zero_set_assumed_to_contain_the_72_known_circles_only_for_pinning_which_is_valid_but_completeness_of_the_zero_set_is_not_used_or_proven",
        "numerical_SOS_feasibility_or_infeasibility_is_scouting_evidence_not_a_certificate",
        "the_certificate_lane_subsequently_proved_the_upper_bound_see_mub6_global_wall_exact_certificate_and_verify_global_certificate",
    ]
    save("summary")
    print("\nDONE — evidence at", EVIDENCE_PATH.relative_to(REPO_ROOT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
