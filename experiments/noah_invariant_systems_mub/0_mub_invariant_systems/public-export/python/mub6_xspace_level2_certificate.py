#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""PRIMARY ASSAULT on the d=6 global certificate: X-space LEVEL-2 SOS.

TARGET.  Prove (or decisively scout)  max_{|v|=1} f(v) <= W = (88+3*sqrt(6))/100
via the X-space level-2 lane identified by mub6_sos_global_scout (stage 5a).

THE LANE.  X = Q_v = vv* - I/6 in Herm0(6).  The scout verified EXACTLY
(eigenvalues 0/1, dev ~9e-16) that M := C^T C — with C the 18x36 matrix of
herm_to_real'd configuration projectors T_j = w_j w_j* - I/6 — is the
orthogonal projector onto the 15-dim configuration span, so

    sum_j t_j^2 = <X, M X>,      t_j = <T_j, X>,

and the wall statement is equivalent to

    G(v) := <X, M X> - c >= 0 on V = {vv* - I/6},  c = (5/6)(1-W) = (4-sqrt6)/40.

FORMULATION CHOICE (stage 2, documented in the evidence).  Instead of the
multiplier ansatz G = sigma + <Lambda(X), X^2-(2/3)X-(5/36)I> (whose
degree-3 cancellation bookkeeping is delicate), we use the equivalent
VERONESE-PARAMETRIZED form.  Let s = s(v) be the Sym^2(C^6) coordinate
vector of v(x)v (21 complex entries, |s| = |v|^2), and

    ztilde(v) := herm_to_real(s s*)  in R^441.

The 441 entries of ztilde are exactly a basis of the Hermitian forms on
Sym^2(C^6) = the functions of degree <= 2 on V (scout: rank 441 on the
variety; 703 ambient monomials collapse to 441).  LEVEL-2 CERTIFICATE:

    find Q >= 0 (441x441 real symmetric) with
    ztilde(v)^T Q ztilde(v) = G_hom(v) * |v|^4   as a (4,4)-form identity,

where G_hom(v) = sum_j (|<w_j,v>|^2 - |v|^2/6)^2 - c*|v|^8/|v|^4 ... i.e.
the bihomogeneous version of G.  Both sides are bidegree-(4,4) forms;
equality on the unit sphere <=> identity (bihomogeneity).  A PSD Q with
this identity is a COMPLETE certificate of the wall — no multipliers are
needed because the parametrization v -> ss* absorbs the variety relations
(X^2 = (2/3)X + (5/36)I, tr X = 0 hold identically in v).  Equivalence
with monomial-Gram-mod-ideal: degree<=2 monomials z(X) restrict on V to
linear images L*ztilde, so any ideal-style certificate pushes to this one
and vice versa; the max-PSD-rank count (441 - 71 = 370, scout stage 5a)
is the same.

SYMMETRY.  The 432-element product-Clifford group (216 unitary + 216
antiunitary, census) acts on ztilde-space by exact orthogonal matrices
O_g (Sym^2 of the 6x6 action, conjugation on Herm(21)); G is invariant.
Averaging any valid Q over the group preserves PSD and the identity, so
WLOG Q is INVARIANT; the 72 maximizers force ztilde(maximizer) into
ker Q (71 dims, group-stable), so WLOG Q kills that span.  Both
reductions are EXACT (no loss of certificate power).  The numerical
solve therefore runs entirely inside

    S_pin = {Q in Sym(441): O_g Q O_g^T = Q for all g, Q|kernel-span = 0},

whose dimension is computed two ways (character integral + rank
saturation of projected random seeds).  PSD-projection maps S_pin to
itself (eigenprojections commute with the group; zero eigenvectors stay),
so alternating projections in the reduced coordinates are leak-free.

STAGES (incremental evidence writes after each):
  1. SETUP — exact M, c; <X,MX> = sum t^2 at 1e-14; orbit/witness checks;
     ztilde machinery + variety/kernel ranks (expect 441 / 71).
  2. FORMULATION — record the ansatz choice; show the task's
     "degree<=1 z" variant is dead (level-1 kernel saturation, 36/36);
     document why the parametrized form needs no multipliers.
  3. SOLVE — build the 432 O_g; character integrals (invariant dims for
     the 441-rep, Sym(441), and the (4,4)-form constraint space);
     isotypic block table; pinned invariant basis; affine least squares
     (decisive feasibility number); alternating projections; certificate
     extraction + held-out validation.
  4. IF FOUND — rounding scout: exactness probes on M, field inventory,
     precision estimate for the exact-LDL pipeline.
  5. IF INFEASIBLE — obstruction structure (stall gap functional,
     isotypic support) + level-3 sizing via character formulas.

HONEST SCOPE: float64 linear algebra throughout; "exact" labels mark
quantities that are exact by construction or verified to closed form;
everything else is numerical evidence.  A converged PSD Q here is a
NUMERICAL certificate — the exact-rounding pipeline (round 9) owns the
theorem.
"""
from __future__ import annotations

import json
import math
import time
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import CHAINS, herm_to_real
from mub6_projector_polytope_wall_study import Room
from mub6_d6_stabilizer_orbit_census import (
    D3, F3, H2, S2, X3, Z3, basis_perm, bfs_closure, canon_key, dedupe_rays,
    qubit_factor_bases, qutrit_factor_bases, witness_numeric,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "xspace-level2-certificate-2026-06-12.json")

SEED = 20260612
RNG_SAMPLES = np.random.default_rng(SEED + 1)   # variety/constraint samples
RNG_SEEDS = np.random.default_rng(SEED + 2)     # invariant-basis seeds
RNG_CHECKS = np.random.default_rng(SEED + 3)    # sanity-check draws
SQRT2 = math.sqrt(2.0)
W_WALL = (88.0 + 3.0 * math.sqrt(6.0)) / 100.0
C_TARGET = (4.0 - math.sqrt(6.0)) / 40.0        # = (5/6)(1 - W), exact form
N_TRAIN = 6000
N_VALID = 3000
T0 = time.time()

STATE: dict = {
    "schema": "invariant_systems.mub6_xspace_level2_certificate.v1",
    "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "seed": SEED,
    "rng_streams": {"samples": SEED + 1, "invariant_basis_seeds": SEED + 2,
                    "checks": SEED + 3},
    "wall": {"closed_form": "(88 + 3*sqrt(6))/100", "value": W_WALL},
    "target": {"statement": "<X, M X> >= c on V = {vv* - I/6, |v|=1}",
               "c_closed_form": "(4 - sqrt(6))/40  =  (5/6)*(1 - W)",
               "c_value": C_TARGET},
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
    print(f"  [saved evidence after {stage}; t={STATE['elapsed_seconds']}s]",
          flush=True)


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
# Setup: triple, config projector M, group, orbit (adapted from the scout)
# ---------------------------------------------------------------------------

def build_setup() -> dict:
    triple = CHAINS[6]
    room = Room(6, triple, "d=6 known triple")
    cols = [b[:, k] for b in triple for k in range(6)]
    wmat = np.column_stack(cols)                          # 6 x 18

    c18 = np.array([herm_to_real(np.outer(w, w.conj()) - np.eye(6) / 6.0)
                    for w in cols])                       # 18 x 36
    m_proj = c18.T @ c18                                  # 36 x 36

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

    return {"triple": triple, "room": room, "cols": cols, "wmat": wmat,
            "c18": c18, "m_proj": m_proj, "unitaries": unitaries,
            "antis": antis, "orbit": orbit, "v_star": v_star}


# ---------------------------------------------------------------------------
# Sym^2 / ztilde machinery
# ---------------------------------------------------------------------------

PAIRS21 = [(i, j) for i in range(6) for j in range(i, 6)]            # 21
P21I = np.array([p[0] for p in PAIRS21])
P21J = np.array([p[1] for p in PAIRS21])
W21 = np.where(P21I == P21J, 1.0, SQRT2)
IU21 = np.triu_indices(21, k=1)                                      # 210 pairs
IU441 = np.triu_indices(441)
WVEC441 = np.where(IU441[0] == IU441[1], 1.0, SQRT2)


def sym2_vec_batch(v: np.ndarray) -> np.ndarray:
    """Rows v (n,6) complex -> Sym^2 coordinate rows (n,21); |s| = |v|^2."""
    return W21[None, :] * v[:, P21I] * v[:, P21J]


def sym2_mat(g: np.ndarray) -> np.ndarray:
    """21x21 matrix S with s(g v) = S s(v); unitary when g is unitary."""
    s = np.empty((21, 21), dtype=complex)
    for col, (k, l) in enumerate(PAIRS21):
        a = np.outer(g[:, k], g[:, l])
        t = (a + a.T) * (0.5 if k == l else 0.5 * SQRT2)
        s[:, col] = _scoords(t)
    return s


def _scoords(t: np.ndarray) -> np.ndarray:
    """Sym^2 coordinates of a symmetric 6x6 tensor t (complex)."""
    out = np.empty(21, dtype=complex)
    for k, (i, j) in enumerate(PAIRS21):
        out[k] = t[i, j] * (1.0 if i == j else SQRT2)
    return out


def ztilde_from_unit(v: np.ndarray) -> np.ndarray:
    """Rows v (n,6) complex unit -> ztilde rows (n,441) = herm coords of ss*."""
    s = sym2_vec_batch(v)                                # (n,21)
    full = s[:, :, None] * s.conj()[:, None, :]          # (n,21,21)
    diag = np.real(full[:, np.arange(21), np.arange(21)])
    up = full[:, IU21[0], IU21[1]]
    return np.concatenate([diag, SQRT2 * up.real, SQRT2 * up.imag], axis=1)


def herm_basis_21() -> np.ndarray:
    """(441,21,21) complex orthonormal Hermitian basis matching herm_to_real
    component order: [diag, sqrt2*Re upper, sqrt2*Im upper]."""
    e = np.zeros((441, 21, 21), dtype=complex)
    for a in range(21):
        e[a, a, a] = 1.0
    base = 21
    for k, (i, j) in enumerate(zip(*IU21)):
        e[base + k, i, j] = 1.0 / SQRT2
        e[base + k, j, i] = 1.0 / SQRT2
    base = 231
    for k, (i, j) in enumerate(zip(*IU21)):
        e[base + k, i, j] = 1j / SQRT2
        e[base + k, j, i] = -1j / SQRT2
    return e


def unvec441(zrow: np.ndarray) -> np.ndarray:
    """Inverse of the herm coordinate map on Herm(21)."""
    h = np.zeros((21, 21), dtype=complex)
    h[np.arange(21), np.arange(21)] = zrow[:21]
    re = zrow[21:231] / SQRT2
    im = zrow[231:441] / SQRT2
    h[IU21] = re + 1j * im
    h[(IU21[1], IU21[0])] = re - 1j * im
    return h


def vecsym441(q: np.ndarray) -> np.ndarray:
    return WVEC441 * q[IU441]


def unvecsym441(u: np.ndarray) -> np.ndarray:
    q = np.zeros((441, 441))
    vals = u / WVEC441
    q[IU441] = vals
    q[(IU441[1], IU441[0])] = vals
    return q


def g_values(v: np.ndarray, wmat: np.ndarray) -> np.ndarray:
    """G(v) = sum_j (|<w_j,v>|^2 - 1/6)^2 - c on unit rows v (n,6)."""
    amps = v @ wmat.conj()                               # (n,18)
    t = np.abs(amps) ** 2 - 1.0 / 6.0
    return np.sum(t * t, axis=1) - C_TARGET


def random_unit(n: int, rng: np.random.Generator) -> np.ndarray:
    v = rng.standard_normal((n, 6)) + 1j * rng.standard_normal((n, 6))
    return v / np.linalg.norm(v, axis=1, keepdims=True)


# ---------------------------------------------------------------------------
# Stage 1 — setup numbers, exact M, variety/kernel ranks
# ---------------------------------------------------------------------------

def stage1(setup) -> dict:
    print("STAGE 1 — exact M, ztilde machinery, variety/kernel ranks")
    m = setup["m_proj"]
    idem = float(np.max(np.abs(m @ m - m)))
    eigs = np.linalg.eigvalsh(m)
    eig_dev = float(np.max(np.abs(eigs - np.round(eigs))))
    span_dim = int(round(float(np.sum(eigs))))

    # <X,MX> = sum t^2 on random v (and f relation through the Room)
    vs = random_unit(64, RNG_CHECKS)
    g_direct = g_values(vs, setup["wmat"])
    err_q = 0.0
    err_f = 0.0
    for i in range(64):
        x = herm_to_real(np.outer(vs[i], vs[i].conj()) - np.eye(6) / 6.0)
        quad = float(x @ m @ x)
        err_q = max(err_q, abs(quad - (g_direct[i] + C_TARGET)))
        f_v = 1.0 - 1.2 * (g_direct[i] + C_TARGET)
        err_f = max(err_f, abs(f_v - setup["room"].feasibility(vs[i])))
    assert err_q < 1e-13 and err_f < 1e-12, (err_q, err_f)

    # witness attainment: G = 0 on the 72-orbit
    orbit_mat = np.array(setup["orbit"])
    g_orbit = g_values(orbit_mat, setup["wmat"])
    g_orbit_max = float(np.max(np.abs(g_orbit)))
    assert g_orbit_max < 1e-13, g_orbit_max

    # ztilde sanity: unit norm, U(1) invariance, herm-basis duality
    z_chk = ztilde_from_unit(vs[:8])
    norm_dev = float(np.max(np.abs(np.linalg.norm(z_chk, axis=1) - 1.0)))
    phase = np.exp(1j * RNG_CHECKS.uniform(0, 2 * np.pi, size=(8, 1)))
    z_ph = ztilde_from_unit(vs[:8] * phase)
    u1_dev = float(np.max(np.abs(z_ph - z_chk)))
    e_basis = herm_basis_21()
    h_rand = RNG_CHECKS.standard_normal((21, 21)) \
        + 1j * RNG_CHECKS.standard_normal((21, 21))
    h_rand = (h_rand + h_rand.conj().T) / 2.0
    coords = np.real(np.tensordot(e_basis.conj(), h_rand, axes=([1, 2], [0, 1])))
    duality_dev = float(np.max(np.abs(
        coords - np.concatenate([np.diagonal(h_rand).real,
                                 SQRT2 * h_rand[IU21].real,
                                 SQRT2 * h_rand[IU21].imag]))))
    roundtrip_dev = float(np.max(np.abs(unvec441(coords) - h_rand)))
    assert max(norm_dev, u1_dev, duality_dev, roundtrip_dev) < 1e-12

    # variety rank (expect 441) and maximizer-kernel rank (expect 71)
    z_var = ztilde_from_unit(random_unit(1500, RNG_SAMPLES))
    var_rep = rank_report(z_var)
    z_max = ztilde_from_unit(orbit_mat)
    max_rep = rank_report(z_max)

    out = {
        "M_exactness": {"idempotency_max_dev": idem,
                        "eigenvalue_01_max_dev": eig_dev,
                        "span_dim_trace": span_dim,
                        "label": "exact-by-construction projector "
                                 "(verified numerically here)"},
        "quadratic_identity_max_err": err_q,
        "f_relation_max_err": err_f,
        "G_on_72_orbit_max_abs": g_orbit_max,
        "ztilde_checks": {"unit_norm_dev": norm_dev,
                          "u1_phase_invariance_dev": u1_dev,
                          "herm_basis_duality_dev": duality_dev,
                          "herm_roundtrip_dev": roundtrip_dev},
        "variety_function_rank": var_rep,
        "maximizer_kernel_rank": max_rep,
        "expected": {"variety_rank": 441, "kernel_rank": 71},
    }
    print(f"  M: idempotency dev {idem:.2e}, eig dev {eig_dev:.2e}, "
          f"span {span_dim}")
    print(f"  <X,MX> = sum t^2: max err {err_q:.2e}; G on orbit: "
          f"{g_orbit_max:.2e}")
    sv_after = var_rep["sv_after_rank"]
    print(f"  variety rank {var_rep['rank']}/441 "
          f"(sv gap {var_rep['sv_at_rank']:.2e} -> "
          f"{sv_after if sv_after is None else f'{sv_after:.2e}'}); "
          f"kernel rank {max_rep['rank']} (expect 71)")
    return out


# ---------------------------------------------------------------------------
# Stage 2 — formulation record + level-1 death check
# ---------------------------------------------------------------------------

def stage2(setup) -> dict:
    print("STAGE 2 — formulation choice + degree<=1-z death check")
    # level-1 (z = (1, X)) kernel saturation, in function coordinates:
    orbit_mat = np.array(setup["orbit"])
    rows = []
    for r in orbit_mat:
        x = herm_to_real(np.outer(r, r.conj()) - np.eye(6) / 6.0)
        rows.append(np.concatenate([[1.0], x]))
    aug = np.array(rows)                                  # 72 x 37
    aug_rep = rank_report(aug)
    # function-space ambient is 36 (constant + 35 traceless coords);
    # the 37-coordinate tr-X direction is an ideal direction.  Check the
    # only surviving rank-1 possibility: G = (affine)^2 needs rank(M) = 1.
    m_rank = int(round(float(np.trace(setup["m_proj"]))))
    out = {
        "ansatz_choice": {
            "name": "veronese_parametrized_level2",
            "z_vector": "ztilde(v) = herm_to_real(s s*), s = Sym^2 coords "
                        "of v(x)v, 441 real entries",
            "identity": "ztilde^T Q ztilde = G_hom * |v|^4 as (4,4)-forms; "
                        "Q >= 0  =>  G >= 0 on the sphere (complete "
                        "certificate, no multipliers needed)",
            "equivalence": "degree<=2 monomials in X restrict on V to "
                           "linear images of ztilde, so this formulation "
                           "has exactly the certificate power of the "
                           "monomial Gram mod the ideal <X^2-(2/3)X-(5/36)I,"
                           " tr X>; max PSD rank 370 = 441 - 71 either way",
            "why_not_affine_multipliers": "the task's first ansatz (z of "
                "degree <= 1, affine Lambda, cubic-part cancellation as "
                "linear constraints) is structurally DEAD: see "
                "level1_death below — the SOS part is forced to zero by "
                "the maximizer kernel, and a pure-multiplier identity "
                "would force G = 0 on all of V, false.  The parametrized "
                "level-2 form sidesteps the degree-3 bookkeeping entirely.",
        },
        "level1_death": {
            "span_1_X_over_orbit": aug_rep,
            "function_space_ambient": 36,
            "conclusion": "72 maximizers span the FULL 36-dim space of "
                          "degree<=1 functions on V, so any PSD Gram over "
                          "(1, X) vanishing there is 0; the single "
                          "redundant tr-X coordinate cannot carry G since "
                          f"G is rank-{m_rank} quadratic (not a perfect "
                          "square of an affine function); level-1 is dead, "
                          "confirming the scout",
        },
    }
    print(f"  span(1,X) over orbit: rank {aug_rep['rank']}/37 coords "
          f"(36-dim function space) -> level-1 SOS dead; rank(M) = {m_rank}")
    return out


# ---------------------------------------------------------------------------
# Stage 3 — group action, characters, invariant basis, affine solve, AP
# ---------------------------------------------------------------------------

def build_o_g(e_basis: np.ndarray, s21: np.ndarray, anti: bool) -> np.ndarray:
    """441x441 real orthogonal action on herm coords:
    unitary:  H -> S H S*;   antiunitary:  H -> S H^T S*."""
    eb = np.transpose(e_basis, (0, 2, 1)) if anti else e_basis
    t1 = np.matmul(s21, eb)                       # (441,21,21)
    t2 = np.matmul(t1, s21.conj().T)
    # O[b, a] = <E_b, T(E_a)>; tensordot's first index is b, second is a
    return np.real(np.tensordot(e_basis.conj(), t2, axes=([1, 2], [1, 2])))


def tr_sym_powers(u: np.ndarray, kmax: int) -> list[complex]:
    """[tr Sym^k(u) for k = 0..kmax] via Newton's identity on power sums."""
    p = [None] + [complex(np.trace(np.linalg.matrix_power(u, i)))
                  for i in range(1, kmax + 1)]
    h = [1.0 + 0j]
    for k in range(1, kmax + 1):
        h.append(sum(p[i] * h[k - i] for i in range(1, k + 1)) / k)
    return h


def stage3_group(setup) -> tuple[dict, np.ndarray, np.ndarray]:
    print("STAGE 3a — group action on ztilde-space + character integrals")
    e_basis = herm_basis_21()
    n_g = 432
    o_all = np.empty((n_g, 441, 441))
    chi441 = np.empty(n_g)
    chi441_gsq = np.empty(n_g)
    chi_f4 = np.empty(n_g)
    t_start = time.time()
    for i, u in enumerate(setup["unitaries"]):
        s21 = sym2_mat(u)
        o_all[i] = build_o_g(e_basis, s21, anti=False)
        h_u = tr_sym_powers(u, 4)
        h_u2 = tr_sym_powers(u @ u, 2)
        chi441[i] = abs(h_u[2]) ** 2
        chi441_gsq[i] = abs(h_u2[2]) ** 2
        chi_f4[i] = abs(h_u[4]) ** 2
    for i, m in enumerate(setup["antis"]):
        s21 = sym2_mat(m)
        o_all[216 + i] = build_o_g(e_basis, s21, anti=True)
        mmbar = m @ np.conj(m)
        h_mm = tr_sym_powers(mmbar, 4)
        chi441[216 + i] = h_mm[2].real        # tr Sym^2(m mbar), real
        chi441_gsq[216 + i] = abs(h_mm[2]) ** 2
        chi_f4[216 + i] = h_mm[4].real
    build_t = time.time() - t_start

    # orthogonality + equivariance + invariance checks
    orth_dev = 0.0
    for idx in RNG_CHECKS.choice(n_g, size=8, replace=False):
        o = o_all[idx]
        orth_dev = max(orth_dev, float(np.max(np.abs(o @ o.T - np.eye(441)))))
    vs = random_unit(6, RNG_CHECKS)
    z0 = ztilde_from_unit(vs)
    equiv_dev = 0.0
    g_inv_dev = 0.0
    for k in range(6):
        iu = int(RNG_CHECKS.integers(216))
        ia = int(RNG_CHECKS.integers(216))
        gu = setup["unitaries"][iu]
        ga = setup["antis"][ia]
        vu = (gu @ vs[k][:, None]).T
        va = (ga @ np.conj(vs[k])[:, None]).T
        equiv_dev = max(
            equiv_dev,
            float(np.max(np.abs(ztilde_from_unit(vu)[0] - o_all[iu] @ z0[k]))),
            float(np.max(np.abs(ztilde_from_unit(va)[0]
                                - o_all[216 + ia] @ z0[k]))))
        g_inv_dev = max(
            g_inv_dev,
            float(abs(g_values(vu, setup["wmat"])[0]
                      - g_values(vs[k:k + 1], setup["wmat"])[0])),
            float(abs(g_values(va, setup["wmat"])[0]
                      - g_values(vs[k:k + 1], setup["wmat"])[0])))
    assert orth_dev < 1e-11 and equiv_dev < 1e-11 and g_inv_dev < 1e-13

    n_vec_inv = float(np.mean(chi441))
    commutant_dim = float(np.mean(chi441 ** 2))
    n_inv_sym = float(np.mean((chi441 ** 2 + chi441_gsq) / 2.0))
    n_f4_inv = float(np.mean(chi_f4))

    out = {
        "group_size": n_g,
        "o_g_build_seconds": round(build_t, 1),
        "orthogonality_max_dev_8_samples": orth_dev,
        "equivariance_max_dev": equiv_dev,
        "G_invariance_max_dev": g_inv_dev,
        "characters": {
            "invariant_vectors_in_441_rep": n_vec_inv,
            "commutant_dim_441_rep": commutant_dim,
            "invariant_dim_Sym441": n_inv_sym,
            "invariant_44_forms_dim": n_f4_inv,
            "note": "all by exact character sums over the 432 real maps; "
                    "invariant_44_forms_dim = constraint-space dimension "
                    "for the coefficient-matching system",
        },
    }
    print(f"  built 432 O_g in {build_t:.1f}s; orth dev {orth_dev:.2e}, "
          f"equivariance dev {equiv_dev:.2e}, G-invariance {g_inv_dev:.2e}")
    print(f"  characters: inv vectors {n_vec_inv:.6f}, commutant "
          f"{commutant_dim:.4f}, dim Sym(441)^G = {n_inv_sym:.4f}, "
          f"invariant (4,4)-forms = {n_f4_inv:.4f}")
    return out, o_all, e_basis


def p_inv_batch(o_all: np.ndarray, r_batch: np.ndarray,
                log_label: str = "") -> np.ndarray:
    """Average O R O^T over the group for a batch R (n,441,441).

    Restructured as two large GEMMs per group element (tensordot) so the
    threaded BLAS sees one big multiply instead of n small ones."""
    acc = np.zeros_like(r_batch)
    t_start = time.time()
    for i in range(o_all.shape[0]):
        o = o_all[i]
        t1 = np.tensordot(o, r_batch, axes=([1], [1]))    # (441, n, 441)
        t2 = np.tensordot(t1, o, axes=([2], [1]))         # (441, n, 441)
        acc += np.transpose(t2, (1, 0, 2))
        if log_label and i % 108 == 107:
            print(f"    [{log_label}] {i + 1}/432 group elements, "
                  f"t={time.time() - t_start:.0f}s", flush=True)
    acc /= o_all.shape[0]
    return (acc + np.transpose(acc, (0, 2, 1))) / 2.0


def eig_clusters(vals: np.ndarray, rel_tol: float = 1e-7):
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


def stage3_isotypic(o_all: np.ndarray) -> dict:
    print("STAGE 3b — isotypic block table of the 441-space")
    r1 = RNG_SEEDS.standard_normal((441, 441))
    r2 = RNG_SEEDS.standard_normal((441, 441))
    c1 = p_inv_batch(o_all, np.array([(r1 + r1.T) / 2.0]))[0]
    c2 = p_inv_batch(o_all, np.array([(r2 + r2.T) / 2.0]))[0]
    # idempotency / group-closure proxy
    c1b = p_inv_batch(o_all, np.array([c1]))[0]
    idem_dev = float(np.linalg.norm(c1b - c1) / np.linalg.norm(c1))

    vals, vecs = np.linalg.eigh(c1)
    clusters = eig_clusters(vals)
    m2 = vecs.T @ c2 @ vecs
    bounds = []
    pos = 0
    for _, size in clusters:
        bounds.append((pos, pos + size))
        pos += size
    n_c = len(clusters)
    scale = float(np.linalg.norm(m2))
    adj = [[bool(np.linalg.norm(
        m2[bounds[i][0]:bounds[i][1], bounds[j][0]:bounds[j][1]])
        > 1e-7 * scale) for j in range(n_c)] for i in range(n_c)]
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
    sum_dm = sum(b["irrep_dim_d"] * b["multiplicity_m"] for b in blocks
                 if isinstance(b["irrep_dim_d"], int))
    out = {
        "p_inv_idempotency_rel_dev": idem_dev,
        "eigenvalue_clusters_random_invariant": clusters,
        "isotypic_blocks": blocks,
        "sum_d_m": sum_dm,
        "expected_sum": 441,
    }
    print(f"  P_inv idempotency rel dev {idem_dev:.2e} (group-closure proxy)")
    print(f"  isotypic blocks (d_i, m_i): "
          f"{[(b['irrep_dim_d'], b['multiplicity_m']) for b in blocks]}")
    print(f"  sum d*m = {sum_dm} (expect 441)")
    return out


def stage3_basis(o_all: np.ndarray, z_max: np.ndarray, n_inv_sym: float) -> tuple[dict, np.ndarray, np.ndarray]:
    print("STAGE 3c — pinned invariant basis of Sym(441)")
    # kernel span from the 72 maximizers
    u_svd, s_svd, vt_svd = np.linalg.svd(z_max, full_matrices=False)
    k_rank = int(np.sum(s_svd > s_svd[0] * 1e-9))
    u_k = vt_svd[:k_rank].T                                # 441 x 71
    pi_pin = np.eye(441) - u_k @ u_k.T

    n_target = int(round(n_inv_sym))
    n_new = n_target + 24
    rows_acc: np.ndarray | None = None
    rank = -1
    for attempt in range(4):
        print(f"  seeding {n_new} random symmetric matrices "
              f"-> Pi R Pi -> group average ...", flush=True)
        r = RNG_SEEDS.standard_normal((n_new, 441, 441))
        r = (r + np.transpose(r, (0, 2, 1))) / 2.0
        r = np.matmul(pi_pin, np.matmul(r, pi_pin))
        r = p_inv_batch(o_all, r, log_label=f"P_inv batch {attempt}")
        new_rows = np.array([vecsym441(r[a]) for a in range(n_new)])
        del r
        rows_acc = (new_rows if rows_acc is None
                    else np.vstack([rows_acc, new_rows]))
        sv = np.linalg.svd(rows_acc, compute_uv=False)
        rank = int(np.sum(sv > sv[0] * 1e-9))
        print(f"  seed-image rank {rank} / {rows_acc.shape[0]} seeds "
              f"(sv gap {sv[rank - 1]:.2e} -> "
              f"{sv[rank] if rank < len(sv) else 0:.2e})")
        if rank <= rows_acc.shape[0] - 8:
            break
        n_new = 64                                         # add more seeds
    _, sv_f, vt_f = np.linalg.svd(rows_acc, full_matrices=False)
    e_stack = vt_f[:rank]                                  # (r_pin, 97461)

    # verification: invariance + kernel-kill on 3 random basis elements
    take = RNG_CHECKS.choice(rank, size=min(3, rank), replace=False)
    inv_dev = 0.0
    ker_dev = 0.0
    for a in take:
        q = unvecsym441(e_stack[a])
        q_avg = p_inv_batch(o_all, np.array([q]))[0]
        inv_dev = max(inv_dev, float(np.linalg.norm(q_avg - q)))
        ker_dev = max(ker_dev, float(np.max(np.abs(q @ u_k))))
    out = {
        "kernel": {"rank": k_rank,
                   "sv_at_rank": float(s_svd[k_rank - 1]),
                   "sv_after_rank": float(s_svd[k_rank])
                   if k_rank < len(s_svd) else None,
                   "expected": 71},
        "n_inv_sym_character": n_inv_sym,
        "pinned_invariant_dim_r_pin": rank,
        "seed_count_used": int(rows_acc.shape[0]),
        "basis_invariance_max_dev_3_samples": inv_dev,
        "basis_kernel_kill_max_dev_3_samples": ker_dev,
        "note": "r_pin < dim Sym(441)^G because invariant matrices "
                "touching the (group-stable) 71-dim maximizer span are "
                "projected out",
    }
    print(f"  kernel rank {k_rank} (expect 71); r_pin = {rank} "
          f"(unpinned invariant dim {n_inv_sym:.2f})")
    print(f"  basis checks: invariance dev {inv_dev:.2e}, "
          f"kernel-kill dev {ker_dev:.2e}")
    return out, e_stack, u_k


def stage3_affine(e_stack: np.ndarray, setup) -> tuple[dict, dict]:
    print("STAGE 3d — affine coefficient-matching system (decisive)")
    r_pin = e_stack.shape[0]
    v_train = random_unit(N_TRAIN, RNG_SAMPLES)
    v_valid = random_unit(N_VALID, RNG_SAMPLES)
    z_train = ztilde_from_unit(v_train)
    z_valid = ztilde_from_unit(v_valid)
    b_train = g_values(v_train, setup["wmat"])
    b_valid = g_values(v_valid, setup["wmat"])

    a_train = np.empty((N_TRAIN, r_pin))
    a_valid = np.empty((N_VALID, r_pin))
    t_start = time.time()
    for a in range(r_pin):
        q = unvecsym441(e_stack[a])
        a_train[:, a] = np.einsum("si,si->s", z_train @ q, z_train)
        a_valid[:, a] = np.einsum("si,si->s", z_valid @ q, z_valid)
    print(f"  constraint matrices built in {time.time() - t_start:.0f}s")

    u_a, s_a, vt_a = np.linalg.svd(a_train, full_matrices=False)
    rank_a = int(np.sum(s_a > s_a[0] * 1e-10))
    b_proj = u_a[:, :rank_a] @ (u_a[:, :rank_a].T @ b_train)
    b_range_resid = float(np.linalg.norm(b_train - b_proj)
                          / np.linalg.norm(b_train))
    y0 = vt_a[:rank_a].T @ ((u_a[:, :rank_a].T @ b_train) / s_a[:rank_a])
    lstsq_resid = float(np.linalg.norm(a_train @ y0 - b_train)
                        / np.linalg.norm(b_train))
    val_resid0 = float(np.linalg.norm(a_valid @ y0 - b_valid)
                       / np.linalg.norm(b_valid))
    out = {
        "n_train": N_TRAIN, "n_valid": N_VALID,
        "r_pin": r_pin,
        "constraint_rank": rank_a,
        "sv_max": float(s_a[0]),
        "sv_at_rank": float(s_a[rank_a - 1]),
        "sv_after_rank": float(s_a[rank_a]) if rank_a < len(s_a) else None,
        "b_range_residual_rel": b_range_resid,
        "lstsq_residual_rel": lstsq_resid,
        "validation_residual_rel_at_lstsq": val_resid0,
        "verdict": ("AFFINE FEASIBLE (G is in the span of pinned-invariant "
                    "level-2 SOS coefficient images); PSD-ness decided by AP"
                    if b_range_resid < 1e-9 else
                    "AFFINE INFEASIBLE — no pinned invariant Gram matches "
                    "G's coefficients; level-2 dead in this lane"),
    }
    cache = {"a_train": a_train, "s_a": s_a, "u_a": u_a, "vt_a": vt_a,
             "rank_a": rank_a, "b_train": b_train, "y0": y0,
             "z_valid": z_valid, "b_valid": b_valid,
             "z_max": ztilde_from_unit(np.array(setup["orbit"]))}
    print(f"  constraint rank {rank_a}/{r_pin}; b-range residual "
          f"{b_range_resid:.3e}; lstsq residual {lstsq_resid:.3e}; "
          f"validation {val_resid0:.3e}")
    print(f"  verdict: {out['verdict']}")
    return out, cache


def stage3_ap(e_stack: np.ndarray, cache: dict, max_iters: int = 20000,
              time_cap: float = 1500.0) -> tuple[dict, np.ndarray]:
    print("STAGE 3e — alternating projections in the reduced space")
    a_train = cache["a_train"]
    b_train = cache["b_train"]
    u_a, s_a, vt_a = cache["u_a"], cache["s_a"], cache["vt_a"]
    rank_a = cache["rank_a"]
    ur = u_a[:, :rank_a]
    vr = vt_a[:rank_a].T
    sr = s_a[:rank_a]

    def affine_project(y):
        resid = a_train @ y - b_train
        return y - vr @ ((ur.T @ resid) / sr)

    y = cache["y0"].copy()
    history = []
    gap_trace = []
    res = neg = gap = float("nan")
    leak = 0.0
    stalled = False
    t_start = time.time()
    it = 0
    for it in range(max_iters):
        y_aff = affine_project(y)
        q = unvecsym441(e_stack.T @ y_aff)
        vals, vecs = np.linalg.eigh(q)
        neg = float(np.sqrt(np.sum(np.minimum(vals, 0.0) ** 2)))
        q_psd = (vecs * np.maximum(vals, 0.0)) @ vecs.T
        u_psd = vecsym441(q_psd)
        y_psd = e_stack @ u_psd
        leak = float(np.linalg.norm(u_psd - e_stack.T @ y_psd))
        gap = float(np.linalg.norm(y_aff - y_psd))
        res = float(np.linalg.norm(a_train @ y_psd - b_train)
                    / np.linalg.norm(b_train))
        y = y_psd
        gap_trace.append(gap)
        if it % 250 == 0 or it == max_iters - 1:
            history.append({"iter": it, "coeff_residual_rel": res,
                            "psd_violation_fro": neg, "ap_gap": gap,
                            "subspace_leak": leak})
            print(f"    [AP] it {it}: coeff-res {res:.3e}, PSD-viol "
                  f"{neg:.3e}, gap {gap:.3e}, leak {leak:.2e}", flush=True)
        y_scale = float(np.linalg.norm(y)) or 1.0
        if gap < 1e-12 * max(1.0, y_scale):
            print(f"    [AP] converged at it {it}: gap {gap:.3e}")
            break
        if (it >= 500 and gap > 1e-9
                and abs(gap_trace[-1] - gap_trace[-500]) < 1e-5 * gap):
            stalled = True
            print(f"    [AP] stall detected at it {it}: gap flat at "
                  f"{gap:.6e}")
            break
        if time.time() - t_start > time_cap:
            print(f"    [AP] time cap hit at it {it}")
            break
    out = {
        "iterations": it + 1,
        "stalled_flat": stalled,
        "final_coeff_residual_rel": res,
        "final_psd_violation_fro": neg,
        "final_ap_gap": gap,
        "final_subspace_leak": leak,
        "final_iterate_norm": float(np.linalg.norm(y)),
        "seconds": round(time.time() - t_start, 1),
        "history": history,
    }
    return out, y


def stage3_certificate(e_stack: np.ndarray, y: np.ndarray, cache: dict,
                       setup) -> dict:
    print("STAGE 3f — certificate extraction + held-out validation")
    q = unvecsym441(e_stack.T @ y)
    vals, vecs = np.linalg.eigh(q)
    lam_max = float(vals[-1])
    lam_min = float(vals[0])
    zero_cluster = int(np.sum(np.abs(vals) < 1e-8 * max(lam_max, 1e-30)))
    pos_vals = vals[vals > 1e-8 * lam_max]
    lam_min_pos = float(pos_vals[0]) if len(pos_vals) else None
    rank_q = int(len(pos_vals))

    # held-out validation of the identity on fresh samples
    z_valid, b_valid = cache["z_valid"], cache["b_valid"]
    sigma_valid = np.einsum("si,si->s", z_valid @ q, z_valid)
    val_abs = float(np.max(np.abs(sigma_valid - b_valid)))
    val_rel = float(np.linalg.norm(sigma_valid - b_valid)
                    / np.linalg.norm(b_valid))
    # exact-zero check on the 72 maximizers
    z_max = cache["z_max"]
    sigma_max = np.einsum("si,si->s", z_max @ q, z_max)
    max_orbit_dev = float(np.max(np.abs(sigma_max)))
    # second fresh batch, different stream position
    v_fresh = random_unit(2000, RNG_CHECKS)
    z_fresh = ztilde_from_unit(v_fresh)
    b_fresh = g_values(v_fresh, setup["wmat"])
    sigma_fresh = np.einsum("si,si->s", z_fresh @ q, z_fresh)
    fresh_abs = float(np.max(np.abs(sigma_fresh - b_fresh)))

    out = {
        "Q_spectrum": {
            "lambda_max": lam_max, "lambda_min": lam_min,
            "rank_at_1e-8": rank_q, "zero_cluster_size": zero_cluster,
            "lambda_min_positive": lam_min_pos,
            "max_psd_rank_bound": 370,
            "eigenvalues": [float(x) for x in vals],
        },
        "identity_validation": {
            "held_out_max_abs_err": val_abs,
            "held_out_rel_err": val_rel,
            "fresh_2000_max_abs_err": fresh_abs,
            "sigma_on_72_maximizers_max_abs": max_orbit_dev,
            "G_scale_on_validation": float(np.max(np.abs(b_valid))),
        },
    }
    print(f"  Q: rank {rank_q} (bound 370), zero cluster {zero_cluster} "
          f"(>= 71 expected), lam_max {lam_max:.4e}, lam_min {lam_min:.3e}, "
          f"lam_min_pos {lam_min_pos if lam_min_pos is None else f'{lam_min_pos:.3e}'}")
    print(f"  identity: held-out max abs err {val_abs:.3e} "
          f"(rel {val_rel:.3e}), fresh batch {fresh_abs:.3e}, "
          f"orbit zeros {max_orbit_dev:.3e}")
    return out


# ---------------------------------------------------------------------------
# Stage 4 — rounding scout (numerical-certificate-found branch)
# ---------------------------------------------------------------------------

def stage4_rounding(setup, cert: dict, affine: dict, ap: dict) -> dict:
    print("STAGE 4 — exact-rounding pipeline scout")
    m = setup["m_proj"]
    # exactness probes on M: which scaled entries are integers?
    probes = {}
    for k in (6, 12, 36, 72, 144):
        dev = float(np.max(np.abs(k * m - np.round(k * m))))
        probes[f"{k}*M_integer_max_dev"] = dev
    # sqrt3 pattern probe: fit each nonzero entry to (a + b*sqrt3)/144
    s3 = math.sqrt(3.0)
    a_fit = np.round(144 * m)                              # rational guess
    resid_rat = float(np.max(np.abs(144 * m - a_fit)))
    fit_note = (f"144*M integer max dev {probes['144*M_integer_max_dev']:.2e}"
                f"; pure-rational fit residual {resid_rat:.2e}")
    if resid_rat > 1e-6:
        # mixed (a + b*sqrt3)/144 fit, entrywise
        b_fit = np.round((144 * m - a_fit) / s3)
        resid_mixed = float(np.max(np.abs(144 * m - a_fit - s3 * b_fit)))
        fit_note += f"; (a + b*sqrt3)/144 fit residual {resid_mixed:.2e}"

    lam_min_pos = cert["Q_spectrum"]["lambda_min_positive"]
    lam_max = cert["Q_spectrum"]["lambda_max"]
    res = ap["final_coeff_residual_rel"]
    cond_gap = (lam_max / lam_min_pos) if lam_min_pos else float("inf")
    digits_needed = (math.ceil(math.log10(cond_gap)) + 6
                     if lam_min_pos else None)
    out = {
        "exact_data_inventory": {
            "M": fit_note,
            "c": "(4 - sqrt(6))/40 — exact in Q(sqrt6)",
            "group": "216+216 product Cliffords, entries in Q(zeta_24); "
                     "O_g real entries in Q(sqrt2, sqrt3)",
            "witness_kernel": "72-orbit of v* with entries in "
                              "Q(zeta_24)(sqrt5) (mub6_d6_wall_attainment_"
                              "exact W0/W1/W2, census orbit); ztilde images "
                              "and the 71-dim kernel live in the real "
                              "subfield of Q(zeta_24, sqrt5) — degree <= 8 "
                              "over Q",
        },
        "rounding_plan": [
            "1. reproduce the pinned invariant basis EXACTLY: group "
            "averaging over Q(sqrt2,sqrt3) entries (432 rational-quadratic "
            "matrices), kernel projector from the exact witness orbit "
            "(rational arithmetic in the degree-8 field via Fraction "
            "8-tuples, as in mub6_d6_wall_attainment_exact)",
            "2. solve the coefficient-matching system A y = b exactly over "
            "the field on the invariant basis (constraint rank "
            f"{affine['constraint_rank']}, unknowns {affine['r_pin']}); "
            "the float solution y* guides which solution-manifold point "
            "to take: project the numerical y onto the exact affine set",
            "3. exact PSD check: LDL (fraction-free Cholesky) of the "
            "rounded Q on the 370-dim quotient (Q acts as 0 on the "
            "71-dim kernel by construction)",
            "4. certificate statement: ztilde^T Q ztilde = G_hom*|v|^4 as "
            "(4,4)-forms (finitely many linear identities over the field) "
            "+ Q >= 0 exactly  =>  max f <= W  unconditionally",
        ],
        "precision_estimate": {
            "lambda_min_positive": lam_min_pos,
            "lambda_max": lam_max,
            "spectral_cond_gap": cond_gap,
            "achieved_coeff_residual": res,
            "estimated_decimal_digits_for_rounding": digits_needed,
            "assessment": ("rounding is FEASIBLE if the exact affine "
                           "projection moves Q by less than lambda_min_pos; "
                           "current numbers say the move is ~coeff_residual "
                           f"* |b| ~ {res:.1e}, vs lambda_min_pos "
                           f"{lam_min_pos if lam_min_pos else float('nan'):.1e}"
                           " — compare directly" if lam_min_pos else
                           "no positive spectral floor — rank-deficient "
                           "boundary solution; rounding needs a "
                           "face-restricted formulation"),
        },
    }
    print(f"  M probes: {fit_note}")
    print(f"  precision: cond gap {cond_gap:.2e}, est digits "
          f"{digits_needed}")
    return out


# ---------------------------------------------------------------------------
# Stage 5 — obstruction structure (infeasible branch)
# ---------------------------------------------------------------------------

def stage5_obstruction(e_stack, cache, ap_out, y_final, setup,
                       iso_blocks) -> dict:
    print("STAGE 5 — obstruction structure + level-3 sizing")
    a_train = cache["a_train"]
    b_train = cache["b_train"]
    u_a, s_a, vt_a = cache["u_a"], cache["s_a"], cache["vt_a"]
    rank_a = cache["rank_a"]
    ur, vr, sr = u_a[:, :rank_a], vt_a[:rank_a].T, s_a[:rank_a]
    resid = a_train @ y_final - b_train
    y_aff = y_final - vr @ ((ur.T @ resid) / sr)
    q_aff = unvecsym441(e_stack.T @ y_aff)
    vals, vecs = np.linalg.eigh(q_aff)
    q_psd = (vecs * np.maximum(vals, 0.0)) @ vecs.T
    delta = q_aff - q_psd                  # the separating direction
    dn = float(np.linalg.norm(delta))
    delta_n = delta / dn if dn > 0 else delta
    d_vals = np.linalg.eigvalsh(delta_n)

    # level-3 sizing by characters: z3 = herm(s3 s3*), s3 = Sym^3(v) (56)
    chi3 = np.empty(432)
    chi3_gsq = np.empty(432)
    chi_f6 = np.empty(432)
    for i, u in enumerate(setup["unitaries"]):
        h_u = tr_sym_powers(u, 6)
        h_u2 = tr_sym_powers(u @ u, 3)
        chi3[i] = abs(h_u[3]) ** 2
        chi3_gsq[i] = abs(h_u2[3]) ** 2
        chi_f6[i] = abs(h_u[6]) ** 2
    for i, m in enumerate(setup["antis"]):
        h_mm = tr_sym_powers(m @ np.conj(m), 6)
        chi3[216 + i] = h_mm[3].real
        chi3_gsq[216 + i] = abs(h_mm[3]) ** 2
        chi_f6[216 + i] = h_mm[6].real
    n3_vec = float(np.mean(chi3))
    n3_sym = float(np.mean((chi3 ** 2 + chi3_gsq) / 2.0))
    n_f6 = float(np.mean(chi_f6))

    out = {
        "stall_gap_functional": {
            "ap_gap": ap_out["final_ap_gap"],
            "delta_fro": dn,
            "delta_eig_min": float(d_vals[0]),
            "delta_eig_max": float(d_vals[-1]),
            "delta_neg_mass": float(np.sqrt(np.sum(
                np.minimum(d_vals, 0.0) ** 2))),
            "interpretation": "delta = Q_aff - PSD(Q_aff) at the stall is "
                              "a separating hyperplane between the affine "
                              "slice and the cone — a pseudo-moment "
                              "functional candidate for a level-2 "
                              "REFUTATION certificate",
        },
        "level3_sizing": {
            "z3_space": "herm coords of (Sym^3 v)(Sym^3 v)* — 56^2 = 3136",
            "gram_unknowns_sym3136": 3136 * 3137 // 2,
            "invariant_vectors_3136_rep": n3_vec,
            "invariant_dim_Sym3136": n3_sym,
            "constraint_space_invariant_66_forms": n_f6,
            "assessment": ("level-3 invariant solve = ~"
                           f"{n3_sym:.0f} unknowns vs ~{n_f6:.0f} invariant "
                           "constraints; the group-average build of the "
                           "invariant basis scales as n*432*2*3136^3 flops "
                           "— heavy (~3e16) but blockable via isotypic "
                           "projection first; feasible as a dedicated "
                           "round, not a scout"),
        },
        "isotypic_blocks_for_reference": iso_blocks,
    }
    print(f"  delta spectrum: [{d_vals[0]:.3e}, {d_vals[-1]:.3e}]")
    print(f"  level-3: dim Sym(3136)^G ~ {n3_sym:.1f}, invariant (6,6) "
          f"forms ~ {n_f6:.1f}")
    return out


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    print("SETUP — triple, group, orbit")
    setup = build_setup()
    STATE["setup"] = {"group": {"unitary": 216, "antiunitary": 216},
                      "orbit_rays": 72}
    save("setup")

    s1 = stage1(setup)
    STATE["stage1_setup_exact_M"] = s1
    save("stage1")

    STATE["stage2_formulation"] = stage2(setup)
    save("stage2")

    s3 = {}
    s3a, o_all, _e_basis = stage3_group(setup)
    s3["group_action"] = s3a
    STATE["stage3_solve"] = s3
    save("stage3a")

    z_max = ztilde_from_unit(np.array(setup["orbit"]))
    s3["isotypic"] = stage3_isotypic(o_all)
    save("stage3b")

    s3c, e_stack, u_k = stage3_basis(
        o_all, z_max, s3a["characters"]["invariant_dim_Sym441"])
    s3["invariant_basis"] = s3c
    save("stage3c")
    del o_all                                              # free 670 MB

    s3d, cache = stage3_affine(e_stack, setup)
    s3["affine"] = s3d
    save("stage3d")

    verdict = "unclear"
    if s3d["b_range_residual_rel"] < 1e-8:
        ap_out, y_final = stage3_ap(e_stack, cache)
        s3["alternating_projections"] = ap_out
        save("stage3e")
        cert = stage3_certificate(e_stack, y_final, cache, setup)
        s3["certificate"] = cert
        # store the reduced solution vector for replay/round-9 use
        s3["solution_y_reduced"] = [float(x) for x in y_final]
        s3["solution_recipe"] = (
            "Q = unvecsym441(E^T y) with E the pinned invariant basis "
            "regenerated deterministically from rng stream "
            f"{SEED + 2} by this module's stage3_basis")
        save("stage3f")

        ok = (ap_out["final_coeff_residual_rel"] < 1e-9
              and ap_out["final_ap_gap"] < 1e-9
              and cert["identity_validation"]["held_out_rel_err"] < 1e-8)
        near = (ap_out["final_coeff_residual_rel"] < 1e-6
                and not ap_out["stalled_flat"])
        if ok:
            verdict = "NUMERICAL CERTIFICATE FOUND"
            STATE["stage4_rounding_scout"] = stage4_rounding(
                setup, cert, s3d, ap_out)
            save("stage4")
        elif ap_out["stalled_flat"]:
            verdict = "level-2 INFEASIBLE (numerical): AP stalled at a flat gap"
            STATE["stage5_obstruction"] = stage5_obstruction(
                e_stack, cache, ap_out, y_final, setup,
                s3["isotypic"]["isotypic_blocks"])
            save("stage5")
        else:
            verdict = ("unclear: AP neither converged nor stalled within "
                       "budget" + (" (residuals still decreasing)"
                                   if near else ""))
            STATE["stage5_obstruction"] = stage5_obstruction(
                e_stack, cache, ap_out, y_final, setup,
                s3["isotypic"]["isotypic_blocks"])
            save("stage5")
    else:
        verdict = ("level-2 AFFINE INFEASIBLE: G is not in the span of "
                   "pinned invariant level-2 coefficient images")
        y0 = cache["y0"]
        ap_stub = {"final_ap_gap": float("nan"),
                   "final_coeff_residual_rel":
                       s3d["lstsq_residual_rel"]}
        STATE["stage5_obstruction"] = stage5_obstruction(
            e_stack, cache, ap_stub, y0, setup,
            s3["isotypic"]["isotypic_blocks"])
        save("stage5")

    STATE["summary"] = {
        "verdict": verdict,
        "ansatz": "veronese-parametrized level-2: ztilde = herm(ss*), "
                  "s = Sym^2(v); Q >= 0 invariant, maximizer-kernel pinned; "
                  "identity ztilde^T Q ztilde = G_hom*|v|^4 as (4,4)-forms",
        "numbers": {
            "r_pin": s3.get("affine", {}).get("r_pin"),
            "constraint_rank": s3.get("affine", {}).get("constraint_rank"),
            "b_range_residual_rel":
                s3.get("affine", {}).get("b_range_residual_rel"),
            "final_coeff_residual_rel":
                s3.get("alternating_projections", {})
                .get("final_coeff_residual_rel"),
            "final_ap_gap":
                s3.get("alternating_projections", {}).get("final_ap_gap"),
            "held_out_rel_err":
                s3.get("certificate", {})
                .get("identity_validation", {}).get("held_out_rel_err"),
            "Q_rank": s3.get("certificate", {})
                .get("Q_spectrum", {}).get("rank_at_1e-8"),
            "lambda_min_positive": s3.get("certificate", {})
                .get("Q_spectrum", {}).get("lambda_min_positive"),
        },
    }
    STATE["non_claims"] = [
        "float64_linear_algebra_throughout_not_exact_arithmetic",
        "a_converged_PSD_Q_is_a_numerical_certificate_only_the_exact_rounding_pipeline_owns_the_theorem",
        "sampling_based_polynomial_identity_testing_relies_on_rank_saturation_of_the_invariant_44_form_space_reported_not_proven",
        "completeness_of_the_72_maximizer_orbit_is_census_evidence_used_only_for_kernel_pinning_which_is_necessary_not_assumed_sufficient",
        "exact_rounding_subsequently_landed_the_upper_bound_is_proven_by_mub6_global_wall_exact_certificate_and_checked_by_verify_global_certificate",
    ]
    save("summary")
    print("\nDONE —", verdict)
    print("evidence at", EVIDENCE_PATH.relative_to(REPO_ROOT))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
