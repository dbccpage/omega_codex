#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Round 2 move 1: symmetry-orbit dissection of the d=6 wall maximizer.

The known triple {Z2⊗Z3, X2⊗Q0, Y2⊗Q1} admits an order-3 ray-set cycler
U = C ⊗ V (C a qubit Clifford cycling Z→X→Y, V a qutrit word in {F, D}
cycling Z3→Q0→Q1).  Conjugation by U permutes the 18 configuration
projectors exactly (rays have phase-free projectors), so it preserves the
simplex span, commutes with the residual projection R, and f(Uv) = f(v).

This module answers, with receipts:

1. WHAT U³ ACTUALLY IS — the cycling condition only fixes U up to the
   ray-stabilizer, so U³ need not be scalar; we record its structure and
   the true projective order of U.  (The naive 'normalize U³ to I via a
   cube root of one entry' from the first attempt is unsound; this redo
   does not normalize at all.)
2. EIGENSPACE-COLLAPSE HYPOTHESIS — honest projected ascent inside every
   eigenspace of U; the round-1 wall W must NOT appear if the maximizer
   is not an eigenvector.
3. ORBIT STRUCTURE — Newton-polished maximizer v*; |<v*, Uv*>| decides
   eigenvector-vs-orbit; the orbit Gram records the geometry.
4. THE EXTREMAL CUBIC — the overlap profile of v* is threefold-democratic
   (a,a,b,b,c,c) against all three bases (round 1).  Normalization gives
   e1 = a+b+c = 1/2; the closed-form wall W = (88+3√6)/100 FORCES
   e2 = ab+ac+bc = (36+√6)/480 through the Lemma-1 feasibility identity;
   the only free symmetric function is e3 = abc.  Newton polish gives
   coordinates to ~1e-12, enough to fit e3 over Q(√6) decisively and to
   check that the cubic t³ − e1·t² + e2·t − e3 reproduces (a,b,c).

Evidence JSON; frozen seed; sampled values remain lower bounds.
"""
from __future__ import annotations

import cmath
import itertools
import json
import math
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

import numpy as np

from mub6_projector_polytope_invariants import CHAINS, verify_chain
from mub6_projector_polytope_wall_study import Room

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "projector-polytope-symmetry-orbit-2026-06-11.json")

RNG = np.random.default_rng(26061126)  # frozen seed — replayable

W_WALL = (88.0 + 3.0 * math.sqrt(6.0)) / 100.0  # round-1 closed form (conjecture)


# ---------------------------------------------------------------------------
# Exact Q(√6) arithmetic (dependency-free): x = a + b·√6 with a, b ∈ Q
# ---------------------------------------------------------------------------

class Q6:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o: "Q6") -> "Q6":
        return Q6(self.a + o.a, self.b + o.b)

    def __sub__(self, o: "Q6") -> "Q6":
        return Q6(self.a - o.a, self.b - o.b)

    def __mul__(self, o: "Q6") -> "Q6":
        return Q6(self.a * o.a + 6 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __float__(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(6.0)

    def __repr__(self) -> str:
        return f"({self.a}) + ({self.b})*sqrt6"


def fit_q6(x: float, *, max_r: int = 1500, max_q: int = 120,
           tol: float = 2e-11) -> tuple[Q6, float] | None:
    """Smallest-denominator (p + q√6)/r matching x within tol."""
    s6 = math.sqrt(6.0)
    for r in range(1, max_r + 1):
        xr = x * r
        for q in range(-max_q, max_q + 1):
            p = xr - q * s6
            pr = round(p)
            if abs(p - pr) < tol * r:
                cand = Q6(Fraction(pr, r), Fraction(q, r))
                return cand, abs(float(cand) - x)
    return None


# ---------------------------------------------------------------------------
# The ray-set cycler U = C ⊗ V
# ---------------------------------------------------------------------------

def maps_rays(u: np.ndarray, b_from: np.ndarray, b_to: np.ndarray,
              tol: float = 1e-9) -> bool:
    """u maps the columns of b_from onto the columns of b_to up to phase and
    permutation  ⟺  |b_to† u b_from| is a permutation matrix."""
    m = np.abs(b_to.conj().T @ u @ b_from)
    n = m.shape[0]
    return bool(np.allclose(np.sort(m, axis=0)[-1], 1.0, atol=tol)
                and np.allclose(m.sum(axis=0), 1.0, atol=tol)
                and np.allclose(m.sum(axis=1), 1.0, atol=tol))


def _word_search(gens: dict[str, np.ndarray], cycles: list[tuple[np.ndarray, np.ndarray]],
                 max_len: int) -> tuple[str, np.ndarray]:
    """Shortest word in the generators whose matrix maps every (from, to)
    ray-set pair in `cycles`."""
    names = sorted(gens)
    for length in range(1, max_len + 1):
        for word in itertools.product(names, repeat=length):
            m = np.eye(gens[names[0]].shape[0], dtype=complex)
            for g in word:
                m = gens[g] @ m
            if all(maps_rays(m, src, dst) for src, dst in cycles):
                return "".join(word), m
    raise RuntimeError("no cycling word found — extend the alphabet or length")


def build_cycler() -> tuple[str, np.ndarray]:
    """U = C ⊗ V cycling the d=6 triple {Z2⊗Z3, X2⊗Q0, Y2⊗Q1} basis-wise."""
    z2 = np.eye(2, dtype=complex)
    x2 = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2)
    y2 = np.array([[1, 1], [1j, -1j]], dtype=complex) / math.sqrt(2)
    h = x2.copy()                                # Hadamard
    s = np.diag([1.0, 1j]).astype(complex)      # phase gate
    word_c, c = _word_search({"H": h, "S": s},
                             [(z2, x2), (x2, y2), (y2, z2)], max_len=6)

    w3 = cmath.exp(2j * math.pi / 3)
    f3 = np.array([[w3 ** (j * m) for m in range(3)] for j in range(3)],
                  dtype=complex) / math.sqrt(3)  # Q0 basis matrix = DFT3
    d3 = np.diag([w3 ** (j * j) for j in range(3)]).astype(complex)
    z3 = np.eye(3, dtype=complex)
    q0, q1 = f3, d3 @ f3                          # Q_a = D^a F
    word_v, v = _word_search({"F": f3, "D": d3, "f": f3.conj().T, "d": d3.conj().T},
                             [(z3, q0), (q0, q1), (q1, z3)], max_len=5)

    u = np.kron(c, v)
    for i in range(3):
        assert maps_rays(u, CHAINS[6][i], CHAINS[6][(i + 1) % 3])
    return f"C=({word_c})⊗V=({word_v})", u


def projective_order(u: np.ndarray, max_n: int = 144) -> int:
    """Smallest n ≥ 1 with u^n proportional to the identity."""
    d = u.shape[0]
    m = u.copy()
    for n in range(1, max_n + 1):
        if abs(abs(np.trace(m)) - d) < 1e-9:
            return n
        m = u @ m
    return -1


def matrix_structure(m: np.ndarray, tol: float = 1e-9) -> str:
    d = m.shape[0]
    if abs(abs(np.trace(m)) - d) < tol:
        return "scalar"
    if np.allclose(np.abs(m) * (1 - np.eye(d)), 0, atol=tol):
        return "diagonal (non-scalar)"
    a = np.abs(m)
    if (np.allclose(np.sort(a, axis=0)[-1], 1, atol=tol)
            and np.allclose(a.sum(axis=0), 1, atol=tol)):
        return "monomial (permutation × phases)"
    return "generic unitary"


# ---------------------------------------------------------------------------
# Newton polish of the stationarity equation R(Q_v)v = μv
# ---------------------------------------------------------------------------

def _g(room: Room, x: np.ndarray, v_ref: np.ndarray) -> np.ndarray:
    """Real residual: stationarity + unit norm + phase gauge (14 equations)."""
    d = room.d
    v = x[:d] + 1j * x[d:]
    qm = np.outer(v, v.conj()) - np.eye(d) * (np.vdot(v, v).real / d)
    m = room.residual_apply(qm)
    mv = m @ v
    mu = np.vdot(v, mv).real / np.vdot(v, v).real
    res = mv - mu * v
    return np.concatenate([res.real, res.imag,
                           [np.vdot(v, v).real - 1.0, np.vdot(v_ref, v).imag]])


def newton_polish(room: Room, v0: np.ndarray, iters: int = 12) -> tuple[np.ndarray, float]:
    """Quasi-Newton (finite-difference Jacobian, least-squares step) on the
    stationarity system; drives the residual to ~1e-13 so the maximizer's
    COORDINATES — not just its value — are trustworthy to ~1e-12."""
    d = room.d
    v0 = v0 / np.linalg.norm(v0)
    v0 = v0 * np.exp(-1j * np.angle(v0[np.argmax(np.abs(v0))]))  # gauge fix
    x = np.concatenate([v0.real, v0.imag])
    v_ref = v0.copy()
    eps = 1e-7
    for _ in range(iters):
        g0 = _g(room, x, v_ref)
        if np.linalg.norm(g0) < 1e-14:
            break
        jac = np.empty((g0.size, x.size))
        for k in range(x.size):
            dx = np.zeros_like(x)
            dx[k] = eps
            jac[:, k] = (_g(room, x + dx, v_ref) - _g(room, x - dx, v_ref)) / (2 * eps)
        step, *_ = np.linalg.lstsq(jac, -g0, rcond=None)
        x = x + step
    v = x[:d] + 1j * x[d:]
    v /= np.linalg.norm(v)
    return v, float(np.linalg.norm(_g(room, np.concatenate([v.real, v.imag]), v_ref)))


# ---------------------------------------------------------------------------
# Eigenspace and orbit diagnostics
# ---------------------------------------------------------------------------

def eigenspace_maxima(room: Room, u: np.ndarray, restarts: int = 96) -> list[dict]:
    """Projected fixed-point ascent inside each eigenspace of u (no phase
    normalization of u — eigenvalues reported as found)."""
    vals, vecs = np.linalg.eig(u)
    # cluster eigenvalues
    out = []
    used = np.zeros(len(vals), dtype=bool)
    for i in range(len(vals)):
        if used[i]:
            continue
        cluster = np.abs(vals - vals[i]) < 1e-8
        used |= cluster
        basis, _ = np.linalg.qr(vecs[:, cluster])
        proj = basis @ basis.conj().T
        best = -1.0
        for _ in range(restarts):
            v = proj @ (RNG.standard_normal(room.d) + 1j * RNG.standard_normal(room.d))
            if np.linalg.norm(v) < 1e-9:
                continue
            v /= np.linalg.norm(v)
            for _ in range(400):
                qm = np.outer(v, v.conj()) - np.eye(room.d) / room.d
                w = proj @ (room.residual_apply(qm) @ v)
                nw = np.linalg.norm(w)
                if nw < 1e-14:
                    break
                v = w / nw
            best = max(best, room.feasibility(v))
        out.append({
            "eigenvalue": [round(vals[i].real, 9), round(vals[i].imag, 9)],
            "dim": int(np.sum(cluster)),
            "max_f_in_eigenspace": round(best, 12),
            "attains_wall": bool(abs(best - W_WALL) < 1e-9),
        })
    return sorted(out, key=lambda r: -r["max_f_in_eigenspace"])


def overlap_profile(v: np.ndarray, bases: list[np.ndarray]) -> np.ndarray:
    return np.stack([np.sort(np.abs(b.conj().T @ v) ** 2) for b in bases])


# ---------------------------------------------------------------------------
# Main study
# ---------------------------------------------------------------------------

def main() -> int:
    word, u = build_cycler()
    u3 = np.linalg.matrix_power(u, 3)
    order = projective_order(u)
    print(f"cycler {word}")
    print(f"U³ structure: {matrix_structure(u3)} · projective order of U: {order}")

    room = Room(6, CHAINS[6], "d=6 known triple")

    # --- maximizer: best of many ascents, then Newton polish -------------
    best_v, best_f = None, -1.0
    for _ in range(96):
        v0 = RNG.standard_normal(6) + 1j * RNG.standard_normal(6)
        v, val = room.ascend(v0, iters=600, tol=1e-15)
        if val > best_f:
            best_v, best_f = v, val
    v_star, resid = newton_polish(room, best_v)
    f_star = room.feasibility(v_star)
    print(f"\nascent max f = {best_f:.15f}")
    print(f"Newton-polished f = {f_star:.15f} · stationarity residual {resid:.2e}")
    print(f"wall closed form  = {W_WALL:.15f} · |Δ| = {abs(f_star - W_WALL):.2e}")

    # --- symmetry invariance + orbit vs eigenvector ----------------------
    uv = u @ v_star
    u2v = u @ uv
    f_inv = [room.feasibility(w) for w in (uv, u2v)]
    align = abs(np.vdot(v_star, uv))          # 1 ⟺ eigenvector up to phase
    gram = np.array([[np.vdot(a, b) for b in (v_star, uv, u2v)]
                     for a in (v_star, uv, u2v)])
    orbit_rank = int(np.linalg.matrix_rank(gram, tol=1e-9))
    print(f"\nf(Uv*), f(U²v*) = {f_inv[0]:.15f}, {f_inv[1]:.15f}  (invariance check)")
    print(f"|<v*, Uv*>| = {align:.12f}  → {'EIGENVECTOR' if align > 1 - 1e-9 else 'genuine orbit'}")
    print(f"orbit Gram rank = {orbit_rank}")

    eig = eigenspace_maxima(room, u)
    print("\neigenspace-restricted maxima (honest, no normalization):")
    for r in eig:
        lam = complex(r["eigenvalue"][0], r["eigenvalue"][1])
        print(f"  λ={lam:+.6f} dim {r['dim']}: max f = {r['max_f_in_eigenspace']:.12f}"
              f"{'  ← WALL' if r['attains_wall'] else ''}")
    collapse_falsified = not any(r["attains_wall"] for r in eig)

    # --- the extremal cubic ----------------------------------------------
    prof = overlap_profile(v_star, CHAINS[6])
    democratic_spread = float(np.max(np.abs(prof - prof.mean(axis=0))))
    pairs = prof.mean(axis=0)                  # sorted (c,c,b,b,a,a)-ish
    pair_gap = float(max(abs(pairs[2 * i] - pairs[2 * i + 1]) for i in range(3)))
    abc = np.array([(pairs[2 * i] + pairs[2 * i + 1]) / 2 for i in range(3)])
    e1 = float(abc.sum())
    e2 = float(abc[0] * abc[1] + abc[0] * abc[2] + abc[1] * abc[2])
    e3 = float(abc.prod())
    print(f"\ndemocratic spread across bases: {democratic_spread:.2e} · pair gap {pair_gap:.2e}")
    print(f"profile (a,b,c) = {abc[2]:.13f}, {abc[1]:.13f}, {abc[0]:.13f}")
    print(f"e1 = {e1:.15f} (exact 1/2 ⟺ normalization)")

    # e2 is FORCED by W and e1 through the Lemma-1 identity:
    #   f = 1 − 3·[2·Σ(t−1/6)²]/(5/6)  with Σ over {a,b,c}
    #   Σ t² = e1² − 2e2  ⟹  e2 = (36 + √6)/480
    e2_forced = Q6(Fraction(36, 480), Fraction(1, 480))
    print(f"e2 = {e2:.15f} vs forced (36+√6)/480 = {float(e2_forced):.15f}"
          f" · |Δ| = {abs(e2 - float(e2_forced)):.2e}")

    fit3 = fit_q6(e3)
    if fit3 is None:
        print(f"e3 = {e3:.15f} — NO small Q(√6) fit (report raw)")
        e3_exact = None
    else:
        e3_exact, err3 = fit3
        print(f"e3 = {e3:.15f} ≟ {e3_exact} = {float(e3_exact):.15f} · |Δ| = {err3:.2e}")

    # cubic reproduction check
    cubic_roots = None
    if e3_exact is not None:
        coeffs = [1.0, -0.5, float(e2_forced), -float(e3_exact)]
        roots = np.sort(np.roots(coeffs).real)
        cubic_roots = [float(r) for r in roots]
        cubic_err = float(np.max(np.abs(roots - np.sort(abc))))
        print(f"cubic t³ − t²/2 + e2·t − e3 roots: {roots}")
        print(f"max |root − measured| = {cubic_err:.2e}")
    else:
        cubic_err = None

    # exploratory: exact-witness hints (gauge-fixed magnitudes over Q(√6))
    g = v_star * np.exp(-1j * np.angle(v_star[np.argmax(np.abs(v_star))]))
    mag_fits = []
    for k in range(6):
        fk = fit_q6(float(abs(g[k]) ** 2), max_r=600, max_q=60, tol=5e-11)
        mag_fits.append(None if fk is None
                        else {"k": k, "fit": repr(fk[0]), "err": fk[1]})
    print("\n|v*_k|² Q(√6) fits (exploratory):")
    for k, mf in enumerate(mag_fits):
        print(f"  k={k}: " + ("no small fit" if mf is None
                              else f"{mf['fit']} (err {mf['err']:.1e})"))

    result = {
        "schema": "invariant_systems.mub6_projector_polytope_symmetry_orbit.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "cycler_word": word,
        "u_cubed_structure": matrix_structure(u3),
        "u_projective_order": order,
        "newton_polish": {"stationarity_residual": resid,
                          "f_star": f_star,
                          "wall_closed_form": W_WALL,
                          "abs_gap_to_closed_form": abs(f_star - W_WALL)},
        "symmetry": {
            "f_invariance_max_error": float(max(abs(x - f_star) for x in f_inv)),
            "maximizer_alignment_with_orbit": float(align),
            "maximizer_is_u_eigenvector": bool(align > 1 - 1e-9),
            "orbit_gram_rank": orbit_rank,
            "eigenspace_maxima": eig,
            "eigenspace_collapse_hypothesis": ("FALSIFIED — no eigenspace attains the wall"
                                               if collapse_falsified else
                                               "supported — some eigenspace attains the wall"),
        },
        "extremal_cubic": {
            "democratic_spread": democratic_spread,
            "pair_gap": pair_gap,
            "profile_abc": [float(x) for x in np.sort(abc)],
            "e1": e1, "e1_exact": "1/2 (normalization)",
            "e2": e2, "e2_forced_by_wall": "(36 + sqrt(6))/480",
            "e2_abs_gap": abs(e2 - float(e2_forced)),
            "e3": e3,
            "e3_fit_q_sqrt6": None if e3_exact is None else repr(e3_exact),
            "e3_fit_error": None if fit3 is None else fit3[1],
            "cubic_roots": cubic_roots,
            "cubic_root_max_error": cubic_err,
        },
        "witness_hints_mag2_fits": mag_fits,
        "non_claims": [
            "newton_polish_certifies_a_stationary_point_not_global_optimality",
            "q_sqrt6_fits_are_high_precision_numerics_not_algebraic_proofs",
        ],
    }
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"\nevidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
