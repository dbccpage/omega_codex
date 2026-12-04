#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Invariant Systems
"""Projector-polytope invariants: MUBs as orthogonal regular simplices.

The geometric reframing of the MUB problem: for a unit vector v in C^d, the
centered projector Q_v = vv* - I/d lives in Herm0(d) (real dimension d^2-1),
and <Q_v, Q_w> = |<v,w>|^2 - 1/d. One orthonormal basis becomes a regular
(d-1)-simplex (mutual inner product -1/d); two mutually unbiased bases become
ORTHOGONAL simplices. A complete MUB set is d+1 mutually orthogonal regular
(d-1)-simplices tiling Herm0(d) exactly — the "higher Platonic object".

This module computes, for each dimension and each prefix of a known MUB chain:

  - the Gram spectrum of the Q-configuration (simplex law check),
  - span and residual dimensions inside Herm0(d),
  - the FOURTH-SIMPLEX FEASIBILITY: how completely a rank-one centered
    projector can live inside the residual subspace,
        feasibility(v) = ||P_res Q_v||^2 / ||Q_v||^2  in [0, 1],
    maximized by projected power ascent with random restarts. For
    completable dimensions the next known basis attains 1.0 exactly; at
    d = 6, k = 3 the measured maximum falls visibly short — the wall.

Game seed role (PROOF_WORLD_GAME_SEED.md, open_frontier_world): each (d, k)
cell is a room; feasibility 1.0 is an open door, anything less is a wall
whose height is the defect. Numerical exploration, honestly labeled: the
sampled maximum is a LOWER bound on feasibility; walls are evidence, not
theorems (certificates are the Lean/interval lanes' job).
"""
from __future__ import annotations

import cmath
import itertools
import json
import math
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence"
                 / "projector-polytope-invariants-2026-06-11.json")

RNG = np.random.default_rng(20260611)  # frozen seed — replayable evidence


# ---------------------------------------------------------------------------
# Known MUB chains
# ---------------------------------------------------------------------------

def _standard(d: int) -> np.ndarray:
    return np.eye(d, dtype=complex)


def _odd_prime_chain(p: int) -> list[np.ndarray]:
    """The classical complete chain for odd prime p: standard basis plus the
    p quadratic-phase bases (F_a)_{j,m} = w^(a*j^2 + m*j)/sqrt(p)."""
    w = cmath.exp(2j * math.pi / p)
    chain = [_standard(p)]
    for a in range(p):
        basis = np.empty((p, p), dtype=complex)
        for m in range(p):
            for j in range(p):
                basis[j, m] = w ** ((a * j * j + m * j) % p) / math.sqrt(p)
        chain.append(basis)
    return chain


def _qubit_chain() -> list[np.ndarray]:
    """d=2: Z, X, Y eigenbases — the complete 3-chain."""
    z = _standard(2)
    x = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2)
    y = np.array([[1, 1], [1j, -1j]], dtype=complex) / math.sqrt(2)
    return [z, x, y]


def _d6_known_triple() -> list[np.ndarray]:
    """The canonical maximal product triple {Z2⊗Z3, X2⊗Q0, Y2⊗Q1} — the
    optimal-triplet family of the covering lemma (Layer 1)."""
    z2, x2, y2 = _qubit_chain()
    qutrit = _odd_prime_chain(3)          # [Z3, Q0, Q1, Q2]
    z3, q0, q1 = qutrit[0], qutrit[1], qutrit[2]
    return [np.kron(z2, z3), np.kron(x2, q0), np.kron(y2, q1)]


def _gf9_chain() -> list[np.ndarray]:
    """Complete Wootters–Fields chain for GF(9) (odd characteristic):
    GF(9) = F3[α]/(α²+1); bases indexed by a ∈ GF(9), columns by m ∈ GF(9),
    components over j ∈ GF(9): ω₃^tr(a·j² + m·j) / 3, plus the standard
    basis — 10 mutually unbiased bases of C⁹."""
    elements = [(x, y) for x in range(3) for y in range(3)]  # x + y·α
    index = {e: i for i, e in enumerate(elements)}

    def add(p: tuple[int, int], q: tuple[int, int]) -> tuple[int, int]:
        return ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)

    def mul(p: tuple[int, int], q: tuple[int, int]) -> tuple[int, int]:
        # (a+bα)(c+dα) = ac + (ad+bc)α + bd·α², α² = −1
        a, b = p
        c, d = q
        return ((a * c - b * d) % 3, (a * d + b * c) % 3)

    def trace(p: tuple[int, int]) -> int:
        # tr(x) = x + x³ ∈ F₃
        x3 = mul(mul(p, p), p)
        return add(p, x3)[0]  # the α-component of x+x³ vanishes

    w = cmath.exp(2j * math.pi / 3)
    chain = [_standard(9)]
    for a in elements:
        basis = np.empty((9, 9), dtype=complex)
        for m in elements:
            for j in elements:
                phase = trace(add(mul(a, mul(j, j)), mul(m, j)))
                basis[index[j], index[m]] = w ** phase / 3.0
        chain.append(basis)
    return chain


def _gf4_chain() -> list[np.ndarray]:
    """Complete 5-MUB chain of C⁴ from the five commuting two-qubit Pauli
    classes (the characteristic-2 / Galois-ring case): each class's joint
    eigenbasis is one MUB; classes C4, C5 yield ENTANGLED bases. The chain
    is verified (unitarity + pairwise MU) before any scan uses it."""
    ident = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    p = {"I": ident, "X": sx, "Y": sy, "Z": sz}

    def pauli(two: str) -> np.ndarray:
        return np.kron(p[two[0]], p[two[1]])

    classes = [("ZI", "IZ"), ("XI", "IX"), ("YI", "IY"),
               ("XY", "YZ"), ("YX", "ZY")]
    chain = []
    for a, b in classes:
        # commuting pair with non-degenerate combined spectrum ±1±2
        _, vecs = np.linalg.eigh(pauli(a) + 2.0 * pauli(b))
        chain.append(vecs)
    return chain


def _gf8_chain() -> list[np.ndarray]:
    """Complete 9-MUB chain of C⁸ from the GF(8) symplectic spread on three
    qubits (characteristic 2): in a SELF-DUAL basis {β_i} of GF(8) over F₂
    (tr(β_iβ_j) = δ_ij, found by search below), the Pauli classes

        C_a = { X(coords(x)) Z(coords(a·x)) : x ∈ GF(8)^* },  a ∈ GF(8),

    plus the pure-Z class are 9 maximal commuting classes partitioning the
    63 nontrivial Paulis: commutation of W(x, ax) and W(y, ay) reduces to
    tr(x·ay) + tr(y·ax) = tr(2axy) = 0 — the self-dual basis makes the
    symplectic form equal the trace form.  Each class's joint eigenbasis is
    one MUB.  The chain is verified (unitarity + pairwise MU) before use."""
    def gf_mul(x: int, y: int) -> int:
        r = 0
        for bit in range(3):
            if (y >> bit) & 1:
                r ^= x << bit
        for deg in (5, 4, 3):
            if (r >> deg) & 1:
                r ^= 0b1011 << (deg - 3)      # t³ = t + 1
        return r & 7

    def gf_trace(x: int) -> int:
        x2 = gf_mul(x, x)
        x4 = gf_mul(x2, x2)
        return (x ^ x2 ^ x4) & 1              # tr(x) = x + x² + x⁴ ∈ F₂

    self_dual = None
    for cand in itertools.combinations(range(1, 8), 3):
        if all(gf_trace(gf_mul(cand[i], cand[j])) == (1 if i == j else 0)
               for i in range(3) for j in range(3)):
            self_dual = cand
            break
    assert self_dual is not None, "GF(8) self-dual basis not found"

    def coords(x: int) -> tuple[int, ...]:
        return tuple(gf_trace(gf_mul(x, b)) for b in self_dual)

    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)

    def pauli(xbits, zbits) -> np.ndarray:
        m = np.eye(1, dtype=complex)
        for xb, zb in zip(xbits, zbits):
            f = np.eye(2, dtype=complex)
            if xb:
                f = f @ sx
            if zb:
                f = f @ sz
            m = np.kron(m, f)
        return m

    def class_eigenbasis(ops: list[np.ndarray]) -> np.ndarray:
        # commuting normal family — common eigenbasis by SEQUENTIAL eigenspace
        # refinement (collision-free: each W has eigenvalues in {±1, ±i}, so a
        # single generic combination can be degenerate; splitting block by
        # block cannot mix distinct joint eigenvectors)
        blocks = [np.eye(8, dtype=complex)]
        for op in ops:
            new_blocks = []
            for blk in blocks:
                if blk.shape[1] == 1:
                    new_blocks.append(blk)
                    continue
                sub = blk.conj().T @ op @ blk
                vals, vecs = np.linalg.eig(sub)
                order = np.argsort(np.angle(np.round(vals, 9)))
                vals, vecs = vals[order], vecs[:, order]
                start = 0
                for i in range(1, len(vals) + 1):
                    if i == len(vals) or abs(vals[i] - vals[start]) > 1e-6:
                        q, _ = np.linalg.qr(vecs[:, start:i])
                        new_blocks.append(blk @ q)
                        start = i
            blocks = new_blocks
        basis = np.hstack(blocks)
        assert basis.shape == (8, 8)
        # guard: every column is a joint eigenvector of every class operator
        for op in ops:
            for col in range(8):
                v = basis[:, col]
                w = op @ v
                lam = np.vdot(v, w)
                assert np.allclose(w, lam * v, atol=1e-9), "not a joint eigenvector"
        return basis

    chain = [_standard(8)]                     # pure-Z class: standard basis
    for a in range(8):
        ops = [pauli(coords(x), coords(gf_mul(a, x))) for x in range(1, 8)]
        for i in range(len(ops)):              # the spread property, guarded
            for j in range(i + 1, len(ops)):
                assert np.allclose(ops[i] @ ops[j], ops[j] @ ops[i], atol=1e-12)
        chain.append(class_eigenbasis(ops))
    return chain


def _gf16_mul(x: int, y: int) -> int:
    """GF(16) = F₂[t]/(t⁴+t+1) carry-less multiply on 4-bit ints (bit i = tⁱ)."""
    r = 0
    for bit in range(4):
        if (y >> bit) & 1:
            r ^= x << bit
    for deg in (6, 5, 4):
        if (r >> deg) & 1:
            r ^= 0b10011 << (deg - 4)         # t⁴ = t + 1
    return r & 15


def _gf16_trace(x: int) -> int:
    x2 = _gf16_mul(x, x)
    x4 = _gf16_mul(x2, x2)
    x8 = _gf16_mul(x4, x4)
    return (x ^ x2 ^ x4 ^ x8) & 1             # tr(x) = x + x² + x⁴ + x⁸ ∈ F₂


def _gf16_dual_basis() -> tuple[tuple[int, ...], tuple[int, ...]]:
    """B = polynomial basis {1, t, t², t³} of GF(16) and its trace-DUAL B*
    (tr(bᵢ b*ⱼ) = δᵢⱼ), solved from the four 4×4 F₂ linear systems
    tr(bᵢ·y) = δᵢⱼ by exhausting the 16 field elements (the trace form is
    nondegenerate, so each system has a unique solution — asserted).

    HONEST CORRECTION (caught by the guard below): the move brief cited
    'Seroussi–Lempel: self-dual bases of GF(2ⁿ)/F₂ exist iff n odd or
    n ≡ 2 mod 4; n=4 excluded' — that iff is the Lempel–Weinberger criterion
    for self-dual NORMAL bases. Seroussi–Lempel 1980 gives plain self-dual
    bases of GF(qᵐ)/GF(q) iff q is even or q, m both odd: for q = 2 they
    exist at EVERY n, and exhaustion finds exactly two unordered 4-sets at
    n = 4 — {t³, t³+t+1, t³+t²+1, t³+t²+t+1} and {t³+1, t³+t, t³+t²,
    t³+t²+t} — neither closed under Frobenius (so not normal, consistent
    with Lempel–Weinberger). The dual-basis split below is therefore not
    forced at d = 16, but it is the GENERAL characteristic-2 construction
    (works for ANY basis) and is what this round exercises."""
    sd = [c for c in itertools.combinations(range(1, 16), 4)
          if all(_gf16_trace(_gf16_mul(c[i], c[j])) == (1 if i == j else 0)
                 for i in range(4) for j in range(4))]
    assert len(sd) == 2, f"expected exactly 2 self-dual 4-sets, got {len(sd)}"
    for c in sd:                              # none is normal (Frobenius-closed)
        assert any(_gf16_mul(e, e) not in c for e in c)
    basis = (1, 2, 4, 8)                      # 1, t, t², t³ — NOT self-dual
    dual = []
    for j in range(4):
        hits = [y for y in range(16)
                if all(_gf16_trace(_gf16_mul(basis[i], y)) == (1 if i == j else 0)
                       for i in range(4))]
        assert len(hits) == 1, f"trace-dual element {j} not unique"
        dual.append(hits[0])
    for i in range(4):                        # full duality re-check, exact
        for j in range(4):
            assert _gf16_trace(_gf16_mul(basis[i], dual[j])) == (1 if i == j else 0)
    return basis, tuple(dual)


def _gf16_chain() -> list[np.ndarray]:
    """Complete 17-MUB chain of C¹⁶ from the GF(16) symplectic spread on four
    qubits — the GENERAL characteristic-2 construction with DUAL-basis
    bookkeeping (exercised here deliberately; self-dual bases of GF(16)/F₂
    DO exist — see the honest correction in _gf16_dual_basis — but the dual
    split works for ANY basis). Writing X-coordinates in B and Z-coordinates
    in the trace-dual B* makes the binary symplectic form equal the trace form:

      coords_B(x)·coords_B*(z') + coords_B*(z)·coords_B(x') = tr(xz') + tr(zx'),

    so each spread class C_a = {(x, a·x) : x ∈ GF(16)^*} is isotropic EXACTLY
    (tr(x·ax') + tr(ax·x') = 2·tr(axx') = 0) and, with the pure-Z class
    {(0, z)} (joint eigenbasis: the standard basis — the class whose
    coordinates live in B*), the 17 classes partition the 255 nontrivial
    four-qubit Paulis. Commutation is verified per class by the INTEGER
    symplectic check (exact, no floats); each joint eigenbasis is built by
    the sequential eigenspace refinement of _gf8_chain and guarded column by
    column; verify_chain(16, ·) re-checks unitarity + pairwise MU."""
    basis_b, basis_dual = _gf16_dual_basis()
    # x = Σ cᵢbᵢ ⇒ cᵢ = tr(x·b*ᵢ);  z = Σ dᵢb*ᵢ ⇒ dᵢ = tr(z·bᵢ)
    cb = {x: tuple(_gf16_trace(_gf16_mul(x, bd)) for bd in basis_dual)
          for x in range(16)}
    cd = {z: tuple(_gf16_trace(_gf16_mul(z, b)) for b in basis_b)
          for z in range(16)}

    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)

    def pauli(xbits, zbits) -> np.ndarray:
        m = np.eye(1, dtype=complex)
        for xb, zb in zip(xbits, zbits):
            f = np.eye(2, dtype=complex)
            if xb:
                f = f @ sx
            if zb:
                f = f @ sz
            m = np.kron(m, f)
        return m

    def class_eigenbasis(ops: list[np.ndarray]) -> np.ndarray:
        # commuting family of Pauli words, each W² = ±I, so W (or iW) is
        # HERMITIAN — sequential eigenspace refinement using eigh with exact
        # ±1 sign splits. (The _gf8_chain angle-sort pattern is unsafe here:
        # a −1 eigenvalue computed as −1 ± εi lands at angle ±π, and the
        # wraparound can shear one true eigenspace into two blocks that are
        # NOT operator-invariant — the joint-eigenvector guard caught exactly
        # this at d=16 before this eigh rewrite.)
        blocks = [np.eye(16, dtype=complex)]
        for op in ops:
            herm = op if np.allclose(op, op.conj().T, atol=1e-12) else 1j * op
            assert np.allclose(herm, herm.conj().T, atol=1e-12), "W² ≠ ±I?"
            new_blocks = []
            for blk in blocks:
                if blk.shape[1] == 1:
                    new_blocks.append(blk)
                    continue
                sub = blk.conj().T @ herm @ blk
                vals, vecs = np.linalg.eigh(sub)
                # blocks are intersections of true eigenspaces of commuting
                # ops, hence invariant: the compression must have eigenvalues
                # exactly ±1 — a sliver here means a non-invariant block
                assert np.all(np.abs(np.abs(vals) - 1.0) < 1e-9), "non-invariant block"
                for sign in (-1.0, 1.0):
                    sel = vecs[:, np.abs(vals - sign) < 0.5]
                    if sel.shape[1]:
                        new_blocks.append(blk @ sel)
            blocks = new_blocks
        basis = np.hstack(blocks)
        assert basis.shape == (16, 16)
        # guard: every column is a joint eigenvector of every class operator
        for op in ops:
            for col in range(16):
                v = basis[:, col]
                w = op @ v
                lam = np.vdot(v, w)
                assert np.allclose(w, lam * v, atol=1e-9), "not a joint eigenvector"
        return basis

    chain = [_standard(16)]                   # pure-Z class: standard basis
    for a in range(16):
        pairs = [(x, _gf16_mul(a, x)) for x in range(1, 16)]
        for x1, z1 in pairs:                  # exact integer symplectic check
            for x2, z2 in pairs:
                s = (sum(p * q for p, q in zip(cb[x1], cd[z2]))
                     + sum(p * q for p, q in zip(cd[z1], cb[x2]))) % 2
                assert s == 0, f"class a={a} not isotropic at ({x1},{x2})"
        chain.append(class_eigenbasis([pauli(cb[x], cd[z]) for x, z in pairs]))
    return chain


def _composite_product_triple(qd: list[np.ndarray], rd: list[np.ndarray]) -> list[np.ndarray]:
    """Componentwise tensor of two MUB chains is a MUB chain of the product
    dimension; the count is the min of the factors — 3 for any 2×odd case."""
    return [np.kron(qd[i], rd[i]) for i in range(min(3, len(qd), len(rd)))]


CHAINS: dict[int, list[np.ndarray]] = {
    2: _qubit_chain(),
    3: _odd_prime_chain(3),
    4: _gf4_chain(),
    5: _odd_prime_chain(5),
    7: _odd_prime_chain(7),
    8: _gf8_chain(),
    9: _gf9_chain(),
    6: _d6_known_triple(),
    10: _composite_product_triple(_qubit_chain(), _odd_prime_chain(5)),
    # d=12 as the ALIGNED 4x3 product: min(5, 4) = 4 known product bases —
    # the k=4 room is fresh territory beyond the earlier (2x2)x3 triple.
    12: [np.kron(_gf4_chain()[i], _odd_prime_chain(3)[i]) for i in range(4)],
    # d=16: fourth prime power — general symplectic spread with the dual-basis
    # split (X-coords in B, Z-coords in the trace-dual B*). NOTE: self-dual
    # bases of GF(16)/F2 exist (2 of them, neither normal) — see the honest
    # correction in _gf16_dual_basis; the dual split is the general route.
    16: _gf16_chain(),
}


# ---------------------------------------------------------------------------
# Herm0 embedding and invariants
# ---------------------------------------------------------------------------

def centered_projector(v: np.ndarray) -> np.ndarray:
    d = v.shape[0]
    return np.outer(v, v.conj()) - np.eye(d) / d


def herm_to_real(m: np.ndarray) -> np.ndarray:
    """Flatten a Hermitian matrix to a real vector preserving the HS inner
    product: diagonal as-is, off-diagonal (i<j) as sqrt(2)*(Re, Im)."""
    d = m.shape[0]
    parts = [m.diagonal().real]
    upper = m[np.triu_indices(d, k=1)]
    parts.append(math.sqrt(2.0) * upper.real)
    parts.append(math.sqrt(2.0) * upper.imag)
    return np.concatenate(parts)


def configuration_vectors(bases: list[np.ndarray]) -> np.ndarray:
    rows = [herm_to_real(centered_projector(basis[:, k]))
            for basis in bases for k in range(basis.shape[0])]
    return np.array(rows)


def gram_spectrum(config: np.ndarray) -> list[float]:
    gram = config @ config.T
    return [round(x, 10) for x in np.linalg.eigvalsh(gram)]


def residual_projector(config: np.ndarray, ambient_dim: int) -> np.ndarray:
    """Orthogonal projector onto the complement of the configuration span,
    restricted to the traceless subspace (the identity direction is excluded
    by construction since every Q_v is traceless)."""
    # Orthonormalize the span via SVD; numerical rank by tolerance.
    _, s, vt = np.linalg.svd(config, full_matrices=False)
    rank = int(np.sum(s > 1e-9))
    span = vt[:rank]
    return np.eye(config.shape[1]) - span.T @ span, rank


def feasibility(v: np.ndarray, p_res: np.ndarray) -> float:
    q = herm_to_real(centered_projector(v / np.linalg.norm(v)))
    qn2 = float(q @ q)
    proj = p_res @ q
    return float(proj @ proj) / qn2


def max_feasibility(d: int, p_res: np.ndarray, *, restarts: int = 24,
                    steps: int = 400, step_size: float = 0.15) -> float:
    """Sampled LOWER bound on max_v feasibility(v): projected ascent over
    unit vectors in C^d with random restarts (frozen RNG)."""
    best = 0.0
    for _ in range(restarts):
        v = RNG.standard_normal(d) + 1j * RNG.standard_normal(d)
        v /= np.linalg.norm(v)
        current = feasibility(v, p_res)
        for _ in range(steps):
            # numerical gradient ascent in the real parameterization
            grad = np.zeros(d, dtype=complex)
            eps = 1e-6
            for i in range(d):
                for delta in (eps, 1j * eps):
                    vp = v + delta * np.eye(d, dtype=complex)[i]
                    grad[i] += (feasibility(vp, p_res) - current) * (
                        1.0 if delta == eps else 1j) / eps
            if np.linalg.norm(grad) < 1e-10:
                break
            v = v + step_size * grad
            v /= np.linalg.norm(v)
            new = feasibility(v, p_res)
            if new < current - 1e-12:
                break
            current = new
        best = max(best, current)
    return best


# ---------------------------------------------------------------------------
# The scan
# ---------------------------------------------------------------------------

def verify_chain(d: int, chain: list[np.ndarray], tol: float = 1e-9) -> None:
    """Construction self-check: every basis unitary, every pair mutually
    unbiased. A failed construction must crash the scan, not pollute the map."""
    for i, basis in enumerate(chain):
        if not np.allclose(basis.conj().T @ basis, np.eye(d), atol=tol):
            raise AssertionError(f"d={d}: basis {i} is not unitary")
    target = 1.0 / d
    for i in range(len(chain)):
        for j in range(i + 1, len(chain)):
            overlaps = np.abs(chain[i].conj().T @ chain[j]) ** 2
            if not np.allclose(overlaps, target, atol=1e-8):
                raise AssertionError(f"d={d}: bases {i},{j} are not mutually unbiased")


def scan() -> dict:
    for d, chain in CHAINS.items():
        verify_chain(d, chain)
    rooms = []
    for d, chain in sorted(CHAINS.items()):
        ambient = d * d - 1
        for k in range(1, len(chain) + 1):
            config = configuration_vectors(chain[:k])
            p_res, rank = residual_projector(config, ambient)
            residual_dim = ambient - rank
            spectrum = gram_spectrum(config)
            # next known basis attains feasibility 1 when the chain continues
            attained = None
            if k < len(chain):
                attained = round(max(
                    feasibility(chain[k][:, col], p_res) for col in range(d)), 10)
            sampled = round(max_feasibility(d, p_res), 6) if residual_dim > 0 else 0.0
            rooms.append({
                "d": d, "k": k,
                "vectors": int(config.shape[0]),
                "span_dim": rank,
                "expected_span_dim": k * (d - 1),
                "residual_dim": residual_dim,
                "gram_spectrum_extremes": [spectrum[0], spectrum[-1]],
                "next_known_basis_feasibility": attained,
                "sampled_max_feasibility": sampled,
                # Door verdict: the next KNOWN basis is authoritative when the
                # chain continues (it attains 1.0 exactly); the sampled ascent
                # (tolerance 1e-4, calibrated on every prime room) decides
                # otherwise. A sampled miss below a known-open door is recorded
                # honestly — the d=12 k=3 room taught us the true-max basin can
                # be tiny in a high-dimensional residual.
                "door": (
                    "complete (residual 0 — exact tiling)" if residual_dim == 0
                    else ("open" if (attained is not None and attained > 1 - 1e-9)
                          or sampled > 1 - 1e-4 else
                          f"wall (defect {round(1 - sampled, 6)})")
                ) + ("" if residual_dim == 0 or sampled > 1 - 1e-4
                     or attained is None or attained <= 1 - 1e-9
                     else " — sampled ascent missed; next-known attains 1.0"),
            })
    return {
        "schema": "invariant_systems.mub6_projector_polytope_invariants.v1",
        "created_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "law": "Q_v = vv* - I/d; <Q_v,Q_w> = |<v,w>|^2 - 1/d; one basis = regular (d-1)-simplex; MU bases = orthogonal simplices; complete set tiles Herm0(d)",
        "method": "frozen-seed projected ascent (24 restarts x 400 steps); sampled_max_feasibility is a LOWER bound; walls are numerical evidence not theorems",
        "rooms": rooms,
        "non_claims": [
            "sampled_feasibility_walls_are_evidence_not_certificates",
            "certificate_lanes_are_lean_and_interval_arithmetic_not_this_module",
        ],
    }


def main() -> int:
    result = scan()
    EVIDENCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    EVIDENCE_PATH.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    for room in result["rooms"]:
        attained = room["next_known_basis_feasibility"]
        print(f"d={room['d']} k={room['k']}: span {room['span_dim']}"
              f"/{room['expected_span_dim']} residual {room['residual_dim']:>2}"
              f" · next-known {attained if attained is not None else '—':<12}"
              f" · sampled max {room['sampled_max_feasibility']:<9}"
              f" · {room['door']}")
    print(f"\nevidence: {EVIDENCE_PATH.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
