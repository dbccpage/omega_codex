"""Exact-arithmetic replay and generalized finite obstruction calculus engine for Paper 000 (FOC-006).

Exact Arithmetic & Numerical Boundary Contract:
- Exact Rational Arithmetic: Core 1-cochains, simplicial boundaries (d0, d1, D1, D2, D3),
  Two-Phase Simplex LP solver (Bland's minimal-index pivot rule), primal-dual certificates,
  worked triangle replay (§1.6), and discrete gauge physics operators use pure standard-library
  fractions.Fraction with zero floating-point tolerances and zero duality gaps.
- Numerical Extensions: Quantum trace distance for dimension d > 2 (DensityMatrix.trace_distance)
  and channel passivity checks (QuantumChannel.verify_observer_passivity) call NumPy eigensolvers
  (numpy.linalg.eigvalsh) with explicitly declared floating-point comparison tolerances (tol=1e-12).
  Cellular homology rational rank checks use exact rational Gaussian elimination over Q via
  fractions.Fraction, while F_2 cellular ranks and chain-level Bockstein cocycles for the 6-vertex
  RP^2 triangulation use exact GF(2) row-reduction.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, NamedTuple, Sequence

import numpy as np


# ============================================================================
# 1. Domain Exceptions and Strongly Typed Refusal Contracts
# ============================================================================

class ObstructionError(Exception):
    """Root exception for all finite obstruction calculus domain errors."""

    def __init__(self, message: str, code: str = "OBSTRUCTION_ERROR") -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


class ComplexIntegrityError(ObstructionError):
    """Raised when simplicial complex topology or orientation is corrupted."""


class SelfLoopError(ComplexIntegrityError):
    """Raised when an edge has identical source and target."""


class OrientationMismatchError(ComplexIntegrityError):
    """Raised when edge or face orientation parity is inconsistent."""


class CoboundaryNilpotencyViolation(ComplexIntegrityError):
    """Raised when d1 o d0 != 0 or D1 @ D2 != 0 or D2 @ D3 != 0."""


class CochainIntegrityError(ObstructionError):
    """Raised when cochains have dimension mismatch or invalid coefficients."""


class DualWitnessViolationError(ObstructionError):
    """Raised when a dual witness violates certificate bounds."""


class DualNormExceededError(DualWitnessViolationError):
    """Raised when ||psi||_inf > 1."""


class DualDivergenceNonZeroError(DualWitnessViolationError):
    """Raised when d0* psi != 0."""


class DualityGapNonZeroError(ObstructionError):
    """Raised when primal-dual gap Delta = Phi_primal - Phi_dual != 0."""


class PhysicsConstraintError(ObstructionError):
    """Raised when discrete physics laws (Gauss, Bianchi, Gauge) are violated."""


class GaugeInvarianceViolationError(PhysicsConstraintError):
    """Raised when a gauge-invariant quantity shifts under gauge transformation."""


class ChargeNonConservationError(PhysicsConstraintError):
    """Raised when discrete Gauss law fails global neutrality."""


class QuantumIntegrityError(ObstructionError):
    """Raised when a quantum state or channel violates axiomatic constraints."""


class NonHermitianStateError(QuantumIntegrityError):
    """Raised when rho != rho^dagger."""


class TraceNormalizationError(QuantumIntegrityError):
    """Raised when Tr(rho) != 1."""


class NegativeSpectrumError(QuantumIntegrityError):
    """Raised when rho has negative eigenvalues."""


class NonCPTPChannelError(QuantumIntegrityError):
    """Raised when Kraus operators fail sum K_k^dagger K_k == I."""


# ============================================================================
# 2. Backwards-Compatible Worked Triangle Receipts and Primitives (§1.6)
# ============================================================================

class TriangleObstructionReceipt(NamedTuple):
    delta: tuple[Fraction, Fraction, Fraction]
    d1_delta: Fraction
    gamma_2: Fraction
    primal_potential: tuple[Fraction, Fraction, Fraction]
    primal_residual: tuple[Fraction, Fraction, Fraction]
    phi_1_primal_bound: Fraction
    dual_witness: tuple[Fraction, Fraction, Fraction]
    dual_witness_linf_norm: Fraction
    dual_divergence: tuple[Fraction, Fraction, Fraction]
    phi_1_dual_bound: Fraction
    phi_1: Fraction
    duality_gap: Fraction
    r_cl: Fraction
    d1_operator_norm: Fraction
    saturates_bound: bool


def d0(f: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    """Coboundary d0: C0 -> C1 on edges (01, 12, 02)."""
    f0, f1, f2 = f
    return (f1 - f0, f2 - f1, f2 - f0)


def d1(delta: tuple[Fraction, Fraction, Fraction]) -> Fraction:
    """Coboundary d1: C1 -> C2 on the single 2-simplex (0, 1, 2)."""
    d01, d12, d02 = delta
    return d01 + d12 - d02


def d0_star(phi: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    """Dual adjoint d0*: C1* -> C0* (divergence at vertices 0, 1, 2)."""
    p01, p12, p02 = phi
    div0 = -p01 - p02
    div1 = p01 - p12
    div2 = p12 + p02
    return (div0, div1, div2)


def l1_norm(v: tuple[Fraction, ...]) -> Fraction:
    """Exact l1 norm of a rational tuple."""
    return sum((abs(x) for x in v), Fraction(0, 1))


def linf_norm(v: tuple[Fraction, ...]) -> Fraction:
    """Exact l_infinity norm of a rational tuple."""
    return max(abs(x) for x in v)


def inner_product(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> Fraction:
    """Exact inner product of two rational tuples."""
    return sum((a * b for a, b in zip(u, v)), Fraction(0, 1))


def compute_worked_triangle() -> TriangleObstructionReceipt:
    """Compute the exact signature and duality certificate for the §1.6 worked example."""
    # 1. Observed edge field delta = (1, 1, 0) on edges (01, 12, 02)
    delta = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))

    # 2. Closure charge Gamma_2 = ||d1 delta||_1 = |1 + 1 - 0| = 2
    charge = d1(delta)
    gamma_2 = abs(charge)

    # 3. Primal potential f = (0, 1, 0) gives d0 f = (1, -1, 0)
    f_primal = (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1))
    d0_f = d0(f_primal)
    residual = (delta[0] - d0_f[0], delta[1] - d0_f[1], delta[2] - d0_f[2])
    phi_1_primal = l1_norm(residual)

    # 4. Dual witness phi = (1, 1, -1)
    phi = (Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1))
    phi_linf = linf_norm(phi)
    divergence = d0_star(phi)
    phi_1_dual = inner_product(phi, delta)

    # 5. Exact duality and signature
    gap = phi_1_primal - phi_1_dual
    if gap != Fraction(0, 1):
        raise ValueError(f"Duality gap is non-zero: {gap}")

    phi_1 = phi_1_primal
    r_cl = gamma_2 / phi_1
    d1_op_norm = Fraction(1, 1)  # max column sum of [1, 1, -1] is 1
    saturates = (r_cl == d1_op_norm)

    return TriangleObstructionReceipt(
        delta=delta,
        d1_delta=charge,
        gamma_2=gamma_2,
        primal_potential=f_primal,
        primal_residual=residual,
        phi_1_primal_bound=phi_1_primal,
        dual_witness=phi,
        dual_witness_linf_norm=phi_linf,
        dual_divergence=divergence,
        phi_1_dual_bound=phi_1_dual,
        phi_1=phi_1,
        duality_gap=gap,
        r_cl=r_cl,
        d1_operator_norm=d1_op_norm,
        saturates_bound=saturates,
    )


def run_triangle_replay() -> dict[str, object]:
    """Execute the worked triangle replay and return dictionary of metrics."""
    r = compute_worked_triangle()
    return {
        "delta": r.delta,
        "d1_delta": r.d1_delta,
        "gamma_2": r.gamma_2,
        "primal_potential": r.primal_potential,
        "primal_residual": r.primal_residual,
        "phi_1_primal_bound": r.phi_1_primal_bound,
        "dual_witness": r.dual_witness,
        "dual_witness_linf_norm": r.dual_witness_linf_norm,
        "dual_divergence": r.dual_divergence,
        "phi_1_dual_bound": r.phi_1_dual_bound,
        "phi_1": r.phi_1,
        "duality_gap": r.duality_gap,
        "r_cl": r.r_cl,
        "d1_operator_norm": r.d1_operator_norm,
        "saturates_bound": r.saturates_bound,
    }


class L000ExactReplay:
    """Exact rational arithmetic evaluation interface for Paper 000."""

    @staticmethod
    def d0(f: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return d0(f)

    @staticmethod
    def d1(delta: tuple[Fraction, Fraction, Fraction]) -> Fraction:
        return d1(delta)

    @staticmethod
    def d0_star(phi: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
        return d0_star(phi)

    @staticmethod
    def verify_nilpotence() -> bool:
        basis = [
            (Fraction(1), Fraction(0), Fraction(0)),
            (Fraction(0), Fraction(1), Fraction(0)),
            (Fraction(0), Fraction(0), Fraction(1)),
        ]
        return all(d1(d0(e)) == Fraction(0) for e in basis)

    @staticmethod
    def primal_quotient_norm(
        delta: tuple[Fraction, Fraction, Fraction]
    ) -> tuple[Fraction, tuple[Fraction, Fraction, Fraction]]:
        best_norm: Fraction | None = None
        best_f: tuple[Fraction, Fraction, Fraction] | None = None
        for f1_val in range(-5, 6):
            for f2_val in range(-5, 6):
                f = (Fraction(0), Fraction(f1_val), Fraction(f2_val))
                d0_f = d0(f)
                res = (delta[0] - d0_f[0], delta[1] - d0_f[1], delta[2] - d0_f[2])
                norm = l1_norm(res)
                if best_norm is None or norm < best_norm:
                    best_norm = norm
                    best_f = f
        assert best_norm is not None and best_f is not None
        return best_norm, best_f

    @staticmethod
    def dual_witness_bound(
        delta: tuple[Fraction, Fraction, Fraction],
        psi: tuple[Fraction, Fraction, Fraction],
    ) -> Fraction:
        if linf_norm(psi) > Fraction(1):
            raise ValueError("Dual witness must satisfy ||psi||_inf <= 1")
        div = d0_star(psi)
        if any(d != Fraction(0) for d in div):
            raise ValueError("Dual witness must be divergence-free (d0* psi = 0)")
        return inner_product(psi, delta)

    @staticmethod
    def closure_charge(delta: tuple[Fraction, Fraction, Fraction]) -> Fraction:
        return abs(d1(delta))

    @staticmethod
    def closure_ratio(delta: tuple[Fraction, Fraction, Fraction]) -> Fraction:
        phi_1, _ = L000ExactReplay.primal_quotient_norm(delta)
        if phi_1 == Fraction(0):
            return Fraction(0)
        return L000ExactReplay.closure_charge(delta) / phi_1

    @staticmethod
    def duality_gap(
        delta: tuple[Fraction, Fraction, Fraction],
        psi: tuple[Fraction, Fraction, Fraction],
    ) -> Fraction:
        phi_primal, _ = L000ExactReplay.primal_quotient_norm(delta)
        phi_dual = L000ExactReplay.dual_witness_bound(delta, psi)
        return phi_primal - phi_dual

    @staticmethod
    def phi_1_primal_l1(
        delta: tuple[Fraction, Fraction, Fraction],
    ) -> tuple[tuple[Fraction, Fraction, Fraction], Fraction, tuple[Fraction, Fraction, Fraction]]:
        norm, f = L000ExactReplay.primal_quotient_norm(delta)
        d0_f = d0(f)
        res = (delta[0] - d0_f[0], delta[1] - d0_f[1], delta[2] - d0_f[2])
        return f, norm, res

    @staticmethod
    def worked_triangle_receipt() -> TriangleObstructionReceipt:
        return compute_worked_triangle()


# ============================================================================
# 3. Generalized Obstruction Signature Receipt
# ============================================================================

class ObstructionSignatureReceipt(NamedTuple):
    """Complete obstruction signature and duality certificate for arbitrary complexes."""
    complex: SimplicialComplex
    delta: tuple[Fraction, ...]
    d1_delta: tuple[Fraction, ...]
    gamma_2: Fraction
    primal_potential: tuple[Fraction, ...]
    primal_residual: tuple[Fraction, ...]
    phi_1_primal_bound: Fraction
    dual_witness: tuple[Fraction, ...]
    dual_witness_linf_norm: Fraction
    dual_divergence: tuple[Fraction, ...]
    phi_1_dual_bound: Fraction
    phi_1: Fraction
    duality_gap: Fraction
    r_cl: Fraction
    d1_operator_norm: Fraction
    saturates_bound: bool


# ============================================================================
# 4. Arbitrary Finite Simplicial Complex
# ============================================================================

class SimplicialComplex:
    """Arbitrary finite simplicial complex with signed boundary matrices D1, D2, D3.

    Maintains exact rational boundary matrices and asserts topological nilpotency:
        D1 @ D2 == 0  (d1 o d0 == 0)
        D2 @ D3 == 0  (d2 o d1 == 0)
    """

    def __init__(
        self,
        vertices: Sequence[object],
        edges: Sequence[tuple[object, object]],
        faces: Sequence[tuple[object, object, object]] = (),
        cells_3d: Sequence[tuple[object, object, object, object]] = (),
        validate: bool = True,
    ) -> None:
        self.vertices = tuple(vertices)
        self.edges = tuple((u, v) for u, v in edges)
        self.faces = tuple((u, v, w) for u, v, w in faces)
        self.cells_3d = tuple((c0, c1, c2, c3) for c0, c1, c2, c3 in cells_3d)

        self.vertex_index: dict[object, int] = {v: idx for idx, v in enumerate(self.vertices)}
        if len(self.vertex_index) != len(self.vertices):
            raise ComplexIntegrityError("Duplicate vertex detected in vertex sequence")

        self.edge_index: dict[tuple[object, object], int] = {}
        for idx, (u, v) in enumerate(self.edges):
            if u == v:
                raise SelfLoopError(f"Self-loop detected on vertex {u}")
            if u not in self.vertex_index or v not in self.vertex_index:
                raise ComplexIntegrityError(f"Edge ({u}, {v}) references non-existent vertex")
            if (u, v) in self.edge_index or (v, u) in self.edge_index:
                raise ComplexIntegrityError(f"Duplicate edge detected between {u} and {v}")
            self.edge_index[(u, v)] = idx

        # Construct D1: |V| x |E|
        nV = len(self.vertices)
        nE = len(self.edges)
        self.D1 = [[Fraction(0) for _ in range(nE)] for _ in range(nV)]
        for e_idx, (u, v) in enumerate(self.edges):
            u_idx = self.vertex_index[u]
            v_idx = self.vertex_index[v]
            self.D1[v_idx][e_idx] = Fraction(1)
            self.D1[u_idx][e_idx] = Fraction(-1)

        # Construct D2: |E| x |F|
        nF = len(self.faces)
        self.D2 = [[Fraction(0) for _ in range(nF)] for _ in range(nE)]
        for f_idx, (u, v, w) in enumerate(self.faces):
            if len({u, v, w}) != 3:
                raise ComplexIntegrityError(f"Degenerate face ({u}, {v}, {w}) with repeated vertices")
            for node in (u, v, w):
                if node not in self.vertex_index:
                    raise ComplexIntegrityError(f"Face ({u}, {v}, {w}) references non-existent vertex {node}")

            # Boundary 1-chain: (u, v) + (v, w) - (u, w)
            segments = [((u, v), 1), ((v, w), 1), ((u, w), -1)]
            for (a, b), sgn in segments:
                if (a, b) in self.edge_index:
                    e_idx = self.edge_index[(a, b)]
                    self.D2[e_idx][f_idx] += Fraction(sgn)
                elif (b, a) in self.edge_index:
                    e_idx = self.edge_index[(b, a)]
                    self.D2[e_idx][f_idx] -= Fraction(sgn)
                else:
                    raise ComplexIntegrityError(
                        f"Face ({u}, {v}, {w}) boundary segment ({a}, {b}) missing from complex edges"
                    )

        # Construct D3: |F| x |T| if 3-cells provided
        nT = len(self.cells_3d)
        self.D3 = [[Fraction(0) for _ in range(nT)] for _ in range(nF)]
        face_map: dict[frozenset[object], tuple[int, tuple[object, object, object]]] = {
            frozenset(f): (idx, f) for idx, f in enumerate(self.faces)
        }
        for t_idx, (c0, c1, c2, c3) in enumerate(self.cells_3d):
            if len({c0, c1, c2, c3}) != 4:
                raise ComplexIntegrityError(f"Degenerate 3-simplex ({c0}, {c1}, {c2}, {c3})")
            face_segs = [
                ((c1, c2, c3), 1),
                ((c0, c2, c3), -1),
                ((c0, c1, c3), 1),
                ((c0, c1, c2), -1),
            ]
            for f_cand, sgn in face_segs:
                f_set = frozenset(f_cand)
                if f_set not in face_map:
                    raise ComplexIntegrityError(f"3-cell boundary face {f_cand} missing from faces")
                f_pos, f_orig = face_map[f_set]
                # Determine relative permutation parity
                p_items = [f_orig.index(x) for x in f_cand]
                inv = 0
                for i in range(3):
                    for j in range(i + 1, 3):
                        if p_items[i] > p_items[j]:
                            inv += 1
                rel_sign = -1 if inv % 2 == 1 else 1
                self.D3[f_pos][t_idx] += Fraction(sgn * rel_sign)

        if validate:
            self.verify_nilpotency()

    def verify_nilpotency(self) -> bool:
        """Assert D1 @ D2 == 0 and D2 @ D3 == 0."""
        nV = len(self.vertices)
        nE = len(self.edges)
        nF = len(self.faces)
        nT = len(self.cells_3d)

        for v in range(nV):
            for f in range(nF):
                s = sum(self.D1[v][e] * self.D2[e][f] for e in range(nE))
                if s != Fraction(0):
                    raise CoboundaryNilpotencyViolation(
                        f"D1 @ D2 != 0 at vertex {self.vertices[v]}, face {self.faces[f]}: value = {s}"
                    )

        for e in range(nE):
            for t in range(nT):
                s = sum(self.D2[e][f] * self.D3[f][t] for f in range(nF))
                if s != Fraction(0):
                    raise CoboundaryNilpotencyViolation(
                        f"D2 @ D3 != 0 at edge {self.edges[e]}, 3-cell {self.cells_3d[t]}: value = {s}"
                    )
        return True

    def d0(self, f: Sequence[Fraction]) -> list[Fraction]:
        """Coboundary d0: C0 -> C1. (d0 f)_e = f(tgt(e)) - f(src(e))."""
        if len(f) != len(self.vertices):
            raise CochainIntegrityError(
                f"0-cochain length {len(f)} does not match vertex count {len(self.vertices)}"
            )
        f_frac = [Fraction(x) for x in f]
        nE = len(self.edges)
        nV = len(self.vertices)
        return [sum((self.D1[v][e] * f_frac[v] for v in range(nV)), Fraction(0, 1)) for e in range(nE)]

    def d1(self, h: Sequence[Fraction]) -> list[Fraction]:
        """Coboundary d1: C1 -> C2. (d1 h)_f = sum_e (D2)_{e, f} h_e."""
        if len(h) != len(self.edges):
            raise CochainIntegrityError(
                f"1-cochain length {len(h)} does not match edge count {len(self.edges)}"
            )
        h_frac = [Fraction(x) for x in h]
        nE = len(self.edges)
        nF = len(self.faces)
        return [sum((self.D2[e][f] * h_frac[e] for e in range(nE)), Fraction(0, 1)) for f in range(nF)]

    def d0_star(self, psi: Sequence[Fraction]) -> list[Fraction]:
        """Dual adjoint divergence d0*: C1 -> C0. (d0* psi)_v = sum_e (D1)_{v, e} psi_e."""
        if len(psi) != len(self.edges):
            raise CochainIntegrityError(
                f"1-cochain length {len(psi)} does not match edge count {len(self.edges)}"
            )
        psi_frac = [Fraction(x) for x in psi]
        nE = len(self.edges)
        nV = len(self.vertices)
        return [sum((self.D1[v][e] * psi_frac[e] for e in range(nE)), Fraction(0, 1)) for v in range(nV)]

    def d1_star(self, omega: Sequence[Fraction]) -> list[Fraction]:
        """Dual adjoint d1*: C2 -> C1. (d1* omega)_e = sum_f (D2)_{e, f} omega_f."""
        if len(omega) != len(self.faces):
            raise CochainIntegrityError(
                f"2-cochain length {len(omega)} does not match face count {len(self.faces)}"
            )
        omega_frac = [Fraction(x) for x in omega]
        nE = len(self.edges)
        nF = len(self.faces)
        return [sum((self.D2[e][f] * omega_frac[f] for f in range(nF)), Fraction(0, 1)) for e in range(nE)]

    def d1_operator_norm(self) -> Fraction:
        """Exact operator norm ||d1||_{1 -> 1} = max_{e in E} sum_{f in F} |(D2)_{e, f}|."""
        if not self.faces:
            return Fraction(0, 1)
        nE = len(self.edges)
        nF = len(self.faces)
        return max(sum((abs(self.D2[e][f]) for f in range(nF)), Fraction(0, 1)) for e in range(nE))

    def closure_charge(self, h: Sequence[Fraction]) -> Fraction:
        """Exact closure charge Gamma_2(h) = ||d1 h||_1."""
        d1_h = self.d1(h)
        return sum((abs(x) for x in d1_h), Fraction(0, 1))

    def closure_ratio(self, h: Sequence[Fraction]) -> Fraction:
        """Exact normalized closure ratio R_cl(h) = Gamma_2(h) / Phi_1(h)."""
        receipt = self.compute_obstruction(h)
        return receipt.r_cl

    def compute_obstruction(self, h: Sequence[Fraction]) -> ObstructionSignatureReceipt:
        """Solve exact primal and dual obstruction calculus problem on this complex."""
        return ExactTwoPhaseSimplexSolver.solve_exact_obstruction(self, h)

    @classmethod
    def triangle(cls) -> SimplicialComplex:
        """Factory for the canonical §1.6 filled triangle."""
        return cls(
            vertices=(0, 1, 2),
            edges=((0, 1), (1, 2), (0, 2)),
            faces=((0, 1, 2),),
        )

    @classmethod
    def tetrahedron(cls) -> SimplicialComplex:
        """Factory for the 3-simplex (tetrahedron) with 4 faces and 1 3-cell."""
        return cls(
            vertices=(0, 1, 2, 3),
            edges=((0, 1), (1, 2), (0, 2), (0, 3), (1, 3), (2, 3)),
            faces=((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)),
            cells_3d=((0, 1, 2, 3),),
        )

    @classmethod
    def cycle(cls, n: int) -> SimplicialComplex:
        """Factory for the 1-dimensional cycle graph C_n (S^1)."""
        if n < 3:
            raise ComplexIntegrityError("Cycle graph requires at least 3 vertices")
        vertices = tuple(range(n))
        edges = tuple((i, (i + 1) % n) for i in range(n))
        return cls(vertices=vertices, edges=edges, faces=())

    @classmethod
    def square_with_diagonal(cls) -> SimplicialComplex:
        """Factory for a 2-triangle square with a shared diagonal edge."""
        return cls(
            vertices=(0, 1, 2, 3),
            edges=((0, 1), (1, 2), (2, 3), (0, 3), (0, 2)),
            faces=((0, 1, 2), (0, 2, 3)),
        )


# ============================================================================
# 5. Exact Two-Phase Simplex LP Solver over fractions.Fraction
# ============================================================================

class ExactTwoPhaseSimplexSolver:
    """Exact Two-Phase Simplex LP solver over fractions.Fraction with Bland's rule.

    Guarantees finite termination, zero cycling, zero floating-point approximation,
    and exact rational certification of zero duality gaps.
    """

    @staticmethod
    def solve_standard_lp(
        c: Sequence[Fraction],
        A: Sequence[Sequence[Fraction]],
        b: Sequence[Fraction],
        max_iter: int = 5000,
    ) -> tuple[list[Fraction], Fraction]:
        """Solve standard form linear program:
            minimize    c^T x
            subject to  A x = b,  x >= 0
        """
        m = len(A)
        n = len(c) if m == 0 else len(A[0])
        if m == 0:
            if all(ci >= 0 for ci in c):
                return [Fraction(0)] * n, Fraction(0)
            raise ValueError("Linear program is unbounded: empty constraints with negative cost")

        A_mat = [[Fraction(A[i][j]) for j in range(n)] for i in range(m)]
        b_vec = [Fraction(b[i]) for i in range(m)]
        c_vec = [Fraction(ci) for ci in c]

        # Enforce non-negative right-hand sides
        for i in range(m):
            if b_vec[i] < Fraction(0):
                b_vec[i] = -b_vec[i]
                for j in range(n):
                    A_mat[i][j] = -A_mat[i][j]

        # ====================================================================
        # Phase 1: Minimize artificial variable sum
        # ====================================================================
        tab1 = [[Fraction(0) for _ in range(n + m + 1)] for _ in range(m + 1)]
        for i in range(m):
            for j in range(n):
                tab1[i + 1][j] = A_mat[i][j]
            tab1[i + 1][n + i] = Fraction(1)
            tab1[i + 1][n + m] = b_vec[i]

        for j in range(n):
            tab1[0][j] = -sum((A_mat[i][j] for i in range(m)), Fraction(0))
        tab1[0][n + m] = -sum(b_vec, Fraction(0))

        basis1 = [n + i for i in range(m)]

        for _ in range(max_iter):
            # Bland's rule: smallest index with negative reduced cost among original variables
            enter = None
            for j in range(n):
                if tab1[0][j] < Fraction(0):
                    enter = j
                    break
            if enter is None:
                break  # Phase 1 optimal

            candidates: list[tuple[Fraction, int, int]] = []
            for i in range(1, m + 1):
                if tab1[i][enter] > Fraction(0):
                    ratio = tab1[i][n + m] / tab1[i][enter]
                    candidates.append((ratio, basis1[i - 1], i))
            if not candidates:
                break
            candidates.sort(key=lambda item: (item[0], item[1]))
            leave_row = candidates[0][2]

            pivot = tab1[leave_row][enter]
            for c_idx in range(n + m + 1):
                tab1[leave_row][c_idx] /= pivot
            for r in range(m + 1):
                if r != leave_row:
                    factor = tab1[r][enter]
                    if factor != Fraction(0):
                        for c_idx in range(n + m + 1):
                            tab1[r][c_idx] -= factor * tab1[leave_row][c_idx]
            basis1[leave_row - 1] = enter

        phase1_obj = -tab1[0][n + m]
        if phase1_obj > Fraction(0):
            raise ValueError(f"Linear program is infeasible: Phase 1 objective = {phase1_obj}")

        # Pivot out any remaining artificial variables in basis
        for i in range(1, m + 1):
            if basis1[i - 1] >= n:
                for j in range(n):
                    if tab1[i][j] != Fraction(0):
                        pivot = tab1[i][j]
                        for c_idx in range(n + m + 1):
                            tab1[i][c_idx] /= pivot
                        for r in range(m + 1):
                            if r != i:
                                factor = tab1[r][j]
                                if factor != Fraction(0):
                                    for c_idx in range(n + m + 1):
                                        tab1[r][c_idx] -= factor * tab1[i][c_idx]
                        basis1[i - 1] = j
                        break

        # Filter out remaining redundant rows (0 = 0)
        valid_rows: list[int] = []
        new_basis: list[int] = []
        for i in range(1, m + 1):
            if basis1[i - 1] < n:
                valid_rows.append(i)
                new_basis.append(basis1[i - 1])

        m2 = len(valid_rows)

        # ====================================================================
        # Phase 2: Optimize original objective
        # ====================================================================
        tab2 = [[Fraction(0) for _ in range(n + 1)] for _ in range(m2 + 1)]
        for r_idx, orig_r in enumerate(valid_rows):
            for j in range(n):
                tab2[r_idx + 1][j] = tab1[orig_r][j]
            tab2[r_idx + 1][n] = tab1[orig_r][n + m]

        for j in range(n):
            tab2[0][j] = c_vec[j]
        tab2[0][n] = Fraction(0)

        for r_idx in range(1, m2 + 1):
            bv = new_basis[r_idx - 1]
            cost = tab2[0][bv]
            if cost != Fraction(0):
                for j in range(n + 1):
                    tab2[0][j] -= cost * tab2[r_idx][j]

        for _ in range(max_iter):
            enter = None
            for j in range(n):
                if tab2[0][j] < Fraction(0):
                    enter = j
                    break
            if enter is None:
                break  # Phase 2 optimal

            candidates2: list[tuple[Fraction, int, int]] = []
            for i in range(1, m2 + 1):
                if tab2[i][enter] > Fraction(0):
                    ratio = tab2[i][n] / tab2[i][enter]
                    candidates2.append((ratio, new_basis[i - 1], i))
            if not candidates2:
                raise ValueError("Linear program is unbounded")
            candidates2.sort(key=lambda item: (item[0], item[1]))
            leave_row = candidates2[0][2]

            pivot = tab2[leave_row][enter]
            for c_idx in range(n + 1):
                tab2[leave_row][c_idx] /= pivot
            for r in range(m2 + 1):
                if r != leave_row:
                    factor = tab2[r][enter]
                    if factor != Fraction(0):
                        for c_idx in range(n + 1):
                            tab2[r][c_idx] -= factor * tab2[leave_row][c_idx]
            new_basis[leave_row - 1] = enter

        x_sol = [Fraction(0)] * n
        for i in range(1, m2 + 1):
            x_sol[new_basis[i - 1]] = tab2[i][n]
        obj_val = -tab2[0][n]
        return x_sol, obj_val

    @staticmethod
    def solve_primal_quotient_norm(
        complex_obj: SimplicialComplex,
        h: Sequence[Fraction],
    ) -> tuple[Fraction, list[Fraction], list[Fraction]]:
        """Solve primal quotient problem: Phi_1([h]) = min_{f in C0} ||h - d0 f||_1."""
        edges = complex_obj.edges
        m_E = len(edges)
        n_V = len(complex_obj.vertices)
        if len(h) != m_E:
            raise CochainIntegrityError(f"1-cochain length {len(h)} != edge count {m_E}")

        n_vars = 3 * m_E + 2 * n_V
        c = [Fraction(1)] * m_E + [Fraction(0)] * (n_vars - m_E)
        A: list[list[Fraction]] = []
        b: list[Fraction] = []

        h_frac = [Fraction(x) for x in h]

        for e, (u, v) in enumerate(edges):
            u_idx = complex_obj.vertex_index[u]
            v_idx = complex_obj.vertex_index[v]

            # u_e + (f_v - f_u) - s1_e = h_e
            row1 = [Fraction(0)] * n_vars
            row1[e] = Fraction(1)
            row1[m_E + v_idx] += Fraction(1)
            row1[m_E + n_V + v_idx] -= Fraction(1)
            row1[m_E + u_idx] -= Fraction(1)
            row1[m_E + n_V + u_idx] += Fraction(1)
            row1[m_E + 2 * n_V + e] = Fraction(-1)
            A.append(row1)
            b.append(h_frac[e])

            # u_e - (f_v - f_u) - s2_e = -h_e
            row2 = [Fraction(0)] * n_vars
            row2[e] = Fraction(1)
            row2[m_E + v_idx] -= Fraction(1)
            row2[m_E + n_V + v_idx] += Fraction(1)
            row2[m_E + u_idx] += Fraction(1)
            row2[m_E + n_V + u_idx] -= Fraction(1)
            row2[2 * m_E + 2 * n_V + e] = Fraction(-1)
            A.append(row2)
            b.append(-h_frac[e])

        sol, phi_1 = ExactTwoPhaseSimplexSolver.solve_standard_lp(c, A, b)
        f_pot = [sol[m_E + v] - sol[m_E + n_V + v] for v in range(n_V)]
        d0_f = complex_obj.d0(f_pot)
        residual = [h_frac[e] - d0_f[e] for e in range(m_E)]
        return phi_1, f_pot, residual

    @staticmethod
    def solve_dual_witness(
        complex_obj: SimplicialComplex,
        h: Sequence[Fraction],
    ) -> tuple[Fraction, list[Fraction]]:
        """Solve dual LP: Phi_1^dual([h]) = max_{psi} <psi, h> s.t. d0* psi = 0, ||psi||_inf <= 1."""
        edges = complex_obj.edges
        m_E = len(edges)
        n_V = len(complex_obj.vertices)
        if len(h) != m_E:
            raise CochainIntegrityError(f"1-cochain length {len(h)} != edge count {m_E}")

        h_frac = [Fraction(x) for x in h]

        n_vars = 2 * m_E
        c = [-Fraction(2) * he for he in h_frac] + [Fraction(0)] * m_E
        A: list[list[Fraction]] = []
        b: list[Fraction] = []

        # Bound constraints: x_e + w_e = 1
        for e in range(m_E):
            row = [Fraction(0)] * n_vars
            row[e] = Fraction(1)
            row[m_E + e] = Fraction(1)
            A.append(row)
            b.append(Fraction(1))

        # Divergence constraints: 2 D1 x = D1 1
        for v in range(n_V):
            row = [Fraction(0)] * n_vars
            rhs = Fraction(0)
            for e in range(m_E):
                val = complex_obj.D1[v][e]
                row[e] = Fraction(2) * val
                rhs += val
            A.append(row)
            b.append(rhs)

        sol, _ = ExactTwoPhaseSimplexSolver.solve_standard_lp(c, A, b)
        psi = [Fraction(2) * sol[e] - Fraction(1) for e in range(m_E)]
        dual_val = sum((psi[e] * h_frac[e] for e in range(m_E)), Fraction(0, 1))
        return dual_val, psi

    @staticmethod
    def solve_exact_obstruction(
        complex_obj: SimplicialComplex,
        h: Sequence[Fraction],
    ) -> ObstructionSignatureReceipt:
        """Solve and certify exact primal-dual obstruction signature with zero duality gap."""
        h_tuple = tuple(Fraction(x) for x in h)
        m_E = len(complex_obj.edges)
        if len(h_tuple) != m_E:
            raise CochainIntegrityError(f"1-cochain length {len(h_tuple)} != edge count {m_E}")

        d1_h = complex_obj.d1(h_tuple)
        gamma_2 = sum((abs(x) for x in d1_h), Fraction(0, 1))

        phi_1_primal, f_opt, res_opt = ExactTwoPhaseSimplexSolver.solve_primal_quotient_norm(
            complex_obj, h_tuple
        )

        phi_1_dual, psi_opt = ExactTwoPhaseSimplexSolver.solve_dual_witness(complex_obj, h_tuple)

        psi_linf = max((abs(x) for x in psi_opt), default=Fraction(0))
        if psi_linf > Fraction(1):
            raise DualNormExceededError(f"Dual witness ||psi||_inf = {psi_linf} exceeds 1")

        div = complex_obj.d0_star(psi_opt)
        if any(d != Fraction(0) for d in div):
            raise DualDivergenceNonZeroError(f"Dual witness divergence is non-zero: {div}")

        gap = phi_1_primal - phi_1_dual
        if gap != Fraction(0):
            raise DualityGapNonZeroError(f"Duality gap is non-zero: {gap}")

        phi_1 = phi_1_primal
        r_cl = (gamma_2 / phi_1) if phi_1 > Fraction(0) else Fraction(0)
        d1_op_norm = complex_obj.d1_operator_norm()
        saturates = (r_cl == d1_op_norm and phi_1 > Fraction(0))

        return ObstructionSignatureReceipt(
            complex=complex_obj,
            delta=h_tuple,
            d1_delta=tuple(d1_h),
            gamma_2=gamma_2,
            primal_potential=tuple(f_opt),
            primal_residual=tuple(res_opt),
            phi_1_primal_bound=phi_1_primal,
            dual_witness=tuple(psi_opt),
            dual_witness_linf_norm=psi_linf,
            dual_divergence=tuple(div),
            phi_1_dual_bound=phi_1_dual,
            phi_1=phi_1,
            duality_gap=gap,
            r_cl=r_cl,
            d1_operator_norm=d1_op_norm,
            saturates_bound=saturates,
        )


def compute_exact_obstruction(
    delta: Sequence[Fraction] | None = None,
    complex: SimplicialComplex | None = None,
) -> dict[str, Any]:
    """Top-level dispatch for exact obstruction calculus on arbitrary complexes.

    Preserves backwards compatibility with run_triangle_replay when called without arguments.
    """
    if complex is None and delta is None:
        return run_triangle_replay()
    if complex is None:
        complex = SimplicialComplex.triangle()
    if delta is None:
        delta = (Fraction(1), Fraction(1), Fraction(0))

    receipt = complex.compute_obstruction(delta)
    return {
        "complex": complex,
        "delta": receipt.delta,
        "d1_delta": receipt.d1_delta,
        "gamma_2": receipt.gamma_2,
        "primal_potential": receipt.primal_potential,
        "primal_residual": receipt.primal_residual,
        "phi_1_primal_bound": receipt.phi_1_primal_bound,
        "dual_witness": receipt.dual_witness,
        "dual_witness_linf_norm": receipt.dual_witness_linf_norm,
        "dual_divergence": receipt.dual_divergence,
        "phi_1_dual_bound": receipt.phi_1_dual_bound,
        "phi_1": receipt.phi_1,
        "duality_gap": receipt.duality_gap,
        "r_cl": receipt.r_cl,
        "d1_operator_norm": receipt.d1_operator_norm,
        "saturates_bound": receipt.saturates_bound,
    }


# ============================================================================
# 6. Discrete Physics Operators
# ============================================================================

class DiscreteGaugeField:
    """Discrete gauge field A in C1, gauge orbits [A], and curvature 2-forms F = d1 A."""

    def __init__(
        self,
        complex_obj: SimplicialComplex,
        connection: Sequence[Fraction],
    ) -> None:
        self.complex = complex_obj
        if len(connection) != len(complex_obj.edges):
            raise CochainIntegrityError(
                f"Connection length {len(connection)} != edge count {len(complex_obj.edges)}"
            )
        self.connection = tuple(Fraction(x) for x in connection)

    def curvature(self) -> tuple[Fraction, ...]:
        """Compute gauge-invariant discrete curvature 2-form F = d1 A."""
        return tuple(self.complex.d1(self.connection))

    def gauge_transform(self, lambda_0: Sequence[Fraction]) -> tuple[Fraction, ...]:
        """Perform discrete gauge transformation: A' = A + d0 lambda_0."""
        d0_lam = self.complex.d0(lambda_0)
        return tuple(a + d for a, d in zip(self.connection, d0_lam))

    def verify_gauge_invariance(self, lambda_0: Sequence[Fraction]) -> bool:
        """Verify that curvature F is strictly invariant under gauge transformation."""
        a_prime = self.gauge_transform(lambda_0)
        f_prime = tuple(self.complex.d1(a_prime))
        f_orig = self.curvature()
        if f_prime != f_orig:
            raise GaugeInvarianceViolationError(
                f"Curvature shifted under gauge transformation: {f_orig} -> {f_prime}"
            )
        return True

    def is_flat(self) -> bool:
        """Check if discrete curvature vanishes identically (flat connection)."""
        return all(f == Fraction(0) for f in self.curvature())

    def tree_gauge_fix(
        self,
        tree_edges: Sequence[tuple[object, object]],
    ) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
        """Fix gauge on a spanning tree T by finding lambda such that (A + d0 lambda)|_T = 0."""
        tree_set = {tuple(e) for e in tree_edges}
        for u, v in tree_set:
            if (u, v) not in self.complex.edge_index and (v, u) not in self.complex.edge_index:
                raise ComplexIntegrityError(f"Tree edge ({u}, {v}) not in complex")

        adj: dict[object, list[tuple[object, Fraction]]] = {v: [] for v in self.complex.vertices}
        for u, v in tree_set:
            if (u, v) in self.complex.edge_index:
                e_idx = self.complex.edge_index[(u, v)]
                val = self.connection[e_idx]
                adj[u].append((v, val))
                adj[v].append((u, -val))
            else:
                e_idx = self.complex.edge_index[(v, u)]
                val = self.connection[e_idx]
                adj[v].append((u, val))
                adj[u].append((v, -val))

        lam: dict[object, Fraction] = {}
        for start_node in self.complex.vertices:
            if start_node in lam:
                continue
            lam[start_node] = Fraction(0)
            queue = [start_node]
            while queue:
                curr = queue.pop(0)
                curr_val = lam[curr]
                for nxt, edge_val in adj[curr]:
                    if nxt not in lam:
                        lam[nxt] = curr_val - edge_val
                        queue.append(nxt)

        lam_vec = tuple(lam[v] for v in self.complex.vertices)
        a_fixed = self.gauge_transform(lam_vec)
        return a_fixed, lam_vec

    def fix_tree_gauge(
        self,
        root: object = 0,
    ) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
        """Fix gauge on a canonical spanning tree rooted at `root`."""
        if root not in self.complex.vertex_index:
            root = self.complex.vertices[0]
        visited = {root}
        tree_edges: list[tuple[object, object]] = []
        queue = [root]
        adj: dict[object, list[object]] = {v: [] for v in self.complex.vertices}
        for u, v in self.complex.edges:
            adj[u].append(v)
            adj[v].append(u)
        while queue:
            curr = queue.pop(0)
            for nxt in adj[curr]:
                if nxt not in visited:
                    visited.add(nxt)
                    tree_edges.append((curr, nxt))
                    queue.append(nxt)
        return self.tree_gauge_fix(tree_edges)



class DiscreteElectrodynamics:
    """Discrete Gauss law, electric flux divergence d0* E = rho, and charge conservation."""

    def __init__(
        self,
        complex_obj: SimplicialComplex,
        electric_field: Sequence[Fraction],
    ) -> None:
        self.complex = complex_obj
        if len(electric_field) != len(complex_obj.edges):
            raise CochainIntegrityError(
                f"Electric field length {len(electric_field)} != edge count {len(complex_obj.edges)}"
            )
        self.electric_field = tuple(Fraction(x) for x in electric_field)

    def divergence(self) -> tuple[Fraction, ...]:
        """Compute discrete divergence d0* E at every vertex."""
        return tuple(self.complex.d0_star(self.electric_field))

    def charge_distribution(self) -> tuple[Fraction, ...]:
        """Charge distribution rho = d0* E (discrete Gauss law)."""
        return self.divergence()

    def total_charge(self) -> Fraction:
        """Total global charge Q = sum_v rho_v."""
        return sum(self.charge_distribution(), Fraction(0, 1))

    def verify_charge_neutrality(self) -> bool:
        """Assert global charge neutrality (sum rho_v == 0) for closed complexes."""
        tot = self.total_charge()
        if tot != Fraction(0):
            raise ChargeNonConservationError(f"Total charge is non-zero: {tot}")
        return True


class DiscreteBianchi:
    """Discrete Bianchi identity d2 F = d2(d1 A) = 0."""

    @staticmethod
    def verify_bianchi_identity(
        complex_obj: SimplicialComplex,
        connection: Sequence[Fraction],
    ) -> bool:
        """Verify discrete Bianchi identity on a complex."""
        gauge_field = DiscreteGaugeField(complex_obj, connection)
        f = gauge_field.curvature()
        if complex_obj.cells_3d:
            nT = len(complex_obj.cells_3d)
            nF = len(complex_obj.faces)
            d2_f = [
                sum(complex_obj.D3[face_idx][t_idx] * f[face_idx] for face_idx in range(nF))
                for t_idx in range(nT)
            ]
            if any(x != Fraction(0) for x in d2_f):
                raise PhysicsConstraintError(f"Discrete Bianchi identity violated: {d2_f}")
        return True


# ============================================================================
# 7. Finite Quantum Obstruction Calculus
# ============================================================================

@dataclass(frozen=True)
class RationalComplex:
    """Exact rational complex number: real + i * imag, over fractions.Fraction."""
    real: Fraction
    imag: Fraction = Fraction(0)

    def conjugate(self) -> RationalComplex:
        return RationalComplex(self.real, -self.imag)

    def abs_sq(self) -> Fraction:
        return self.real * self.real + self.imag * self.imag

    def __add__(self, other: object) -> RationalComplex:
        if isinstance(other, RationalComplex):
            return RationalComplex(self.real + other.real, self.imag + other.imag)
        if isinstance(other, (Fraction, int)):
            return RationalComplex(self.real + Fraction(other), self.imag)
        return NotImplemented

    def __radd__(self, other: object) -> RationalComplex:
        return self.__add__(other)

    def __sub__(self, other: object) -> RationalComplex:
        if isinstance(other, RationalComplex):
            return RationalComplex(self.real - other.real, self.imag - other.imag)
        if isinstance(other, (Fraction, int)):
            return RationalComplex(self.real - Fraction(other), self.imag)
        return NotImplemented

    def __rsub__(self, other: object) -> RationalComplex:
        if isinstance(other, (Fraction, int)):
            return RationalComplex(Fraction(other) - self.real, -self.imag)
        return NotImplemented

    def __mul__(self, other: object) -> RationalComplex:
        if isinstance(other, RationalComplex):
            return RationalComplex(
                self.real * other.real - self.imag * other.imag,
                self.real * other.imag + self.imag * other.real,
            )
        if isinstance(other, (Fraction, int)):
            f = Fraction(other)
            return RationalComplex(self.real * f, self.imag * f)
        return NotImplemented

    def __rmul__(self, other: object) -> RationalComplex:
        return self.__mul__(other)

    def __truediv__(self, other: object) -> RationalComplex:
        if isinstance(other, (Fraction, int)):
            f = Fraction(other)
            return RationalComplex(self.real / f, self.imag / f)
        if isinstance(other, RationalComplex):
            denom = other.abs_sq()
            if denom == Fraction(0):
                raise ZeroDivisionError("Division by zero in RationalComplex")
            num = self * other.conjugate()
            return RationalComplex(num.real / denom, num.imag / denom)
        return NotImplemented

    def __neg__(self) -> RationalComplex:
        return RationalComplex(-self.real, -self.imag)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, RationalComplex):
            return self.real == other.real and self.imag == other.imag
        if isinstance(other, (Fraction, int)):
            return self.real == Fraction(other) and self.imag == Fraction(0)
        return False

    def __repr__(self) -> str:
        if self.imag == Fraction(0):
            return f"{self.real}"
        sign = "+" if self.imag > 0 else "-"
        return f"({self.real} {sign} {abs(self.imag)}i)"


def to_rational_complex(val: object) -> RationalComplex:
    """Convert a numeric value to a RationalComplex."""
    if isinstance(val, RationalComplex):
        return val
    if isinstance(val, (Fraction, int)):
        return RationalComplex(Fraction(val), Fraction(0))
    if isinstance(val, complex):
        return RationalComplex(Fraction(val.real), Fraction(val.imag))
    raise TypeError(f"Cannot convert {type(val)} to RationalComplex")


class DensityMatrix:
    """Exact rational density matrix on finite-dimensional Hilbert spaces."""

    def __init__(
        self,
        matrix: Sequence[Sequence[object]],
        validate: bool = True,
    ) -> None:
        dim = len(matrix)
        if dim == 0:
            raise QuantumIntegrityError("Density matrix dimension must be >= 1")
        self.dimension = dim
        self.matrix: tuple[tuple[RationalComplex, ...], ...] = tuple(
            tuple(to_rational_complex(val) for val in row) for row in matrix
        )
        if any(len(row) != dim for row in self.matrix):
            raise QuantumIntegrityError("Density matrix must be square")

        if validate:
            self._validate()

    def _validate(self) -> None:
        # Hermiticity
        for i in range(self.dimension):
            for j in range(self.dimension):
                if self.matrix[i][j] != self.matrix[j][i].conjugate():
                    raise NonHermitianStateError(
                        f"Matrix is not Hermitian at ({i}, {j}): {self.matrix[i][j]} != {self.matrix[j][i].conjugate()}"
                    )

        # Unit Trace
        tr = self.trace()
        if tr.real != Fraction(1) or tr.imag != Fraction(0):
            raise TraceNormalizationError(f"Trace must be 1, got {tr}")

        # Positive Semi-Definiteness: all principal minors must be non-negative (Horn & Johnson Thm 7.2.5)
        for k in range(1, self.dimension + 1):
            for indices in itertools.combinations(range(self.dimension), k):
                sub = [[self.matrix[i][j] for j in indices] for i in indices]
                det = self._minor_det(sub)
                if det.real < Fraction(0):
                    raise NegativeSpectrumError(
                        f"Principal minor for indices {indices} is negative: {det.real}"
                    )

    @staticmethod
    def _minor_det(sub: list[list[RationalComplex]]) -> RationalComplex:
        """Exact determinant of small RationalComplex matrices."""
        k = len(sub)
        if k == 1:
            return sub[0][0]
        if k == 2:
            return sub[0][0] * sub[1][1] - sub[0][1] * sub[1][0]
        det = RationalComplex(Fraction(0))
        for j in range(k):
            sub_minor = [row[:j] + row[j + 1 :] for row in sub[1:]]
            sgn = Fraction(1 if j % 2 == 0 else -1)
            det = det + sgn * sub[0][j] * DensityMatrix._minor_det(sub_minor)
        return det

    def trace(self) -> RationalComplex:
        """Compute exact trace of density matrix."""
        return sum((self.matrix[i][i] for i in range(self.dimension)), RationalComplex(Fraction(0)))

    def is_hermitian(self) -> bool:
        """Verify Hermiticity."""
        return all(
            self.matrix[i][j] == self.matrix[j][i].conjugate()
            for i in range(self.dimension)
            for j in range(self.dimension)
        )

    def purity(self) -> Fraction:
        """Exact purity gamma(rho) = Tr(rho^2)."""
        return sum(
            (self.matrix[i][j].abs_sq() for i in range(self.dimension) for j in range(self.dimension)),
            Fraction(0, 1),
        )

    def trace_distance(self, other: DensityMatrix) -> float:
        """Compute trace distance D(rho, sigma) = 1/2 ||rho - sigma||_1.

        For a Hermitian difference A = rho - sigma, ||A||_1 = sum_i |lambda_i|,
        where lambda_i are the eigenvalues of A.
        """
        if self.dimension != other.dimension:
            raise QuantumIntegrityError("Dimension mismatch for trace distance")
        if self.dimension == 2:
            a = self.matrix[0][0].real - other.matrix[0][0].real
            b = self.matrix[0][1].real - other.matrix[0][1].real
            c = self.matrix[0][1].imag - other.matrix[0][1].imag
            sq_sum = a * a + b * b + c * c
            return math.sqrt(float(sq_sum))
        diff_mat = np.array(
            [
                [
                    complex(
                        float(self.matrix[i][j].real - other.matrix[i][j].real),
                        float(self.matrix[i][j].imag - other.matrix[i][j].imag),
                    )
                    for j in range(self.dimension)
                ]
                for i in range(self.dimension)
            ],
            dtype=complex,
        )
        eigvals = np.linalg.eigvalsh(diff_mat)
        return float(0.5 * np.sum(np.abs(eigvals)))

    @classmethod
    def pure_state(cls, state_vector: Sequence[object]) -> DensityMatrix:
        """Construct pure state density matrix |psi><psi| / <psi|psi>."""
        vec = [to_rational_complex(x) for x in state_vector]
        norm_sq = sum((x.abs_sq() for x in vec), Fraction(0, 1))
        if norm_sq == Fraction(0):
            raise QuantumIntegrityError("Cannot construct pure state from zero vector")
        dim = len(vec)
        mat = [
            [(vec[i] * vec[j].conjugate()) / norm_sq for j in range(dim)]
            for i in range(dim)
        ]
        return cls(mat)

    @classmethod
    def maximally_mixed(cls, dimension: int) -> DensityMatrix:
        """Construct maximally mixed state I_d / d."""
        if dimension < 1:
            raise QuantumIntegrityError("Dimension must be >= 1")
        f_dim = Fraction(1, dimension)
        mat = [
            [RationalComplex(f_dim if i == j else Fraction(0)) for j in range(dimension)]
            for i in range(dimension)
        ]
        return cls(mat)

    @classmethod
    def werner_state(cls, p: Fraction) -> DensityMatrix:
        """Construct single-qubit Werner state: p |0><0| + (1 - p) I_2 / 2."""
        p_frac = Fraction(p)
        if p_frac < Fraction(0) or p_frac > Fraction(1):
            raise QuantumIntegrityError("Werner parameter p must be in [0, 1]")
        rho_00 = (Fraction(1) + p_frac) / 2
        rho_11 = (Fraction(1) - p_frac) / 2
        mat = [
            [RationalComplex(rho_00), RationalComplex(Fraction(0))],
            [RationalComplex(Fraction(0)), RationalComplex(rho_11)],
        ]
        return cls(mat)


class QuantumChannel:
    """Completely Positive Trace-Preserving (CPTP) quantum channel via Kraus operators."""

    def __init__(
        self,
        kraus_operators: Sequence[Sequence[Sequence[object]]],
        dimension: int,
        validate: bool = True,
    ) -> None:
        self.dimension = dimension
        self.kraus: tuple[tuple[tuple[RationalComplex, ...], ...], ...] = tuple(
            tuple(tuple(to_rational_complex(val) for val in row) for row in k)
            for k in kraus_operators
        )
        if validate:
            self._validate()

    def _validate(self) -> None:
        d = self.dimension
        sum_dagger_k = [[RationalComplex(Fraction(0)) for _ in range(d)] for _ in range(d)]
        for k in self.kraus:
            for i in range(d):
                for j in range(d):
                    term = sum((k[r][i].conjugate() * k[r][j] for r in range(d)), RationalComplex(Fraction(0)))
                    sum_dagger_k[i][j] = sum_dagger_k[i][j] + term

        for i in range(d):
            for j in range(d):
                expected = RationalComplex(Fraction(1 if i == j else 0))
                if sum_dagger_k[i][j] != expected:
                    raise NonCPTPChannelError(
                        f"Kraus operators do not satisfy completeness: sum at ({i}, {j}) = {sum_dagger_k[i][j]} != {expected}"
                    )

    def is_cptp(self) -> bool:
        """Check whether channel satisfies trace preservation."""
        try:
            self._validate()
            return True
        except NonCPTPChannelError:
            return False

    def apply(self, rho: DensityMatrix) -> DensityMatrix:
        r"""Apply channel to state: E(rho) = sum_k K_k rho K_k^\dagger."""
        if rho.dimension != self.dimension:
            raise QuantumIntegrityError("State dimension does not match channel dimension")
        d = self.dimension
        out = [[RationalComplex(Fraction(0)) for _ in range(d)] for _ in range(d)]
        for k in self.kraus:
            temp = [
                [
                    sum((k[i][r] * rho.matrix[r][j] for r in range(d)), RationalComplex(Fraction(0)))
                    for j in range(d)
                ]
                for i in range(d)
            ]
            for i in range(d):
                for j in range(d):
                    term = sum(
                        (temp[i][r] * k[j][r].conjugate() for r in range(d)),
                        RationalComplex(Fraction(0)),
                    )
                    out[i][j] = out[i][j] + term
        return DensityMatrix(out, validate=True)

    def verify_observer_passivity(
        self,
        rho: DensityMatrix,
        sigma: DensityMatrix,
        tol: float = 1e-12,
    ) -> bool:
        """Verify observer passivity: D(E(rho), E(sigma)) <= D(rho, sigma) + tol.

        Parameters:
            rho: First quantum state.
            sigma: Second quantum state.
            tol: Numerical float comparison tolerance for eigenvalue computation.
        """
        dist_before = rho.trace_distance(sigma)
        e_rho = self.apply(rho)
        e_sigma = self.apply(sigma)
        dist_after = e_rho.trace_distance(e_sigma)
        return dist_after <= dist_before + tol


class TraceNormObliqueProjection:
    """Exact trace-norm (Schatten-1) oblique projection and dual witness certification."""

    @staticmethod
    def project_traceless(
        L: Sequence[Sequence[object]],
    ) -> tuple[list[list[RationalComplex]], Fraction, list[list[RationalComplex]]]:
        """Project general Hermitian operator L onto traceless subspace."""
        d = len(L)
        l_mat = [[to_rational_complex(L[i][j]) for j in range(d)] for i in range(d)]
        tr = sum((l_mat[i][i] for i in range(d)), RationalComplex(Fraction(0)))
        tr_real = tr.real

        shift = tr_real / d
        x_star = [
            [
                l_mat[i][j] - (RationalComplex(shift) if i == j else RationalComplex(Fraction(0)))
                for j in range(d)
            ]
            for i in range(d)
        ]

        phi_1 = abs(tr_real)
        sgn = Fraction(1 if tr_real > 0 else (-1 if tr_real < 0 else 0))
        w_witness = [
            [RationalComplex(sgn if i == j else Fraction(0)) for j in range(d)]
            for i in range(d)
        ]
        return x_star, phi_1, w_witness

    @staticmethod
    def project_diagonal_qubit(
        l1: Fraction,
        l2: Fraction,
    ) -> tuple[tuple[Fraction, Fraction], Fraction, tuple[Fraction, Fraction]]:
        """Project diagonal qubit operator diag(l1, l2) onto diagonal traceless subspace (sigma_z)."""
        l1_f = Fraction(l1)
        l2_f = Fraction(l2)
        mu = (l1_f - l2_f) / 2
        x_star = (mu, -mu)
        phi_1 = abs(l1_f + l2_f)
        s = Fraction(1 if (l1_f + l2_f) > 0 else (-1 if (l1_f + l2_f) < 0 else 0))
        w_witness = (s, s)
        return x_star, phi_1, w_witness


@dataclass(frozen=True)
class RP2TorsionWitness:
    """Torsion obstruction witness on the minimal 6-vertex triangulation of RP^2.

    Cross-Reference: Claim L6 (Finite Torsion Coefficients Z_p & Bockstein Homomorphism).
    Verifies:
    1. Homology over Q: H_0(Q) = Q, H_1(Q) = 0, H_2(Q) = 0.
    2. Homology over F_2: H_0(F_2) = F_2, H_1(F_2) = F_2, H_2(F_2) = F_2.
    3. Nilpotency: d_1 o d_2 = 0.
    4. Non-zero Bockstein action beta != 0 connecting H^1(RP^2; Z_2) to H^2(RP^2; Z_2)
       computed explicitly at chain level (cocycle -> lift -> coboundary / 2 -> nontrivial class).
    """
    num_vertices: int
    num_edges: int
    num_faces: int
    euler_characteristic: int
    rank_d1_q: int
    rank_d2_q: int
    h1_dim_q: int
    h2_dim_q: int
    rank_d1_f2: int
    rank_d2_f2: int
    h1_dim_f2: int
    h2_dim_f2: int
    is_nilpotent: bool
    bockstein_nonzero: bool
    generator_1_cocycle: tuple[int, ...]
    integral_coboundary: tuple[int, ...]
    bockstein_2_cocycle: tuple[int, ...]


def rank_q(mat: np.ndarray | Sequence[Sequence[Any]]) -> int:
    """Exact rational matrix rank via Gaussian elimination over fractions.Fraction."""
    if isinstance(mat, np.ndarray):
        m = [[Fraction(int(mat[i, j])) for j in range(mat.shape[1])] for i in range(mat.shape[0])]
    else:
        m = [[Fraction(x) for x in row] for row in mat]
    rows = len(m)
    cols = len(m[0]) if rows > 0 else 0
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if m[i][c] != 0:
                pivot = i
                break
        if pivot is not None:
            m[r], m[pivot] = m[pivot], m[r]
            pivot_val = m[r][c]
            for j in range(c, cols):
                m[r][j] /= pivot_val
            for i in range(rows):
                if i != r and m[i][c] != 0:
                    factor = m[i][c]
                    for j in range(c, cols):
                        m[i][j] -= factor * m[r][j]
            r += 1
    return r


def compute_rp2_torsion_witness() -> RP2TorsionWitness:
    """Compute concrete 6-vertex RP^2 triangulation torsion witness (Claim L6)."""
    # 6 vertices: 0..5, 10 triangles of minimal triangulation of RP^2
    triangles = [
        (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
        (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3),
    ]
    edges = sorted(list({tuple(sorted((t[i], t[j]))) for t in triangles for i, j in [(0, 1), (1, 2), (2, 0)]}))
    edge_index = {e: i for i, e in enumerate(edges)}

    d1 = np.zeros((6, 15), dtype=int)
    for j, (u, v) in enumerate(edges):
        d1[v, j] = 1
        d1[u, j] = -1

    d2 = np.zeros((15, 10), dtype=int)
    for k, (u, v, w) in enumerate(triangles):
        for (a, b), sgn in [((v, w), 1), ((u, w), -1), ((u, v), 1)]:
            e = tuple(sorted((a, b)))
            orientation = 1 if (a, b) == e else -1
            d2[edge_index[e], k] += sgn * orientation

    is_nilpotent = bool(np.all(d1 @ d2 == 0))
    # Exact rational matrix ranks over Q
    rank_d1_q = rank_q(d1)
    rank_d2_q = rank_q(d2)
    h1_q = 15 - rank_d1_q - rank_d2_q
    h2_q = 10 - rank_d2_q

    def rank_f2(mat: np.ndarray) -> int:
        m = (mat.copy() % 2)
        rows, cols = m.shape
        r = 0
        for c in range(cols):
            pivot = None
            for i in range(r, rows):
                if m[i, c] == 1:
                    pivot = i
                    break
            if pivot is not None:
                m[[r, pivot]] = m[[pivot, r]]
                for i in range(rows):
                    if i != r and m[i, c] == 1:
                        m[i] ^= m[r]
                r += 1
        return r

    rank_d1_f2 = rank_f2(d1)
    rank_d2_f2 = rank_f2(d2)
    h1_f2 = 15 - rank_d1_f2 - rank_d2_f2
    h2_f2 = 10 - rank_d2_f2

    # Direct chain-level Bockstein homomorphism computation:
    # Coboundary operators: delta0: C^0 -> C^1, delta1: C^1 -> C^2
    delta0 = d1.T  # 15 x 6
    delta1 = d2.T  # 10 x 15

    # 1. Concrete mod-2 1-cocycle generator c in C^1(RP^2; Z_2)
    c_gen = np.array([0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0], dtype=int)
    assert np.all((delta1 @ c_gen) % 2 == 0), "c_gen must be a mod-2 1-cocycle"
    # Verify c_gen is not a mod-2 1-coboundary (rank increase in augmented matrix over F_2)
    assert rank_f2(np.column_stack([delta0, c_gen])) > rank_f2(delta0), "c_gen must not be a coboundary"

    # 2. Integral lift c_tilde in Z^15
    c_tilde = c_gen.copy()

    # 3. Compute integral coboundary w = delta1 @ c_tilde in Z^10
    w_integral = delta1 @ c_tilde
    assert np.all(w_integral % 2 == 0), "Integral coboundary coefficients must all be even"
    # Over Q, delta1 @ c_tilde != 0, verifying c_tilde is NOT a rational cocycle
    assert not np.all(w_integral == 0), "c_tilde must not be a rational cocycle"
    # Lift c_tilde is not in im(delta0 over Q), so it is not a rational coboundary
    assert rank_q(np.column_stack([delta0, c_tilde])) > rank_d1_q, "c_tilde must not be in im(delta0) over Q"

    # 4. Divide by 2 to obtain Bockstein cochain
    b_integral = w_integral // 2
    b_mod2 = b_integral % 2

    # 5. Check that [b_mod2] is non-trivial in H^2(RP^2; Z_2) = C^2(Z_2) / im(delta1 mod 2)
    bockstein_chain_nontrivial = bool(rank_f2(np.column_stack([delta1, b_mod2])) > rank_d2_f2)

    bockstein_nonzero = bool(
        h1_f2 == 1
        and h2_f2 == 1
        and h1_q == 0
        and bockstein_chain_nontrivial
    )

    return RP2TorsionWitness(
        num_vertices=6,
        num_edges=15,
        num_faces=10,
        euler_characteristic=6 - 15 + 10,
        rank_d1_q=rank_d1_q,
        rank_d2_q=rank_d2_q,
        h1_dim_q=h1_q,
        h2_dim_q=h2_q,
        rank_d1_f2=rank_d1_f2,
        rank_d2_f2=rank_d2_f2,
        h1_dim_f2=h1_f2,
        h2_dim_f2=h2_f2,
        is_nilpotent=is_nilpotent,
        bockstein_nonzero=bockstein_nonzero,
        generator_1_cocycle=tuple(int(x) for x in c_gen),
        integral_coboundary=tuple(int(x) for x in w_integral),
        bockstein_2_cocycle=tuple(int(x) for x in b_mod2),
    )


def print_receipt() -> None:
    r = compute_worked_triangle()
    print("Paper 000 Exact Replay Receipt (§1.6 Worked Triangle Example)")
    print("-------------------------------------------------------------")
    print(f"Observed defect delta:       {r.delta}")
    print(f"Closure d1(delta):           {r.d1_delta}")
    print(f"Closure charge Gamma_2:      {r.gamma_2}")
    print(f"Primal potential f*:         {r.primal_potential}")
    print(f"Residual delta - d0(f*):     {r.primal_residual}")
    print(f"Quotient mass Phi_1 (primal): {r.phi_1_primal_bound}")
    print(f"Dual witness phi:            {r.dual_witness}")
    print(f"Dual divergence d0*(phi):    {r.dual_divergence}")
    print(f"Quotient mass Phi_1 (dual):   {r.phi_1_dual_bound}")
    print(f"Exact Duality Gap:           {r.duality_gap}")
    print(f"Closure Ratio R_cl:          {r.r_cl}")
    print(f"Operator Norm ||d1||_{{1->1}}: {r.d1_operator_norm}")
    print(f"Saturates Bound (R_cl == ||d1||): {r.saturates_bound}")
    print("STATUS: EXACT_VERIFIED")


if __name__ == "__main__":
    print_receipt()

