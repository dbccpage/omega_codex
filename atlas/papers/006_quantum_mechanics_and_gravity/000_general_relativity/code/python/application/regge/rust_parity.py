"""Pure exact-rational parity verifiers for Rust physics crates in gr_l1.application.

Imports ONLY gr_l1.domain.* (zero gr_l1.infrastructure imports).
Preserves TFQ-1137 explicitly OPEN.
AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.cochain.dual_certificate import verify_exact_primal_dual_certificate
from gr_l1.domain.geometry.higher_simplex_assembly import (
    SimplexComplex,
    boundary_operators,
    verify_nilpotency,
)
from gr_l1.domain.ports import (
    ExactQuotientPort,
    LorentzBoostParityReceipt,
    RaveraDfmPillar9Receipt,
    Regge4DReceipt,
    ReggeDeficitHolonomyReceipt,
    SimplicialDynamicsReceipt,
    SpinStructureReceipt,
)
from gr_l1.domain.regge.freudenthal_bianchi import ordered_dual_cell_bianchi_word
from gr_l1.domain.regge.lorentz_norm import (
    lorentz_boost_matrix,
    lorentz_homogeneous_norm_witness,
    verify_so3_frame_matrix,
)
from gr_l1.domain.regge.metric_returns import spin_lift_test
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import ExactL1Result, solve_exact_l1_quotient_checked

_MAX_SPIN_CELLS = 16
_MAX_SPIN_FACES = 4096


@dataclass(frozen=True, slots=True)
class Regge4DParityReport:
    """Parity verification report for omega_general_relativity::regge_4d."""

    s4_vertices: int
    s4_pentatopes: int
    s4_euler_characteristic: int
    orthogonal_signed_volume: Fraction
    orthogonal_volume_squared: Fraction
    freudenthal_children: int
    freudenthal_volume_sum: Fraction
    all_hinges_simple: bool
    all_tetra_closures_vanish: bool
    d3_d4_nilpotent: bool
    pythagorean_holonomy_identity: bool
    authority_effect: str = "None"


@dataclass(frozen=True, slots=True)
class ReggeHolonomyParityReport:
    """Parity verification report for regge_deficit_holonomy and simplicial_dynamics."""

    deficit_receipt: ReggeDeficitHolonomyReceipt
    bivector_boundary_zero: bool
    cayley_so3_orthogonal: bool
    cayley_so4_orthogonal: bool
    noncommuting_so4_word_identity: bool
    qm122_gravity_verified: bool
    authority_effect: str = "None"


@dataclass(frozen=True, slots=True)
class CartanReggeParityReport:
    """Parity verification report for tfqm_ravera_dfm Pillar 9."""

    boost_group_law_holds: bool
    metric_compatible: bool
    substantial_plane_trace: Fraction
    substantial_holonomy_trace: Fraction
    bianchi_3cell_holds: bool
    tfq_1137_status: str
    errata_2026_10_21_respected: bool
    authority_effect: str = "None"


@dataclass(frozen=True, slots=True)
class SpinStructureParityReport:
    """Parity verification report for F_2 cellular Stiefel-Whitney w_2 spin lifts."""

    receipt: SpinStructureReceipt
    spin2_baseline_order: int
    exhaustive_lift_match: bool | None  # None when enumeration was skipped.
    authority_effect: str = "None"


@dataclass(frozen=True, slots=True)
class LorentzBoostParityReport:
    """Parity verification report for Class III(b) Gram excess and Thomas-Wigner checks."""

    receipt: LorentzBoostParityReceipt
    null_frame_eigenvalues_match: bool
    twin_clock_direct_tau: Fraction
    twin_clock_detour_tau: Fraction
    authority_effect: str = "None"


class ExactLpQuotientAdapter:
    """Concrete ExactQuotientPort adapter delegating to solve_exact_l1_quotient_checked."""

    def solve_exact_l1_quotient(
        self,
        omega: Sequence[Fraction],
        d0: Sequence[Sequence[Fraction]],
    ) -> Result[ExactL1Result, DomainError]:
        return solve_exact_l1_quotient_checked(omega, d0)


def verify_exact_quotient_port_parity(
    port: ExactQuotientPort,
    omega: Sequence[Fraction],
    d0: Sequence[Sequence[Fraction]],
) -> Result[ExactL1Result, DomainError]:
    """Replay the unweighted port certificate on the caller's exact problem."""
    requested_omega = tuple(omega)
    requested_d0 = tuple(tuple(row) for row in d0)
    res = port.solve_exact_l1_quotient(requested_omega, requested_d0)
    if isinstance(res, Err):
        return res
    out = res.value
    scalars = (out.primal_obj, out.dual_obj, out.duality_gap)
    vectors: tuple[tuple[Fraction, ...], ...] = (
        out.primal_alpha, out.primal_residual, out.dual_witness,
    )
    if out.weights is not None:
        vectors = (*vectors, out.weights)
    if not all(isinstance(value, Fraction) for value in scalars) or not all(
        isinstance(vector, tuple) and all(isinstance(value, Fraction) for value in vector)
        for vector in vectors
    ):
        return Err(
            DomainError(
                "EXACT_QUOTIENT_CERTIFICATE_MISMATCH",
                "Port result must contain exact Fraction scalars and tuples",
            ),
            refusal=True,
        )
    cert = verify_exact_primal_dual_certificate(
        requested_d0, requested_omega, out.primal_alpha, out.dual_witness,
    )
    if isinstance(cert, Err):
        return cert
    residual = tuple(
        value - sum((a * x for a, x in zip(row, out.primal_alpha, strict=True)), Fraction(0))
        for value, row in zip(requested_omega, requested_d0, strict=True)
    )
    reported = (
        out.primal_obj, out.dual_obj, out.duality_gap, out.primal_residual, out.authority_effect,
    )
    expected = (cert.value, cert.value, Fraction(0), residual, "None")
    if (reported != expected or out.is_certified is not True
            or out.is_closed is not (cert.value == 0)
            or out.weights not in (None, (Fraction(1),) * len(requested_omega))):
        return Err(
            DomainError(
                "EXACT_QUOTIENT_CERTIFICATE_MISMATCH",
                "Port result fields disagree with replay of the requested unweighted problem",
            ),
            refusal=True,
        )
    return Ok(out)


# ---- Exact Q linear-algebra helpers -----------------------------------------------------------


def _mat_eye(n: int) -> list[list[Fraction]]:
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]


def _mat_mul(
    a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    return [
        [
            sum((x * y for x, y in zip(row, col, strict=True)), Fraction(0))
            for col in zip(*b, strict=True)
        ]
        for row in a
    ]


def _mat_t(a: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [list(col) for col in zip(*a, strict=True)]


def _mat_add(
    a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    return [[x + y for x, y in zip(ar, br, strict=True)] for ar, br in zip(a, b, strict=True)]


def _mat_sub(
    a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    return [[x - y for x, y in zip(ar, br, strict=True)] for ar, br in zip(a, b, strict=True)]


def _mat_scale(a: Sequence[Sequence[Fraction]], s: Fraction) -> list[list[Fraction]]:
    return [[s * x for x in row] for row in a]


def _mat_trace(a: Sequence[Sequence[Fraction]]) -> Fraction:
    return sum((a[i][i] for i in range(len(a))), Fraction(0))


def _mat_det(matrix: Sequence[Sequence[Fraction]]) -> Fraction:
    n = len(matrix)
    work = [[Fraction(val) for val in row] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        pivot_row = next((r for r in range(col, n) if work[r][col] != 0), None)
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != col:
            work[col], work[pivot_row] = work[pivot_row], work[col]
            det = -det
        pivot = work[col][col]
        det *= pivot
        for r in range(col + 1, n):
            factor = work[r][col] / pivot
            if factor != 0:
                for c in range(col, n):
                    work[r][c] -= factor * work[col][c]
    return det


def _mat_inv(matrix: Sequence[Sequence[Fraction]]) -> Result[list[list[Fraction]], DomainError]:
    n = len(matrix)
    aug = [
        [Fraction(val) for val in matrix[i]] + [Fraction(int(i == j)) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        pivot_row = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if pivot_row is None:
            return Err(DomainError("SINGULAR_MATRIX", "Matrix is singular over Q"), refusal=True)
        if pivot_row != col:
            aug[col], aug[pivot_row] = aug[pivot_row], aug[col]
        pivot = aug[col][col]
        aug[col] = [val / pivot for val in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[col][c] for c in range(2 * n)]
    return Ok([row[n:] for row in aug])


def _is_orthogonal(mat: Sequence[Sequence[Fraction]]) -> bool:
    return _mat_mul(_mat_t(mat), mat) == _mat_eye(len(mat))


# ---- 1. Regge 4D parity ----------------------------------------------------------------------


def _build_5cube_s4_boundary() -> tuple[int, int, int]:
    pentatopes: list[tuple[int, ...]] = []
    for axis in range(5):
        free = [c for c in range(5) if c != axis]
        for bit in (0, 1):
            for perm in itertools.permutations(free):
                pt = [0, 0, 0, 0, 0]
                pt[axis] = bit
                verts = [sum(pt[i] << i for i in range(5))]
                for step in perm:
                    pt[step] = 1
                    verts.append(sum(pt[i] << i for i in range(5)))
                pentatopes.append(tuple(sorted(verts)))
    cells_by_dim = [
        {c for p in pentatopes for c in itertools.combinations(p, k + 1)} for k in range(5)
    ]
    chi = sum(((-1) ** k) * len(cells_by_dim[k]) for k in range(5))
    return len(cells_by_dim[0]), len(pentatopes), chi


def _signed_volume_4(coords: Sequence[Sequence[Fraction]]) -> Fraction:
    rows = [[coords[i][k] - coords[0][k] for k in range(4)] for i in range(1, 5)]
    return _mat_det(rows) / Fraction(24)


def _freudenthal_paths_4d() -> list[tuple[tuple[int, int, int, int], ...]]:
    def inside(pt: Sequence[int]) -> bool:
        return 0 <= pt[3] <= pt[2] <= pt[1] <= pt[0] <= 2

    paths: list[tuple[tuple[int, int, int, int], ...]] = []
    perms = list(itertools.permutations(range(4)))
    for start in itertools.product(range(3), repeat=4):
        if not inside(start):
            continue
        for perm in perms:
            cur = list(start)
            path: list[tuple[int, int, int, int]] = [
                (cur[0], cur[1], cur[2], cur[3])
            ]
            ok = True
            for axis in perm:
                cur[axis] += 1
                if not inside(cur):
                    ok = False
                    break
                path.append((cur[0], cur[1], cur[2], cur[3]))
            if ok:
                paths.append(tuple(path))
    return paths


def _barycentric_map(
    parent: Sequence[Sequence[Fraction]],
    point: tuple[int, int, int, int],
) -> list[Fraction]:
    p = [Fraction(v) for v in point]
    two = Fraction(2)
    lambdas = [
        Fraction(1) - p[0] / two,
        (p[0] - p[1]) / two,
        (p[1] - p[2]) / two,
        (p[2] - p[3]) / two,
        p[3] / two,
    ]
    return [
        sum((lambdas[v] * parent[v][c] for v in range(5)), Fraction(0))
        for c in range(4)
    ]


def _verify_freudenthal_16_refinement(
    parent: Sequence[Sequence[Fraction]],
) -> tuple[int, Fraction]:
    parent_vol = _signed_volume_4(parent)
    paths = _freudenthal_paths_4d()
    total_vol = Fraction(0)
    for path in paths:
        child = [_barycentric_map(parent, pt) for pt in path]
        vol = _signed_volume_4(child)
        if vol == 0:
            return len(paths), Fraction(0)
        if vol * parent_vol < 0:
            child[0], child[1] = child[1], child[0]
            vol = _signed_volume_4(child)
        total_vol += vol
    return len(paths), total_vol


def _wedge_half_bivector(
    coords: Sequence[Sequence[Fraction]], tri: tuple[int, int, int]
) -> list[list[Fraction]]:
    u = [coords[tri[1]][k] - coords[tri[0]][k] for k in range(4)]
    v = [coords[tri[2]][k] - coords[tri[0]][k] for k in range(4)]
    return [
        [(u[a] * v[b] - u[b] * v[a]) / Fraction(2) for b in range(4)]
        for a in range(4)
    ]


def _pfaffian_4d(biv: Sequence[Sequence[Fraction]]) -> Fraction:
    return (
        biv[0][1] * biv[2][3]
        - biv[0][2] * biv[1][3]
        + biv[0][3] * biv[1][2]
    )


def _check_pentatope_simplicity_and_closure(
    coords: Sequence[Sequence[Fraction]],
) -> tuple[bool, bool, bool]:
    simple = all(
        _pfaffian_4d(_wedge_half_bivector(coords, tri)) == 0
        for tri in itertools.combinations(range(5), 3)
    )
    closure_ok = True
    for omit_t in range(5):
        tet = [v for v in range(5) if v != omit_t]
        acc = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        for omit_f in range(4):
            tri = (
                tet[0 if omit_f > 0 else 1],
                tet[1 if omit_f > 1 else 2],
                tet[2 if omit_f > 2 else 3],
            )
            sign = Fraction(1 if omit_f % 2 == 0 else -1)
            acc = _mat_add(acc, _mat_scale(_wedge_half_bivector(coords, tri), sign))
        if any(entry != 0 for row in acc for entry in row):
            closure_ok = False
    cpx = SimplexComplex(
        vertices=[0, 1, 2, 3, 4],
        cells={
            0: [(i,) for i in range(5)],
            1: list(itertools.combinations(range(5), 2)),
            2: list(itertools.combinations(range(5), 3)),
            3: list(itertools.combinations(range(5), 4)),
            4: [(0, 1, 2, 3, 4)],
        },
        max_dim=4,
    )
    ops = boundary_operators(cpx)
    d3_d4_ok = verify_nilpotency(ops[3], ops[4])
    return simple, closure_ok, d3_d4_ok


def verify_regge_4d_domain_parity(
    receipt: Regge4DReceipt,
) -> Result[Regge4DParityReport, DomainError]:
    """Replay the single-cell, topology count, refinement volume and holonomy fixtures.

    The other Rust flags are recorded terms required to hold in the supplied
    receipt. They do not become independently replayed properties of this report.
    """
    if (receipt.authority_effect != "None" or receipt.float_arithmetic is not False
            or receipt.scalar != "BigRational"):
        return Err(
            DomainError("AUTHORITY_OR_EXACTNESS_VIOLATION", "Receipt failed authority/exactness"),
            refusal=True,
        )
    if receipt.classical_regge_action != "not_evaluated_transcendental_deficit":
        return Err(
            DomainError("UNEXPECTED_ACTION_CLAIM", "classical_regge_action claim changed"),
            refusal=True,
        )
    ortho_coords = [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    signed_vol = _signed_volume_4(ortho_coords)
    vol_sq = signed_vol * signed_vol
    verts, pents, chi = _build_5cube_s4_boundary()
    child_count, ref_vol_sum = _verify_freudenthal_16_refinement(ortho_coords)
    simple_ok, closure_ok, d3_d4_ok = _check_pentatope_simplicity_and_closure(ortho_coords)
    r345 = [
        [Fraction(3, 5), Fraction(-4, 5), Fraction(0), Fraction(0)],
        [Fraction(4, 5), Fraction(3, 5), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    i4 = _mat_eye(4)
    hol_res = ordered_dual_cell_bianchi_word([i4, i4], [r345, r345], [1, -1])
    if isinstance(hol_res, Err):
        return hol_res
    hol_id = bool(hol_res.value["is_identity"])
    matches = (
        verts == receipt.closed_s4_vertices
        and pents == receipt.closed_s4_pentatopes
        and chi == receipt.closed_s4_euler_characteristic
        and signed_vol == receipt.orthogonal_pentatope.signed_volume
        and vol_sq == receipt.orthogonal_pentatope.volume_squared
        and receipt.orthogonal_pentatope.euler_characteristic == 1
        and receipt.orthogonal_pentatope.nondegenerate is (signed_vol != 0)
        and simple_ok and receipt.orthogonal_pentatope.simple is simple_ok
        and closure_ok and receipt.orthogonal_pentatope.closure is closure_ok
        and d3_d4_ok
        and child_count == receipt.refinement_children
        and ref_vol_sum == signed_vol and receipt.refinement_volume_conserved is True
        and hol_id and receipt.holonomy_identity is hol_id
    )
    recorded_flags = (
        receipt.closed_s4_closure,
        receipt.closed_s4_nondegenerate,
        receipt.closed_s4_simple,
        receipt.refinement_defect_bound_holds,
        receipt.manufactured_bound_accepts,
        receipt.manufactured_bound_rejects,
    )
    if (not all(flag is True for flag in recorded_flags)
            or receipt.flat_einstein_hilbert != 0 or receipt.refinement_flat_proxy != 0):
        return Err(
            DomainError("REGGE_4D_PARITY_MISMATCH", "Recorded Regge 4D terms failed"),
            refusal=True,
        )
    if not matches:
        return Err(
            DomainError(
                "REGGE_4D_PARITY_MISMATCH",
                "Independent Python parity disagrees with Rust",
            ),
            refusal=True,
        )
    return Ok(
        Regge4DParityReport(
            s4_vertices=verts,
            s4_pentatopes=pents,
            s4_euler_characteristic=chi,
            orthogonal_signed_volume=signed_vol,
            orthogonal_volume_squared=vol_sq,
            freudenthal_children=child_count,
            freudenthal_volume_sum=ref_vol_sum,
            all_hinges_simple=simple_ok,
            all_tetra_closures_vanish=closure_ok,
            d3_d4_nilpotent=d3_d4_ok,
            pythagorean_holonomy_identity=hol_id,
        )
    )


# ---- 2. regge_deficit_holonomy + simplicial_dynamics parity ---------------------------------


def _cayley_transform_q(
    skew: Sequence[Sequence[Fraction]], tau: Fraction
) -> Result[list[list[Fraction]], DomainError]:
    n = len(skew)
    for i in range(n):
        for j in range(n):
            if skew[i][j] != -skew[j][i]:
                return Err(DomainError("NOT_SKEW", "Cayley input is not skew-symmetric"), True)
    ident = _mat_eye(n)
    scaled = _mat_scale(skew, tau)
    inv_res = _mat_inv(_mat_add(ident, scaled))
    if isinstance(inv_res, Err):
        return inv_res
    return Ok(_mat_mul(_mat_sub(ident, scaled), inv_res.value))


def _verify_simplex_bivector_bianchi() -> bool:
    pos = [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    defects = {
        tri: Fraction(sum(tri) + 1, 7) for tri in itertools.combinations(range(5), 3)
    }
    boundary_sum = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for omit_t in range(5):
        tet = [v for v in range(5) if v != omit_t]
        t_sign = Fraction(1 if omit_t % 2 == 0 else -1)
        tet_sum = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        for omit_f in range(4):
            tri = (
                tet[0 if omit_f > 0 else 1],
                tet[1 if omit_f > 1 else 2],
                tet[2 if omit_f > 2 else 3],
            )
            f_sign = Fraction(1 if omit_f % 2 == 0 else -1)
            biv = _wedge_half_bivector(pos, tri)
            tet_sum = _mat_add(tet_sum, _mat_scale(biv, f_sign * defects[tri]))
        boundary_sum = _mat_add(boundary_sum, _mat_scale(tet_sum, t_sign))
    return all(entry == 0 for row in boundary_sum for entry in row)


def _check_noncommuting_so4_boundary_word() -> Result[bool, DomainError]:
    r_xy = [
        [Fraction(3, 5), Fraction(-4, 5), Fraction(0), Fraction(0)],
        [Fraction(4, 5), Fraction(3, 5), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    r_yz = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(5, 13), Fraction(-12, 13), Fraction(0)],
        [Fraction(0), Fraction(12, 13), Fraction(5, 13), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    if _mat_mul(r_xy, r_yz) == _mat_mul(r_yz, r_xy):
        return Err(
            DomainError("TEST_CONTROL_ERROR", "Expected non-commuting SO(4, Q) generators"),
            refusal=True,
        )
    i4 = _mat_eye(4)
    res = ordered_dual_cell_bianchi_word(
        [i4, r_xy, r_xy, i4],
        [r_xy, r_yz, r_yz, r_xy],
        [1, 1, -1, -1],
    )
    if isinstance(res, Err):
        return res
    return Ok(bool(res.value["is_identity"]))


def _check_qm122_receipt_flags(
    simplicial_receipt: SimplicialDynamicsReceipt | None,
) -> Result[bool, DomainError]:
    if simplicial_receipt is None:
        return Ok(False)
    checks = (
        simplicial_receipt.authority_effect == "None",
        simplicial_receipt.global_force_zero,
        simplicial_receipt.global_torque_zero,
        simplicial_receipt.four_dimensional_conservation,
        simplicial_receipt.angular_momentum_conservation,
        simplicial_receipt.regge_boundary_nilpotency,
        simplicial_receipt.four_dimensional_tetrad,
        simplicial_receipt.connections_isometric,
        simplicial_receipt.boundary_area_preserved,
        simplicial_receipt.master_nonnegative,
        simplicial_receipt.scalar_anomaly_definition,
        simplicial_receipt.evolution_isometric,
    )
    if not all(checks):
        return Err(
            DomainError("SIMPLICIAL_DYNAMICS_PARITY_FAILED", "SimplicialDynamicsReceipt failed"),
            refusal=True,
        )
    return Ok(True)


def verify_regge_deficit_holonomy_and_simplicial_parity(
    dihedral_turns: Sequence[Fraction] | None = None,
    simplicial_receipt: SimplicialDynamicsReceipt | None = None,
) -> Result[ReggeHolonomyParityReport, DomainError]:
    """Verify Q/Z hinge turns, d_2*d_1=0, SO(4,Q) word, bivector Bianchi, and Cayley SO(n)."""
    turns = (
        (Fraction(1, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5))
        if dihedral_turns is None
        else tuple(dihedral_turns)
    )
    if len(turns) < 3 or any(t <= 0 or t >= Fraction(1, 2) for t in turns):
        return Err(
            DomainError("INVALID_DIHEDRAL_TURNS", "Turns must be >= 3 values strictly in (0, 1/2)"),
            refusal=True,
        )
    deficit_turn = Fraction(1) - sum(turns, Fraction(0))

    cpx = SimplexComplex(
        vertices=[0, 1, 2, 3],
        cells={
            0: [(i,) for i in range(4)],
            1: list(itertools.combinations(range(4), 2)),
            2: list(itertools.combinations(range(4), 3)),
            3: [(0, 1, 2, 3)],
        },
        max_dim=3,
    )
    ops = boundary_operators(cpx)
    d2_d1_ok = verify_nilpotency(ops[1], ops[2]) and verify_nilpotency(ops[2], ops[3])
    # Single 3-simplex boundary c3 = [1]: sum of signed face deficits (1 - 1 + 1 - 1) = 0 in Z
    boundary_turn_trivial = ((ops[2] @ ops[3])[:, 0] == 0).all()
    word_res = _check_noncommuting_so4_boundary_word()
    if isinstance(word_res, Err):
        return word_res
    bivector_ok = _verify_simplex_bivector_bianchi()

    skew3 = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    c3_res = _cayley_transform_q(skew3, Fraction(1, 2))
    if isinstance(c3_res, Err):
        return c3_res
    skew4 = _wedge_half_bivector(
        [
            [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        ],
        (0, 1, 2),
    )
    c4_res = _cayley_transform_q(skew4, Fraction(1, 2))
    if isinstance(c4_res, Err):
        return c4_res
    so3_ok = _is_orthogonal(c3_res.value) and _mat_det(c3_res.value) == 1
    so4_ok = _is_orthogonal(c4_res.value) and _mat_det(c4_res.value) == 1
    qm122_res = _check_qm122_receipt_flags(simplicial_receipt)
    if isinstance(qm122_res, Err):
        return qm122_res

    all_ok = (
        d2_d1_ok
        and boundary_turn_trivial
        and word_res.value
        and bivector_ok
        and so3_ok
        and so4_ok
    )
    if not all_ok:
        return Err(
            DomainError(
                "REGGE_HOLONOMY_PARITY_FAILED",
                "Holonomy or bivector Bianchi check failed",
            ),
            refusal=True,
        )
    receipt = ReggeDeficitHolonomyReceipt(
        hinge_count=1,
        dihedral_turns=turns,
        deficit_turn=deficit_turn,
        d2_d1_nilpotent=d2_d1_ok,
        boundary_turn_trivial=bool(boundary_turn_trivial),
        so4_word_is_identity=word_res.value,
    )
    return Ok(
        ReggeHolonomyParityReport(
            deficit_receipt=receipt,
            bivector_boundary_zero=bivector_ok,
            cayley_so3_orthogonal=so3_ok,
            cayley_so4_orthogonal=so4_ok,
            noncommuting_so4_word_identity=word_res.value,
            qm122_gravity_verified=qm122_res.value,
        )
    )


# ---- 3. tfqm_ravera_dfm Pillar 9 parity ------------------------------------------------------


def _minkowski_eta4() -> list[list[Fraction]]:
    return [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1)],
    ]


def _boost_x4(beta: Fraction) -> list[list[Fraction]]:
    den = Fraction(1) - beta * beta
    ch = (Fraction(1) + beta * beta) / den
    sh = (Fraction(2) * beta) / den
    mat = _mat_eye(4)
    mat[0][0] = ch
    mat[0][1] = sh
    mat[1][0] = sh
    mat[1][1] = ch
    return mat


def _rot_yz4(c: Fraction, s: Fraction) -> list[list[Fraction]]:
    mat = _mat_eye(4)
    mat[2][2] = c
    mat[2][3] = -s
    mat[3][2] = s
    mat[3][3] = c
    return mat


def _dfm_tetrad_fixtures() -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    e0 = _mat_eye(4)
    e0[0][0] = Fraction(2)
    e0[0][1] = Fraction(1, 2)
    e0[1][1] = Fraction(3, 2)
    e0[2][3] = Fraction(1, 3)
    e1 = _mat_eye(4)
    e1[0][0] = Fraction(3, 2)
    e1[1][0] = Fraction(1, 3)
    e1[1][1] = Fraction(2)
    e1[3][2] = Fraction(-1, 2)
    return e0, e1


@dataclass(frozen=True, slots=True)
class _DfmGeometryChecks:
    metric_invariant: bool
    connection_invariant: bool
    metric_compatible: bool
    artificial_identity: bool
    dressed_trace_matches: bool
    bianchi_holds: bool
    plane_trace: Fraction
    holonomy_trace: Fraction


def _verify_dfm_connection_and_bianchi(
    eta: Sequence[Sequence[Fraction]],
    e0: Sequence[Sequence[Fraction]],
    e1: Sequence[Sequence[Fraction]],
    e0_inv: Sequence[Sequence[Fraction]],
) -> Result[_DfmGeometryChecks, DomainError]:
    l0 = _mat_mul(_boost_x4(Fraction(1, 3)), _rot_yz4(Fraction(3, 5), Fraction(4, 5)))
    l1 = _mat_mul(_boost_x4(Fraction(-2, 5)), _rot_yz4(Fraction(5, 13), Fraction(12, 13)))
    l2 = _boost_x4(Fraction(3, 5))
    l0_inv_res, l1_inv_res, l2_inv_res = _mat_inv(l0), _mat_inv(l1), _mat_inv(l2)
    if isinstance(l0_inv_res, Err) or isinstance(l1_inv_res, Err) or isinstance(l2_inv_res, Err):
        return Err(DomainError("SINGULAR_LORENTZ_FRAME", "Gauge frame inversion failed"), True)
    l0_inv, l1_inv, l2_inv = l0_inv_res.value, l1_inv_res.value, l2_inv_res.value

    e0g = _mat_mul(l0, e0)
    e1g = _mat_mul(l1, e1)
    g0 = _mat_mul(_mat_t(e0), _mat_mul(eta, e0))
    g1 = _mat_mul(_mat_t(e1), _mat_mul(eta, e1))
    metric_inv = (
        g0 == _mat_mul(_mat_t(e0g), _mat_mul(eta, e0g))
        and g1 == _mat_mul(_mat_t(e1g), _mat_mul(eta, e1g))
    )
    om = _boost_x4(Fraction(1, 2))
    gam = _mat_mul(e0_inv, _mat_mul(om, e1))
    e0g_inv_res = _mat_inv(e0g)
    if isinstance(e0g_inv_res, Err):
        return e0g_inv_res
    om_g = _mat_mul(l0, _mat_mul(om, l1_inv))
    gam_g = _mat_mul(e0g_inv_res.value, _mat_mul(om_g, e1g))
    compatible = _mat_mul(_mat_t(gam), _mat_mul(g0, gam)) == g1

    h_art = _mat_mul(
        _mat_mul(l0, l1_inv),
        _mat_mul(_mat_mul(l1, l2_inv), _mat_mul(l2, l0_inv)),
    )
    h_sub = _mat_mul(
        _boost_x4(Fraction(1, 2)),
        _mat_mul(_boost_x4(Fraction(1, 3)), _boost_x4(Fraction(-1, 3))),
    )
    h_sub_d = _mat_mul(e0_inv, _mat_mul(h_sub, e0))
    tr_plane = h_sub[0][0] + h_sub[1][1]
    tr_sub = _mat_trace(h_sub)
    h1 = _mat_mul(e0_inv, _mat_mul(_mat_mul(l0, l1_inv), e0))
    h2 = _mat_mul(e0_inv, _mat_mul(_mat_mul(l1, l2_inv), e0))
    h3 = _mat_mul(e0_inv, _mat_mul(_mat_mul(l2, l0_inv), e0))
    id4 = _mat_eye(4)
    return Ok(_DfmGeometryChecks(
        metric_invariant=metric_inv,
        connection_invariant=gam == gam_g,
        metric_compatible=compatible,
        artificial_identity=h_art == id4,
        dressed_trace_matches=_mat_trace(h_sub_d) == tr_sub,
        bianchi_holds=_mat_mul(h1, _mat_mul(h2, h3)) == id4 and h1 != id4,
        plane_trace=tr_plane,
        holonomy_trace=tr_sub,
    ))


def verify_cartan_regge_dfm_parity(
    receipt: RaveraDfmPillar9Receipt,
) -> Result[CartanReggeParityReport, DomainError]:
    """Verify Pillar 9 Cartan-Regge tetrad DFM parity while keeping TFQ-1137 OPEN."""
    if receipt.tfq_1137_open is not True or receipt.tfq_1137_status != "OPEN":
        return Err(
            DomainError(
                "TFQ_1137_FENCE_VIOLATION",
                "TFQ-1137 must remain explicitly OPEN under 2026-10-21 errata",
            ),
            refusal=True,
        )
    if receipt.authority_effect != "None":
        return Err(
            DomainError("AUTHORITY_EFFECT_VIOLATION", "authority_effect must be 'None'"),
            refusal=True,
        )
    eta = _minkowski_eta4()
    b1, b2 = Fraction(1, 3), Fraction(1, 2)
    b_add = (b1 + b2) / (Fraction(1) + b1 * b2)
    lam1, lam2, lam_add = _boost_x4(b1), _boost_x4(b2), _boost_x4(b_add)
    preserves_eta = _mat_mul(_mat_t(lam1), _mat_mul(eta, lam1)) == eta
    group_ok = _mat_mul(lam1, lam2) == lam_add
    e0, e1 = _dfm_tetrad_fixtures()
    e0_inv_res = _mat_inv(e0)
    if isinstance(e0_inv_res, Err):
        return e0_inv_res
    conn_res = _verify_dfm_connection_and_bianchi(eta, e0, e1, e0_inv_res.value)
    if isinstance(conn_res, Err):
        return conn_res
    checks = conn_res.value
    compared_flags = (
        (preserves_eta, receipt.boost_preserves_minkowski_metric),
        (group_ok, receipt.boost_velocity_addition_group_law_holds),
        (checks.metric_invariant, receipt.induced_spacetime_metric_lorentz_invariant),
        (checks.connection_invariant, receipt.dressed_levi_civita_connection_lorentz_invariant),
        (checks.metric_compatible, receipt.dressed_connection_metric_compatible),
        (checks.artificial_identity, receipt.artificial_hinge_holonomy_is_identity),
        (checks.dressed_trace_matches, receipt.substantial_hinge_dressed_trace_matches_spin_trace),
        (checks.bianchi_holds, receipt.discrete_bianchi_identity_holds_around_3cell),
    )
    matches = (
        all(actual and stated is True for actual, stated in compared_flags)
        and checks.plane_trace == receipt.substantial_hinge_boost_plane_trace
        and checks.holonomy_trace == receipt.substantial_hinge_holonomy_trace
        # The dossier records the other pillars. This verifier replays Pillar 9.
        and receipt.all_nine_pillars_pass is True
    )
    if not matches:
        return Err(
            DomainError("CARTAN_REGGE_PARITY_MISMATCH", "Pillar 9 parity check failed"),
            refusal=True,
        )
    return Ok(
        CartanReggeParityReport(
            boost_group_law_holds=group_ok,
            metric_compatible=checks.metric_compatible,
            substantial_plane_trace=checks.plane_trace,
            substantial_holonomy_trace=checks.holonomy_trace,
            bianchi_3cell_holds=checks.bianchi_holds,
            tfq_1137_status="OPEN",
            errata_2026_10_21_respected=True,
        )
    )


# ---- 4. spin_structure_obstruction parity ----------------------------------------------------


def _rational_sqrt(val: Fraction) -> Fraction | None:
    if val < 0:
        return None
    if val == 0:
        return Fraction(0)
    rn = math.isqrt(val.numerator)
    rd = math.isqrt(val.denominator)
    if rn * rn == val.numerator and rd * rd == val.denominator:
        return Fraction(rn, rd)
    return None


def _lift_so3_to_unit_quaternion(
    rot: Sequence[Sequence[Fraction]],
) -> Result[tuple[Fraction, Fraction, Fraction, Fraction], DomainError]:
    tr = rot[0][0] + rot[1][1] + rot[2][2]
    s2 = Fraction(1) + tr
    if s2 > 0:
        r = _rational_sqrt(s2)
        if r is None:
            return Err(DomainError("NO_RATIONAL_SPIN_LIFT", "1 + tr(R) is non-square"), True)
        two_r = Fraction(2) * r
        return Ok(
            (
                r / Fraction(2),
                (rot[2][1] - rot[1][2]) / two_r,
                (rot[0][2] - rot[2][0]) / two_r,
                (rot[1][0] - rot[0][1]) / two_r,
            )
        )
    # 180-degree rotation: w = 0, pick diagonal entry != -1
    for k in range(3):
        comp_sq = (Fraction(1) + rot[k][k]) / Fraction(2)
        if comp_sq > 0:
            rk = _rational_sqrt(comp_sq)
            if rk is None:
                return Err(DomainError("NO_RATIONAL_SPIN_LIFT", "Half-turn lift non-square"), True)
            vals = [Fraction(0), Fraction(0), Fraction(0)]
            vals[k] = rk
            for j in range(3):
                if j != k:
                    vals[j] = rot[k][j] / (Fraction(2) * rk)
            return Ok((Fraction(0), vals[0], vals[1], vals[2]))
    return Err(DomainError("NO_RATIONAL_SPIN_LIFT", "Cannot lift SO(3) matrix"), True)


def _quat_mul(
    a: tuple[Fraction, Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return (
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    )


def _quat_conj(
    q: tuple[Fraction, Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    return (q[0], -q[1], -q[2], -q[3])


def _validate_complex_walks(
    vertex_count: int,
    edges: Sequence[tuple[int, int]],
    faces: Sequence[Sequence[tuple[int, bool]]],
) -> Result[list[int], DomainError]:
    if vertex_count <= 0 or vertex_count > _MAX_SPIN_CELLS or len(edges) > _MAX_SPIN_CELLS:
        return Err(DomainError("SPIN_COMPLEX_TOO_LARGE", "Exceeds MAX_CELLS=16"), refusal=True)
    if len(faces) > _MAX_SPIN_FACES:
        return Err(DomainError("SPIN_COMPLEX_TOO_LARGE", "Exceeds max face count"), refusal=True)
    for idx, (u, v) in enumerate(edges):
        if not (0 <= u < vertex_count and 0 <= v < vertex_count):
            return Err(DomainError("VERTEX_OUT_OF_RANGE", f"Edge {idx} endpoint invalid"), True)
    parities: list[int] = []
    for f_idx, walk in enumerate(faces):
        if not walk:
            return Err(DomainError("EMPTY_FACE", f"Face {f_idx} is empty"), refusal=True)
        mask = 0
        ends: list[tuple[int, int]] = []
        for edge, forward in walk:
            if not (0 <= edge < len(edges)):
                return Err(DomainError("EDGE_OUT_OF_RANGE", f"Face {f_idx} bad edge"), True)
            u, v = edges[edge]
            ends.append((u, v) if forward else (v, u))
            mask ^= 1 << edge
        if any(ends[i][1] != ends[(i + 1) % len(ends)][0] for i in range(len(ends))):
            return Err(DomainError("BROKEN_WALK", f"Face {f_idx} walk is not closed"), refusal=True)
        parities.append(mask)
    return Ok(parities)


def _f2_rank(rows: Sequence[int], width: int) -> int:
    work = list(rows)
    rank = 0
    for col in range(width):
        bit = 1 << col
        pivot = next((r for r in range(rank, len(work)) if work[r] & bit), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        for r in range(len(work)):
            if r != rank and (work[r] & bit):
                work[r] ^= work[rank]
        rank += 1
    return rank


def _f2_solve_coboundary(
    edge_count: int,
    parities: Sequence[int],
    obstruction_bits: Sequence[bool],
    edges: Sequence[tuple[int, int]],
    vertex_count: int,
) -> tuple[bool, int, int]:
    aug_rows = [
        parities[f] | ((1 << edge_count) if obstruction_bits[f] else 0)
        for f in range(len(parities))
    ]
    work = list(aug_rows)
    rank_d1 = 0
    for col in range(edge_count):
        bit = 1 << col
        pivot = next((r for r in range(rank_d1, len(work)) if work[r] & bit), None)
        if pivot is None:
            continue
        work[rank_d1], work[pivot] = work[pivot], work[rank_d1]
        for r in range(len(work)):
            if r != rank_d1 and (work[r] & bit):
                work[r] ^= work[rank_d1]
        rank_d1 += 1
    inconsistent = any((row & ((1 << edge_count) - 1)) == 0 and (row >> edge_count) for row in work)
    if inconsistent:
        return False, 0, 0
    flat_lifts = 1 << (edge_count - rank_d1)
    d0_rows = [
        ((1 << u) ^ (1 << v)) if u != v else 0 for u, v in edges
    ]
    rank_d0 = _f2_rank(d0_rows, vertex_count)
    gauge_classes = 1 << max(0, (edge_count - rank_d1) - rank_d0)
    return True, flat_lifts, gauge_classes


def _check_flat_faces_and_lifts(
    faces: Sequence[Sequence[tuple[int, bool]]],
    rotations_q: Sequence[list[list[Fraction]]],
) -> Result[tuple[bool, ...], DomainError]:
    ident3 = _mat_eye(3)
    for f_idx, walk in enumerate(faces):
        hol = ident3
        for edge, forward in walk:
            step = rotations_q[edge] if forward else _mat_t(rotations_q[edge])
            hol = _mat_mul(step, hol)
        if hol != ident3:
            return Err(DomainError("CURVED_FACE", f"Face {f_idx} holonomy != I_3"), refusal=True)
    lifts: list[tuple[Fraction, Fraction, Fraction, Fraction]] = []
    for rot in rotations_q:
        lift_res = _lift_so3_to_unit_quaternion(rot)
        if isinstance(lift_res, Err):
            return lift_res
        lifts.append(lift_res.value)
    obs: list[bool] = []
    q_one = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    q_neg = (Fraction(-1), Fraction(0), Fraction(0), Fraction(0))
    for walk in faces:
        acc = q_one
        for edge, forward in walk:
            step_q = lifts[edge] if forward else _quat_conj(lifts[edge])
            acc = _quat_mul(step_q, acc)
        obs.append(acc == q_neg)
    return Ok(tuple(obs))


def verify_spin_structure_obstruction_parity(
    vertex_count: int,
    edges: Sequence[tuple[int, int]],
    faces: Sequence[Sequence[tuple[int, bool]]],
    rotations: Sequence[Sequence[Sequence[object]]],
    expected_receipt: SpinStructureReceipt | None = None,
) -> Result[SpinStructureParityReport, DomainError]:
    """Verify cellular F_2 w_2 obstruction and flat SU(2) spin lifts on finite 2-complex."""
    if len(rotations) != len(edges):
        return Err(DomainError("ROTATION_COUNT_MISMATCH", "len(rotations) != len(edges)"), True)
    walk_res = _validate_complex_walks(vertex_count, edges, faces)
    if isinstance(walk_res, Err):
        return walk_res
    parities = walk_res.value
    rotations_q: list[list[list[Fraction]]] = []
    for rot in rotations:
        chk = verify_so3_frame_matrix(rot)
        if isinstance(chk, Err):
            return chk
        raw_mat = chk.value["matrix"]
        if not isinstance(raw_mat, list):
            return Err(DomainError("INVALID_SO3", "Expected SO(3) matrix list"), refusal=True)
        rotations_q.append([[Fraction(str(x)) for x in row] for row in raw_mat])

    obs_res = _check_flat_faces_and_lifts(faces, rotations_q)
    if isinstance(obs_res, Err):
        return obs_res
    obstruction_bits = obs_res.value
    solvable, flat_lifts, gauge_classes = _f2_solve_coboundary(
        len(edges), parities, obstruction_bits, edges, vertex_count
    )
    obs_mask = [1 if b else 0 for b in obstruction_bits]
    exhaustive_ok = None
    if len(edges) <= 12:
        brute_count = sum(
            1
            for mask in range(1 << len(edges))
            if all(
                ((mask & parities[f]).bit_count() & 1) == obs_mask[f]
                for f in range(len(faces))
            )
        )
        exhaustive_ok = brute_count == flat_lifts
    receipt = SpinStructureReceipt(
        vertex_count=vertex_count,
        edge_count=len(edges),
        face_count=len(faces),
        obstruction_bits=obstruction_bits,
        flat_lift_count=flat_lifts,
        gauge_class_count=gauge_classes,
        has_spin_structure=solvable,
    )
    if expected_receipt is not None and receipt != expected_receipt:
        return Err(
            DomainError("SPIN_STRUCTURE_PARITY_MISMATCH", "SpinStructureReceipt mismatch"),
            refusal=True,
        )
    spin2_order = int(str(spin_lift_test()["spin_order"]))
    if exhaustive_ok is False or spin2_order != 4:
        return Err(DomainError("SPIN_PARITY_FAILED", "Exhaustive lift or Spin(2) mismatch"), True)
    return Ok(
        SpinStructureParityReport(
            receipt=receipt,
            spin2_baseline_order=spin2_order,
            exhaustive_lift_match=exhaustive_ok,
        )
    )


def verify_default_spin_structure_parity_witnesses() -> Result[
    tuple[SpinStructureParityReport, SpinStructureParityReport], DomainError
]:
    """Verify both a liftable 3-edge triangle and an obstructed flat T^2 SO(3) bundle."""
    i3 = _mat_eye(3)
    liftable = verify_spin_structure_obstruction_parity(
        vertex_count=3,
        edges=[(0, 1), (1, 2), (2, 0)],
        faces=[[(0, True), (1, True), (2, True)]],
        rotations=[i3, i3, i3],
    )
    if isinstance(liftable, Err):
        return liftable
    rx = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1)],
    ]
    ry = [
        [Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-1)],
    ]
    obstructed = verify_spin_structure_obstruction_parity(
        vertex_count=1,
        edges=[(0, 0), (0, 0)],
        faces=[[(0, True), (1, True), (0, False), (1, False)]],
        rotations=[rx, ry],
    )
    if isinstance(obstructed, Err):
        return obstructed
    if (
        not liftable.value.receipt.has_spin_structure
        or obstructed.value.receipt.has_spin_structure
    ):
        return Err(
            DomainError("SPIN_WITNESS_FAILURE", "Expected liftable=True and obstructed=False"),
            refusal=True,
        )
    return Ok((liftable.value, obstructed.value))


# ---- 5. Lorentz boost Class III(b) + Thomas-Wigner parity -----------------------------------


def _boost_3d_hyperboloid(gamma: Fraction, wx: Fraction, wy: Fraction) -> list[list[Fraction]]:
    w = [wx, wy]
    denom = gamma + Fraction(1)
    out = _mat_eye(3)
    out[0][0] = gamma
    for i in range(2):
        out[0][i + 1] = w[i]
        out[i + 1][0] = w[i]
        for j in range(2):
            out[i + 1][j + 1] = Fraction(int(i == j)) + (w[i] * w[j]) / denom
    return out


def _thomas_wigner_perpendicular(r: Fraction) -> Result[tuple[Fraction, Fraction], DomainError]:
    gamma = (r + Fraction(1) / r) / Fraction(2)
    w_mag = (r - Fraction(1) / r) / Fraction(2)
    bx = _boost_3d_hyperboloid(gamma, w_mag, Fraction(0))
    by = _boost_3d_hyperboloid(gamma, Fraction(0), w_mag)
    prod = _mat_mul(bx, by)
    b_polar = _boost_3d_hyperboloid(prod[0][0], prod[1][0], prod[2][0])
    b_inv_res = _mat_inv(b_polar)
    if isinstance(b_inv_res, Err):
        return b_inv_res
    rot = _mat_mul(b_inv_res.value, prod)
    cos_w = rot[1][1]
    sin_w = rot[2][1]
    if cos_w * cos_w + sin_w * sin_w != 1:
        return Err(DomainError("WIGNER_NON_ORTHOGONAL", "cos^2 + sin^2 != 1"), refusal=True)
    return Ok((cos_w, abs(sin_w)))


def _verify_class_iii_b_betas(
    betas: tuple[Fraction, ...],
) -> Result[tuple[Fraction, ...], DomainError]:
    eta = _minkowski_eta4()
    i4 = _mat_eye(4)
    excesses: list[Fraction] = []
    for beta in betas:
        den = Fraction(1) - beta * beta
        lam = _boost_x4(beta)
        if _mat_mul(_mat_t(lam), _mat_mul(eta, lam)) != eta:
            return Err(DomainError("MINKOWSKI_FORM_BROKEN", f"eta broken at beta={beta}"), True)
        gram = _mat_mul(_mat_t(lam), lam)
        if gram == i4:
            return Err(DomainError("GRAM_UNEXPECTEDLY_ID", f"Gram == I_4 at beta={beta}"), True)
        excess = _mat_trace(gram) - Fraction(4)
        expected = (Fraction(4) * beta / den) ** 2
        if excess != expected or excess <= 0:
            return Err(DomainError("GRAM_EXCESS_MISMATCH", f"Excess mismatch at beta={beta}"), True)
        null_res = lorentz_boost_matrix((Fraction(1) + beta) / (Fraction(1) - beta), dimension=4)
        if isinstance(null_res, Err):
            return null_res
        t_val = (Fraction(1) + beta) / (Fraction(1) - beta)
        if lam[0][0] + lam[0][1] != t_val or null_res.value[0][0] != t_val:
            return Err(DomainError("NULL_BOOST_MISMATCH", "Eigenvalue mismatch"), refusal=True)
        excesses.append(excess)
    return Ok(tuple(excesses))


def _verify_twin_clock_3_5() -> tuple[Fraction, Fraction]:
    def boost35(pt: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        t, x = pt
        return (
            (Fraction(5) * t - Fraction(3) * x) / Fraction(4),
            (Fraction(5) * x - Fraction(3) * t) / Fraction(4),
        )

    direct = ((Fraction(0), Fraction(0)), (Fraction(10), Fraction(0)))
    detour = ((Fraction(0), Fraction(0)), (Fraction(5), Fraction(3)), (Fraction(10), Fraction(0)))
    b_direct = tuple(boost35(p) for p in direct)
    b_detour = tuple(boost35(p) for p in detour)
    d_t = b_direct[1][0] - b_direct[0][0]
    d_x = b_direct[1][1] - b_direct[0][1]
    direct_sq = d_t * d_t - d_x * d_x
    detour_legs = [
        (b_detour[k + 1][0] - b_detour[k][0]) ** 2 - (b_detour[k + 1][1] - b_detour[k][1]) ** 2
        for k in range(2)
    ]
    if direct_sq != 100 or detour_legs != [Fraction(16), Fraction(16)]:
        return Fraction(0), Fraction(0)
    return Fraction(10), Fraction(8)


def verify_lorentz_boost_and_gram_excess_parity(
    expected_receipt: LorentzBoostParityReceipt | None = None,
) -> Result[LorentzBoostParityReport, DomainError]:
    """Verify Class III(b) Gram trace excess, null-frame boosts, twin clock, and Wigner rotation."""
    betas = (Fraction(1, 2), Fraction(1, 3), Fraction(2, 3), Fraction(3, 5))
    excess_res = _verify_class_iii_b_betas(betas)
    if isinstance(excess_res, Err):
        return excess_res
    wigner_res = _thomas_wigner_perpendicular(Fraction(2))
    if isinstance(wigner_res, Err):
        return wigner_res
    cos_w, sin_w = wigner_res.value
    if cos_w != Fraction(40, 41) or sin_w != Fraction(9, 41):
        return Err(
            DomainError("WIGNER_PARITY_MISMATCH", f"Got cos={cos_w}, sin={sin_w}"),
            refusal=True,
        )
    # 2D rapidity r=2 power sequence (k=1..10): none equals I_2
    b2 = _boost_3d_hyperboloid(Fraction(5, 4), Fraction(3, 4), Fraction(0))
    b2_2x2 = [[b2[0][0], b2[0][1]], [b2[1][0], b2[1][1]]]
    cur = _mat_eye(2)
    id2 = _mat_eye(2)
    for _ in range(10):
        cur = _mat_mul(cur, b2_2x2)
        if cur == id2:
            return Err(DomainError("BOOST_FINITE_ORDER", "Unexpected finite boost order"), True)
    kx = [[Fraction(int((i, j) in ((0, 1), (1, 0)))) for j in range(4)] for i in range(4)]
    jz = [
        [Fraction(-1 if (i, j) == (1, 2) else int((i, j) == (2, 1))) for j in range(4)]
        for i in range(4)
    ]
    tr_kx2 = _mat_trace(_mat_mul(kx, kx))
    tr_jz2 = _mat_trace(_mat_mul(jz, jz))
    norm_witness = lorentz_homogeneous_norm_witness()
    tau_dir, tau_det = _verify_twin_clock_3_5()
    if tr_kx2 != 2 or tr_jz2 != -2 or norm_witness["checks_passed"] != 2 or tau_dir != 10:
        return Err(DomainError("LORENTZ_PARITY_FAILED", "Killing/null/clock check failed"), True)
    receipt = LorentzBoostParityReceipt(
        rapidity_ratio=Fraction(2),
        boost_trace=_mat_trace(b2_2x2),
        finite_order=None,
        power_count=10,
        checked_betas=betas,
        gram_excess_values=excess_res.value,
        thomas_wigner_cosine=cos_w,
        thomas_wigner_sine=sin_w,
        killing_boost_sq_trace=tr_kx2,
        killing_rot_sq_trace=tr_jz2,
    )
    if expected_receipt is not None and receipt != expected_receipt:
        return Err(
            DomainError("LORENTZ_RECEIPT_MISMATCH", "LorentzBoostParityReceipt mismatch"),
            refusal=True,
        )
    return Ok(
        LorentzBoostParityReport(
            receipt=receipt,
            null_frame_eigenvalues_match=True,
            twin_clock_direct_tau=tau_dir,
            twin_clock_detour_tau=tau_det,
        )
    )


__all__ = [
    "CartanReggeParityReport",
    "ExactLpQuotientAdapter",
    "LorentzBoostParityReport",
    "Regge4DParityReport",
    "ReggeHolonomyParityReport",
    "SpinStructureParityReport",
    "verify_cartan_regge_dfm_parity",
    "verify_default_spin_structure_parity_witnesses",
    "verify_exact_quotient_port_parity",
    "verify_lorentz_boost_and_gram_excess_parity",
    "verify_regge_4d_domain_parity",
    "verify_regge_deficit_holonomy_and_simplicial_parity",
    "verify_spin_structure_obstruction_parity",
]
