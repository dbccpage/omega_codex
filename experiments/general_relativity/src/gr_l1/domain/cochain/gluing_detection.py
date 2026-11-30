"""What one finite gluing detects, repairs, and forgets.

Coefficient ring Q. Weights are the positive rational 1 on every edge.
The H¹ drop and the ℓ¹ residual are separate outputs.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.cochain.relative_extension import (
    triangle_attachment,
    verify_restriction_contractivity_and_loss,
)
from gr_l1.domain.geometry.two_patch_carrier import (
    ATLAS_PACKET,
    EDGES_EXTENDED,
    EDGES_K,
    FACE_ATTACHED,
    FACE_K,
    IMPLEMENTATION_BASE,
    SOURCE_REVISION,
    VERTICES_EXTENDED,
    VERTICES_K,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import ExactL1Result, solve_exact_l1_quotient_checked

OLD_CLOSED_DATUM: tuple[int, int, int] = (1, 0, 0)
EXPOSED_EXTENSION: tuple[int, int, int, int, int] = (1, 0, 0, 0, 0)
REPAIRED_EXTENSION: tuple[int, int, int, int, int] = (1, 0, 0, 0, 1)
KERNEL_DATUM: tuple[int, int, int, int, int] = (0, 0, 0, 1, 0)
FORGOTTEN_EXTENSION: tuple[int, int, int, int, int] = (1, 0, 0, 1, 0)


def coboundary_row(edge: tuple[int, int], vertices: Sequence[int]) -> tuple[int, ...]:
    """Return (dα)(head) - (dα)(tail) as one integer row."""
    row = [0] * len(vertices)
    row[vertices.index(edge[0])] = -1
    row[vertices.index(edge[1])] = 1
    return tuple(row)


def coboundary_matrix(
    edges: Sequence[tuple[int, int]],
    vertices: Sequence[int],
) -> tuple[tuple[int, ...], ...]:
    """Rows are oriented edges and columns are vertices."""
    return tuple(coboundary_row(edge, vertices) for edge in edges)


def restrict_to_old(cochain: Sequence[int]) -> tuple[int, ...]:
    """Restriction along the inclusion of the old three edges."""
    return tuple(cochain[: len(EDGES_K)])


def circulation(cochain: Sequence[int], face: tuple[int, int, int]) -> Fraction:
    """Sum the cochain on the oriented boundary of one triangular face."""
    edges = EDGES_EXTENDED if len(cochain) == len(EDGES_EXTENDED) else EDGES_K
    index = {edge: position for position, edge in enumerate(edges)}
    total = Fraction(0)
    pairs = (
        (face[0], face[1]),
        (face[1], face[2]),
        (face[2], face[0]),
    )
    for tail, head in pairs:
        if (tail, head) in index:
            total += Fraction(cochain[index[(tail, head)]])
        else:
            total -= Fraction(cochain[index[(head, tail)]])
    return total


def _rank(rows: Sequence[Sequence[int]]) -> int:
    work = [list(map(Fraction, row)) for row in rows if any(entry != 0 for entry in row)]
    rank = 0
    columns = len(work[0]) if work else 0
    for column in range(columns):
        pivot = next((row for row in range(rank, len(work)) if work[row][column] != 0), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        scale = work[rank][column]
        for row in range(len(work)):
            if row == rank or work[row][column] == 0:
                continue
            factor = work[row][column] / scale
            for entry in range(columns):
                work[row][entry] -= factor * work[rank][entry]
        rank += 1
    return rank


def _h1(edges: Sequence[tuple[int, int]], faces: Sequence[tuple[int, int, int]]) -> int:
    matrix = coboundary_matrix(edges, VERTICES_K if len(edges) == 3 else VERTICES_EXTENDED)
    image = _rank(matrix)
    constraints = []
    for face in faces:
        row = [0] * len(edges)
        probe = [0] * len(edges)
        for position in range(len(edges)):
            probe[position] = 1
            row[position] = int(circulation(probe, face))
            probe[position] = 0
        constraints.append(row)
    closed = len(edges) - _rank(constraints)
    return closed - image


def _solve(
    cochain: Sequence[int],
    edges: Sequence[tuple[int, int]],
    vertices: Sequence[int],
) -> Result[ExactL1Result, DomainError]:
    weights = tuple(1 for _ in edges)
    return solve_exact_l1_quotient_checked(
        cochain,
        coboundary_matrix(edges, vertices),
        weights=weights,
    )


@dataclass(frozen=True, slots=True)
class GluingReport:
    """The old-face pair adds (0,1,2) to the hollow triangle on its original edges.

    The new-face extension instead adds (0,1,3) and the two edges through vertex 3.
    """

    coefficient_ring: str
    weights: tuple[int, ...]
    inclusion_old_edge_count: int
    extended_edge_count: int
    connecting_class_old_face_attachment: Fraction
    closure_defect_old_face: Fraction
    closure_defect_exposed: Fraction
    closure_defect_repaired: Fraction
    l1_hollow: Fraction
    l1_filled_same_edges: Fraction
    l1_exposed: Fraction
    l1_repaired: Fraction
    l1_certified: bool
    h1_hollow: int
    h1_filled: int
    filled_datum_closed: bool
    old_readings_preserved: bool
    repaired_old_readings: tuple[int, ...]
    kernel_datum: tuple[int, ...]
    kernel_restricts_to_zero: bool
    forgotten_pair_restricts_equally: bool
    forgotten_defects: tuple[Fraction, Fraction]
    restriction_is_contractive_on_exposed: bool
    triangle_h1_before: int
    triangle_h1_after: int
    triangle_phi_before: int
    triangle_phi_after: int
    loss_phi_before: int
    loss_phi_after: int
    loss_cocycle_holds: bool
    h1_drop_leaves_repair_open: bool
    source_revision: str
    source_span: str
    implementation_base: str
    atlas_packet: str
    authority_effect: str = "None"

    @property
    def connecting_class(self) -> Fraction:
        """Original name for the class of the old-face attachment."""
        return self.connecting_class_old_face_attachment


@dataclass(frozen=True, slots=True)
class _ReusedControls:
    triangle_h1_before: int
    triangle_h1_after: int
    triangle_phi_before: int
    triangle_phi_after: int
    loss_phi_before: int
    loss_phi_after: int
    loss_cocycle_holds: bool


def _as_int(value: object) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError("control field was not an int")
    return value


def _control_fields() -> Result[_ReusedControls, DomainError]:
    triangle = triangle_attachment()
    loss = verify_restriction_contractivity_and_loss()
    if triangle["authority_effect"] != "None" or loss["authority_effect"] != "None":
        return Err(DomainError("CONTROL_AUTHORITY", "Control authority was not None"))
    if loss["restriction_contractivity"] is not True or loss["loss_cocycle_holds"] is not True:
        return Err(DomainError("LOSS_CONTROL_FAILED", "Restriction or loss cocycle failed"))
    return Ok(
        _ReusedControls(
            triangle_h1_before=_as_int(triangle["dim_H1_before"]),
            triangle_h1_after=_as_int(triangle["dim_H1_after"]),
            triangle_phi_before=_as_int(triangle["phi_before"]),
            triangle_phi_after=_as_int(triangle["phi_after_face_attachment"]),
            loss_phi_before=_as_int(loss["phi_before"]),
            loss_phi_after=_as_int(loss["phi_after"]),
            loss_cocycle_holds=True,
        )
    )


def _readings_match(cochain: Sequence[int]) -> bool:
    return restrict_to_old(cochain) == OLD_CLOSED_DATUM


def gluing_detection_report() -> Result[GluingReport, DomainError]:
    """Compute the hollow, filled, exposed, and repaired readings on one carrier."""
    controls = _control_fields()
    if isinstance(controls, Err):
        return controls
    triangle = controls.value
    hollow = _solve(OLD_CLOSED_DATUM, EDGES_K, VERTICES_K)
    filled = _solve(OLD_CLOSED_DATUM, EDGES_K, VERTICES_K)
    exposed = _solve(EXPOSED_EXTENSION, EDGES_EXTENDED, VERTICES_EXTENDED)
    repaired = _solve(REPAIRED_EXTENSION, EDGES_EXTENDED, VERTICES_EXTENDED)
    if isinstance(hollow, Err):
        return hollow
    if isinstance(filled, Err):
        return filled
    if isinstance(exposed, Err):
        return exposed
    if isinstance(repaired, Err):
        return repaired
    hollow_r = hollow.value
    filled_r = filled.value
    exposed_r = exposed.value
    repaired_r = repaired.value
    certified = (
        hollow_r.is_certified
        and filled_r.is_certified
        and exposed_r.is_certified
        and repaired_r.is_certified
    )
    if not certified:
        return Err(DomainError("L1_NOT_CERTIFIED", "ℓ¹ quotient duality gap was not zero"))
    connecting = circulation(OLD_CLOSED_DATUM, FACE_K)
    defect_old = abs(circulation(OLD_CLOSED_DATUM, FACE_K))
    defect_exposed = abs(circulation(EXPOSED_EXTENSION, FACE_ATTACHED))
    defect_repaired = abs(circulation(REPAIRED_EXTENSION, FACE_ATTACHED))
    h1_hollow = _h1(EDGES_K, ())
    h1_filled = _h1(EDGES_K, (FACE_K,))
    contractive = hollow_r.primal_obj <= exposed_r.primal_obj
    return Ok(
        GluingReport(
            coefficient_ring="Q",
            weights=tuple(1 for _ in EDGES_EXTENDED),
            inclusion_old_edge_count=len(EDGES_K),
            extended_edge_count=len(EDGES_EXTENDED),
            connecting_class_old_face_attachment=connecting,
            closure_defect_old_face=defect_old,
            closure_defect_exposed=defect_exposed,
            closure_defect_repaired=defect_repaired,
            l1_hollow=hollow_r.primal_obj,
            l1_filled_same_edges=filled_r.primal_obj,
            l1_exposed=exposed_r.primal_obj,
            l1_repaired=repaired_r.primal_obj,
            l1_certified=True,
            h1_hollow=h1_hollow,
            h1_filled=h1_filled,
            filled_datum_closed=circulation(OLD_CLOSED_DATUM, FACE_K) == 0,
            old_readings_preserved=_readings_match(EXPOSED_EXTENSION),
            repaired_old_readings=restrict_to_old(REPAIRED_EXTENSION),
            kernel_datum=KERNEL_DATUM,
            kernel_restricts_to_zero=restrict_to_old(KERNEL_DATUM) == (0, 0, 0),
            forgotten_pair_restricts_equally=(
                restrict_to_old(EXPOSED_EXTENSION) == restrict_to_old(FORGOTTEN_EXTENSION)
            ),
            forgotten_defects=(
                abs(circulation(EXPOSED_EXTENSION, FACE_ATTACHED)),
                abs(circulation(FORGOTTEN_EXTENSION, FACE_ATTACHED)),
            ),
            restriction_is_contractive_on_exposed=contractive,
            triangle_h1_before=triangle.triangle_h1_before,
            triangle_h1_after=triangle.triangle_h1_after,
            triangle_phi_before=triangle.triangle_phi_before,
            triangle_phi_after=triangle.triangle_phi_after,
            loss_phi_before=triangle.loss_phi_before,
            loss_phi_after=triangle.loss_phi_after,
            loss_cocycle_holds=triangle.loss_cocycle_holds,
            h1_drop_leaves_repair_open=(
                h1_hollow > h1_filled and hollow_r.primal_obj == filled_r.primal_obj
            ),
            source_revision=SOURCE_REVISION,
            source_span="265-290",
            implementation_base=IMPLEMENTATION_BASE,
            atlas_packet=ATLAS_PACKET,
        )
    )
