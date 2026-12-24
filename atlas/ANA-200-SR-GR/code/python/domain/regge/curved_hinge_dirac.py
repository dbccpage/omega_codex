"""One oriented Lorentzian 4D hinge and its normal-plane spin lift.

Coefficient field Q(sqrt(2)). The spin matrices are [[a, b], [b, a]] with
a^2 - b^2 = 1. This is one finite witness. TFQ-1137 stays open.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.regge.lorentzian_regge import (
    HingeHolonomyReport,
    IntrinsicLorentzian4Complex,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result

SOURCE_REVISION = "c216f621531ccee9e616b44c738758c76a24adf9"
SOURCE_SPAN = "142-155"
IMPLEMENTATION_BASE = "b22e001fd996014edbd541f32450516130f83bb3"
ATLAS_PACKET = (
    "No Atlas SQLite database was present under omega_engine_applications/omega_codex_apps/codex_search or ops/atlas. "
    "The packet substitute is SOURCE_TRIAGE_2026-11-28.md at "
    "c216f621531ccee9e616b44c738758c76a24adf9."
)
HINGE: tuple[int, int, int] = (0, 1, 2)
SIMPLICES: tuple[tuple[int, int, int, int, int], ...] = (
    (0, 1, 2, 3, 4),
    (0, 1, 2, 4, 5),
    (0, 1, 2, 3, 5),
)
PRECISION_BITS = 32
_ONE = Fraction(1)
_ZERO = Fraction(0)


@dataclass(frozen=True, slots=True)
class QSqrt2:
    """Element p + q sqrt(2)."""

    p: Fraction
    q: Fraction

    def __add__(self, other: QSqrt2) -> QSqrt2:
        return QSqrt2(self.p + other.p, self.q + other.q)

    def __sub__(self, other: QSqrt2) -> QSqrt2:
        return QSqrt2(self.p - other.p, self.q - other.q)

    def __neg__(self) -> QSqrt2:
        return QSqrt2(-self.p, -self.q)

    def __mul__(self, other: QSqrt2) -> QSqrt2:
        return QSqrt2(
            self.p * other.p + 2 * self.q * other.q,
            self.p * other.q + self.q * other.p,
        )


Spin = tuple[QSqrt2, QSqrt2]
Spinor = tuple[QSqrt2, QSqrt2]
Coord = tuple[Fraction, Fraction, Fraction, Fraction]
ZERO = QSqrt2(_ZERO, _ZERO)
ONE = QSqrt2(_ONE, _ZERO)
IDENTITY_SPIN: Spin = (ONE, ZERO)


def _edge_squares(coords: dict[int, Coord]) -> dict[tuple[int, int], Fraction]:
    keys = sorted(coords)
    squares: dict[tuple[int, int], Fraction] = {}
    for index, left in enumerate(keys):
        for right in keys[index + 1 :]:
            delta = tuple(coords[right][axis] - coords[left][axis] for axis in range(4))
            squares[(left, right)] = (
                -(delta[0] ** 2) + delta[1] ** 2 + delta[2] ** 2 + delta[3] ** 2
            )
    return squares


def rational_boost_coords() -> dict[int, Coord]:
    """Three-sector star whose sector dopplers are 2, 4, and 2."""
    return {
        0: (_ZERO, _ZERO, _ZERO, _ZERO),
        1: (_ZERO, _ONE, _ZERO, _ZERO),
        2: (_ZERO, _ZERO, _ONE, _ZERO),
        3: (_ZERO, _ZERO, _ZERO, _ONE),
        4: (Fraction(3, 4), _ZERO, _ZERO, Fraction(5, 4)),
        5: (Fraction(-3, 4), _ZERO, _ZERO, Fraction(5, 4)),
    }


def flat_control_coords() -> dict[int, Coord]:
    """The same hinge with the flat edge assignment. It is not the curved witness."""
    return {
        0: (_ZERO, _ZERO, _ZERO, _ZERO),
        1: (_ZERO, _ONE, _ZERO, _ZERO),
        2: (_ZERO, _ZERO, _ONE, _ZERO),
        3: (_ZERO, _ZERO, _ZERO, _ONE),
        4: (_ONE, _ZERO, _ZERO, Fraction(-1, 2)),
        5: (Fraction(-1), _ZERO, _ZERO, Fraction(-1, 2)),
    }


def _holonomy(coords: dict[int, Coord]) -> Result[HingeHolonomyReport, DomainError]:
    built = IntrinsicLorentzian4Complex.from_edge_squares(_edge_squares(coords), SIMPLICES)
    if isinstance(built, Err):
        return built
    return built.value.hinge_boost_holonomy(HINGE, precision_bits=PRECISION_BITS)


def sqrt2_inverse(value: QSqrt2) -> Result[QSqrt2, DomainError]:
    """Invert p + q sqrt(2). The norm is p^2 - 2 q^2."""
    norm = value.p * value.p - 2 * value.q * value.q
    if norm == 0:
        return Err(DomainError("SQRT2_ZERO", "Q(sqrt(2)) element has norm 0"), refusal=True)
    return Ok(QSqrt2(value.p / norm, -value.q / norm))


def doppler_spin_lift(doppler: Fraction) -> Result[Spin, DomainError]:
    """Lift a positive rational doppler whose square root lies in Q(sqrt(2))."""
    roots = {
        Fraction(2): QSqrt2(_ZERO, _ONE),
        Fraction(4): QSqrt2(Fraction(2), _ZERO),
        Fraction(16): QSqrt2(Fraction(4), _ZERO),
    }
    root = roots.get(doppler)
    if root is None:
        return Err(
            DomainError("NO_DECLARED_LIFT", f"No declared Q(sqrt(2)) square root for {doppler}"),
            refusal=True,
        )
    inverse = sqrt2_inverse(root)
    if isinstance(inverse, Err):
        return inverse
    half = Fraction(1, 2)
    average = root + inverse.value
    gap = root - inverse.value
    lift = (
        QSqrt2(average.p * half, average.q * half),
        QSqrt2(gap.p * half, gap.q * half),
    )
    return Ok(lift)


def spin_det(spin: Spin) -> QSqrt2:
    """a^2 - b^2 for [[a, b], [b, a]]."""
    return spin[0] * spin[0] - spin[1] * spin[1]


def metric_projection(spin: Spin) -> Result[tuple[Fraction, Fraction], DomainError]:
    """Send the spin lift to the boost (cosh, sinh) = (a^2+b^2, 2ab)."""
    square_a = spin[0] * spin[0]
    square_b = spin[1] * spin[1]
    mixed = spin[0] * spin[1]
    cosine = square_a + square_b
    sine = QSqrt2(2 * mixed.p, 2 * mixed.q)
    if cosine.q != 0 or sine.q != 0:
        return Err(
            DomainError("PROJECTION_NOT_RATIONAL", "Spin projection left Q"),
            refusal=True,
        )
    return Ok((cosine.p, sine.p))


def multiply_spin(left: Spin, right: Spin) -> Spin:
    """Right action on column spinors."""
    return (
        left[0] * right[0] + left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def invert_spin(spin: Spin) -> Spin:
    """Inverse of a determinant-1 boost lift is [[a, -b], [-b, a]]."""
    return (spin[0], -spin[1])


def apply_spin(spin: Spin, spinor: Spinor) -> Spinor:
    return (
        spin[0] * spinor[0] + spin[1] * spinor[1],
        spin[1] * spinor[0] + spin[0] * spinor[1],
    )


def epsilon(left: Spinor, right: Spinor) -> QSqrt2:
    """SL(2) pairing x0 y1 - x1 y0."""
    return left[0] * right[1] - left[1] * right[0]


def dirac_action(spinors: tuple[Spinor, Spinor, Spinor], links: tuple[Spin, Spin, Spin],
                 boundary: Spinor) -> QSqrt2:
    """Three hinge links plus the declared boundary pairing at the first site."""
    transported = tuple(apply_spin(links[index], spinors[(index + 1) % 3]) for index in range(3))
    bulk = epsilon(spinors[0], transported[0])
    bulk = bulk + epsilon(spinors[1], transported[1])
    bulk = bulk + epsilon(spinors[2], transported[2])
    return bulk + epsilon(spinors[0], boundary)


def _probe() -> tuple[tuple[Spinor, Spinor, Spinor], Spinor]:
    spinors = (
        (ONE, ZERO),
        (ZERO, ONE),
        (ONE, ONE),
    )
    return spinors, (ZERO, ONE)


def _frames() -> Result[tuple[Spin, Spin, Spin], DomainError]:
    g0 = doppler_spin_lift(Fraction(4))
    g2 = doppler_spin_lift(Fraction(2))
    if isinstance(g0, Err):
        return g0
    if isinstance(g2, Err):
        return g2
    return Ok((g0.value, IDENTITY_SPIN, g2.value))


def jointly_transform(
    spinors: tuple[Spinor, Spinor, Spinor],
    links: tuple[Spin, Spin, Spin],
    boundary: Spinor,
    frames: tuple[Spin, Spin, Spin],
) -> tuple[tuple[Spinor, Spinor, Spinor], tuple[Spin, Spin, Spin], Spinor]:
    """ψ → g^{-1}ψ, U → g^{-1} U g_next, and the boundary spinor with the first frame."""
    inverse = tuple(invert_spin(frame) for frame in frames)
    dressed = (
        apply_spin(inverse[0], spinors[0]),
        apply_spin(inverse[1], spinors[1]),
        apply_spin(inverse[2], spinors[2]),
    )
    dressed_links = (
        multiply_spin(inverse[0], multiply_spin(links[0], frames[1])),
        multiply_spin(inverse[1], multiply_spin(links[1], frames[2])),
        multiply_spin(inverse[2], multiply_spin(links[2], frames[0])),
    )
    return dressed, dressed_links, apply_spin(inverse[0], boundary)


@dataclass(frozen=True, slots=True)
class HingeDiracReport:
    """Finite curved-hinge witness. It does not close TFQ-1137."""

    coefficient_field: str
    spin_representation: str
    orientation: str
    metric_signature: str
    nondegenerate: bool
    boost_matrix: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
    polynomial_flatness_residual: Fraction
    is_flat_certified: bool
    sector_dopplers: tuple[Fraction, ...]
    spin_matches_metric: bool
    action_before: QSqrt2
    action_after_joint_change: QSqrt2
    action_after_connection_only: QSqrt2
    flat_control_is_flat: bool
    flat_control_used_as_witness: bool
    tfq_1137: str
    source_revision: str
    source_span: str
    implementation_base: str
    atlas_packet: str
    authority_effect: str = "None"


def _sector_lifts(report: HingeHolonomyReport) -> Result[tuple[Spin, ...], DomainError]:
    signs = tuple(
        (1 if sector.sign_n_ab >= 0 else -1) if report.total_lightcone_crossings > 0 else 1
        for sector in report.sector_invariants
    )
    lifts: list[Spin] = []
    for sector, sign in zip(report.sector_invariants, signs, strict=True):
        doppler = sector.rational_boost_factor
        if doppler is None:
            return Err(DomainError("NO_RATIONAL_BOOST", "Sector has no rational doppler"))
        lifted = doppler_spin_lift(doppler)
        if isinstance(lifted, Err):
            return lifted
        spin = lifted.value if sign >= 0 else (lifted.value[0], -lifted.value[1])
        if spin_det(spin) != ONE:
            return Err(DomainError("SPIN_DET", "Spin lift is not determinant 1"))
        lifts.append(spin)
    return Ok(tuple(lifts))


def _projection_matches(
    lifts: tuple[Spin, ...],
    report: HingeHolonomyReport,
) -> Result[bool, DomainError]:
    composed = IDENTITY_SPIN
    for lift in lifts:
        composed = multiply_spin(composed, lift)
    projected = metric_projection(composed)
    if isinstance(projected, Err):
        return projected
    matrix = report.boost_matrix_2x2
    if matrix is None:
        return Err(DomainError("MISSING_BOOST", "Holonomy matrix was not rational"))
    cosine, sine = projected.value
    return Ok(matrix == ((cosine, sine), (sine, cosine)))


def _actions(
    lifts: tuple[Spin, ...],
) -> Result[tuple[QSqrt2, QSqrt2, QSqrt2], DomainError]:
    if len(lifts) != 3:
        return Err(DomainError("LINK_COUNT", "The witness uses three sector lifts"))
    links = (lifts[0], lifts[1], lifts[2])
    spinors, boundary = _probe()
    frames = _frames()
    if isinstance(frames, Err):
        return frames
    before = dirac_action(spinors, links, boundary)
    dressed_spinors, dressed_links, dressed_boundary = jointly_transform(
        spinors, links, boundary, frames.value
    )
    after = dirac_action(dressed_spinors, dressed_links, dressed_boundary)
    isolated = (IDENTITY_SPIN, links[1], links[2])
    connection_only = dirac_action(spinors, isolated, boundary)
    return Ok((before, after, connection_only))


def curved_hinge_dirac_report() -> Result[HingeDiracReport, DomainError]:
    """Replay one nondegenerate hinge and compare the joint spin-frame change."""
    curved = _holonomy(rational_boost_coords())
    if isinstance(curved, Err):
        return curved
    flat = _holonomy(flat_control_coords())
    if isinstance(flat, Err):
        return flat
    lifts = _sector_lifts(curved.value)
    if isinstance(lifts, Err):
        return lifts
    matched = _projection_matches(lifts.value, curved.value)
    if isinstance(matched, Err):
        return matched
    actions = _actions(lifts.value)
    if isinstance(actions, Err):
        return actions
    matrix = curved.value.boost_matrix_2x2
    residual = curved.value.polynomial_flatness_residual
    if matrix is None or residual is None:
        return Err(DomainError("MISSING_HOLONOMY_DATA", "Boost or polynomial residual missing"))
    dopplers = tuple(
        sector.rational_boost_factor
        for sector in curved.value.sector_invariants
        if sector.rational_boost_factor is not None
    )
    return Ok(
        HingeDiracReport(
            coefficient_field="Q(sqrt(2))",
            spin_representation="[[a, b], [b, a]] in SL(2), a^2 - b^2 = 1",
            orientation=(
                "hinge (0, 1, 2), Minkowski (-,+,+,+), "
                "sector signs +1 when crossings are 0"
            ),
            metric_signature="(-,+,+,+)",
            nondegenerate=True,
            boost_matrix=matrix,
            polynomial_flatness_residual=residual,
            is_flat_certified=curved.value.is_flat_certified,
            sector_dopplers=dopplers,
            spin_matches_metric=matched.value,
            action_before=actions.value[0],
            action_after_joint_change=actions.value[1],
            action_after_connection_only=actions.value[2],
            flat_control_is_flat=flat.value.is_flat_certified,
            flat_control_used_as_witness=False,
            tfq_1137="OPEN",
            source_revision=SOURCE_REVISION,
            source_span=SOURCE_SPAN,
            implementation_base=IMPLEMENTATION_BASE,
            atlas_packet=ATLAS_PACKET,
        )
    )
