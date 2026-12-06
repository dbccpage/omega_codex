"""Finite null-cone clock at two independent cutoffs.

The form is ε(n, ℓ) = n + ℓ(ℓ + 1) on modes (n, ℓ, m), n >= 1, |m| <= ℓ.
One linear constraint reads a missing partner as 0. A finite stable count
is not the limiting clock form in the null-cone review.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

SOURCE_REVISION = "c216f621531ccee9e616b44c738758c76a24adf9"
IMPLEMENTATION_BASE = "b22e001fd996014edbd541f32450516130f83bb3"
ATLAS_PACKET = (
    "No Atlas SQLite database was present. The packet substitutes are "
    "6_review_for_the_authors.md lines 82-89 and GR_REVIEW_2026-11-26.md "
    "lines 343-350 at c216f62153."
)
PARTNER_A: tuple[int, int, int] = (1, 0, 0)
PARTNER_B: tuple[int, int, int] = (2, 1, 0)
ENERGY_BOUND = 4
LAMBDA = 6
OCCUPATION_CUTOFFS: tuple[int, ...] = (1, 2, 4, 8)
ANGULAR_CUTOFFS: tuple[int, ...] = (0, 1, 2, 4)


def mode_energy(mode: tuple[int, int, int]) -> int:
    """Occupation plus angular barrier. The magnetic index does not enter."""
    occupation, angular, _magnetic = mode
    return occupation + angular * (angular + 1)


def modes_in_cutoff(occupation: int, angular: int) -> tuple[tuple[int, int, int], ...]:
    """Modes with 1 <= n <= N and 0 <= ℓ <= L."""
    return tuple(
        (n_value, ell, magnetic)
        for n_value in range(1, occupation + 1)
        for ell in range(angular + 1)
        for magnetic in range(-ell, ell + 1)
    )


def sublevel_modes(bound: int) -> tuple[tuple[int, int, int], ...]:
    """Every mode with ε <= bound. The set is finite because ε >= n and ε >= ℓ(ℓ+1)."""
    found: list[tuple[int, int, int]] = []
    angular = 0
    while angular * (angular + 1) <= bound:
        room = bound - angular * (angular + 1)
        for occupation in range(1, room + 1):
            for magnetic in range(-angular, angular + 1):
                found.append((occupation, angular, magnetic))
        angular += 1
    return tuple(found)


def _constraint_active(present: set[tuple[int, int, int]]) -> bool:
    return PARTNER_A in present or PARTNER_B in present


def constrained_coordinate_count(present: set[tuple[int, int, int]]) -> int:
    """Orthonormal coordinate modes that already obey the constraint."""
    excluded = 0
    if PARTNER_A in present and PARTNER_B in present:
        excluded = 2
    elif _constraint_active(present):
        excluded = 1
    return len(present) - excluded


def projector_rank(present: set[tuple[int, int, int]]) -> int:
    """Dimension after one independent constraint, when either partner is present."""
    if not present:
        return 0
    if _constraint_active(present):
        return len(present) - 1
    return len(present)


def markov_lower_bound(count: int, energy: int, window: int) -> Fraction:
    """m (1 - E/Λ) for a nonnegative self-adjoint operator."""
    return Fraction(count) * (1 - Fraction(energy, window))


def orders_differ() -> bool:
    """Constrain-then-truncate keeps a state that truncate-then-constrain rejects."""
    large = set(modes_in_cutoff(8, 4))
    if PARTNER_A not in large or PARTNER_B not in large:
        return False
    constrained = {PARTNER_A: 1, PARTNER_B: 1}
    if constrained[PARTNER_A] != constrained[PARTNER_B]:
        return False
    truncated = {mode: value for mode, value in constrained.items() if mode[1] == 0}
    partner_b = 0 if PARTNER_B not in truncated else truncated[PARTNER_B]
    return truncated.get(PARTNER_A, 0) - partner_b != 0


@dataclass(frozen=True, slots=True)
class CutoffCell:
    """One pair of independent cutoffs."""

    occupation: int
    angular: int
    confining_count: int
    constrained_low_rank: int
    flat_count: int
    low_energy_rank: int
    markov_bound: Fraction
    bound_holds: bool


@dataclass(frozen=True, slots=True)
class NullConeClockReport:
    """What the finite cutoffs show, and what a limit would still require."""

    coefficient_field: str
    form: str
    constraint: str
    domain: str
    energy_bound: int
    spectral_window: int
    orders_differ: bool
    cells: tuple[CutoffCell, ...]
    confining_count_stabilizes: bool
    flat_count_grows: bool
    limiting_clock_form: str
    source_revision: str
    source_spans: str
    implementation_base: str
    atlas_packet: str
    authority_effect: str = "None"


def _cell(occupation: int, angular: int) -> CutoffCell:
    available = set(modes_in_cutoff(occupation, angular))
    low = {mode for mode in sublevel_modes(ENERGY_BOUND) if mode in available}
    spectral = {mode for mode in sublevel_modes(LAMBDA) if mode in available}
    rank = constrained_coordinate_count(low)
    bound = markov_lower_bound(rank, ENERGY_BOUND, LAMBDA)
    exact = projector_rank(spectral)
    flat = len(available)
    return CutoffCell(
        occupation=occupation,
        angular=angular,
        confining_count=len(low),
        constrained_low_rank=rank,
        flat_count=flat,
        low_energy_rank=exact,
        markov_bound=bound,
        bound_holds=Fraction(exact) >= bound,
    )


def null_cone_clock_report() -> NullConeClockReport:
    """Sweep occupation and angular cutoffs independently on the constrained form."""
    cells = tuple(
        _cell(occupation, angular)
        for occupation in OCCUPATION_CUTOFFS
        for angular in ANGULAR_CUTOFFS
    )
    stable = [
        cell.confining_count
        for cell in cells
        if cell.occupation >= ENERGY_BOUND and cell.angular >= 1
    ]
    flat_small = next(
        cell.flat_count for cell in cells if cell.occupation == 4 and cell.angular == 1
    )
    flat_large = next(
        cell.flat_count for cell in cells if cell.occupation == 8 and cell.angular == 4
    )
    return NullConeClockReport(
        coefficient_field="Q",
        form="ε(n, ell) = n + ell(ell + 1)",
        constraint="c_(1,0,0) - c_(2,1,0) = 0, missing modes read as 0",
        domain="finite rational combinations of modes inside the two cutoffs",
        energy_bound=ENERGY_BOUND,
        spectral_window=LAMBDA,
        orders_differ=orders_differ(),
        cells=cells,
        confining_count_stabilizes=(
            len(set(stable)) == 1 and stable[0] == len(sublevel_modes(ENERGY_BOUND))
        ),
        flat_count_grows=flat_large > flat_small,
        limiting_clock_form=(
            "These runs stabilize the sublevel set of this diagonal form once "
            "N >= 4 and L >= 1. A limiting result for the null-cone clock would need "
            "a confining bound, or an infinite orthonormal family of energy at most E, "
            "for the untruncated focusing form. Roadmap D.1 stays open. "
            "An amplitude rescaling is not a proof."
        ),
        source_revision=SOURCE_REVISION,
        source_spans="82-89 and 343-350",
        implementation_base=IMPLEMENTATION_BASE,
        atlas_packet=ATLAS_PACKET,
    )
