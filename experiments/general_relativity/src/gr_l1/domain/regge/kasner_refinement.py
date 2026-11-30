"""Kasner slab at three meshes, away from the singularity.

The stencils compare scalar profiles. The analytic Kasner metric at t=1
has Ricci zero and Kretschmann 64/27. The interior deficit counts triangles.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.cochain.relative_extension import lattice_anisotropy
from gr_l1.domain.regge.kasner import curved_vacuum_test
from gr_l1.domain.result import DomainError, Err, Ok, Result

SOURCE_REVISION = "c216f621531ccee9e616b44c738758c76a24adf9"
SOURCE_SPAN = "316-328"
IMPLEMENTATION_BASE = "b22e001fd996014edbd541f32450516130f83bb3"
ATLAS_PACKET = (
    "The Kasner review packet at 78ab00381c includes the same benchmark as "
    "GR_REVIEW_2026-11-26.md lines 316-328 at c216f62153."
)
MESHES: tuple[int, ...] = (2, 4, 8)
GRID = 1024
MAX_SWEEPS = 40
BOUNDARY_BITS = 20
SAMPLE_BITS = 16
RHS = Fraction(10, 9)
SLAB_START = Fraction(1)
SLAB_END = Fraction(2)


def cube_root_enclosure(target: Fraction, bits: int) -> tuple[Fraction, Fraction]:
    """Return (lo, hi) with lo^3 <= target <= hi^3 after ``bits`` bisections."""
    if target < 0:
        raise ValueError("cube root enclosure requires a nonnegative target")
    low = Fraction(0)
    high = Fraction(1)
    while high * high * high <= target:
        high *= 2
    for _ in range(bits):
        mid = (low + high) / 2
        if mid * mid * mid < target:
            low = mid
        else:
            high = mid
    return low, high


def scale_enclosure(time: Fraction, bits: int) -> tuple[Fraction, Fraction]:
    """Certified enclosure of t^{-2/3}, whose cube is t^{-2}."""
    return cube_root_enclosure(1 / (time * time), bits)


def fixed_right_boundary() -> tuple[Fraction, Fraction, Fraction]:
    """One rational boundary inside the enclosure of 2^{-2/3}, shared by every mesh."""
    low, high = scale_enclosure(SLAB_END, BOUNDARY_BITS)
    return low, high, low


def _cell_stencil_source(left: Fraction, right: Fraction) -> Fraction:
    return RHS * (left ** 4 + right ** 4) / 2


def second_difference_residual(
    left: Fraction,
    mid: Fraction,
    right: Fraction,
    step: Fraction,
    mode: str,
) -> Fraction:
    """Scalar profile stencil. ``node`` evaluates u^4 at the site; ``cell`` averages neighbors."""
    kinetic = (left - 2 * mid + right) / (step * step)
    if mode == "node":
        source = RHS * mid ** 4
    elif mode == "cell":
        source = _cell_stencil_source(left, right)
    else:
        raise ValueError(mode)
    return kinetic - source


def _choose_numerator(left: Fraction, right: Fraction, step: Fraction, mode: str) -> int:
    low = 0
    high = 2 * GRID
    while low + 1 < high:
        mid = (low + high) // 2
        value = second_difference_residual(left, Fraction(mid, GRID), right, step, mode)
        if value > 0:
            low = mid
        else:
            high = mid
    at_low = second_difference_residual(left, Fraction(low, GRID), right, step, mode)
    at_high = second_difference_residual(left, Fraction(high, GRID), right, step, mode)
    if abs(at_low) <= abs(at_high):
        return low
    return high


def _sweep(values: list[Fraction], step: Fraction, mode: str) -> list[Fraction]:
    updated = list(values)
    last = len(updated) - 1
    for index in range(1, last):
        numerator = _choose_numerator(updated[index - 1], updated[index + 1], step, mode)
        updated[index] = Fraction(numerator, GRID)
    return updated


def solve_interior(mesh: int, mode: str, boundary: Fraction) -> tuple[Fraction, ...]:
    """Fix u(1)=1 and u(2)=boundary. Replace each interior sample by its grid root."""
    step = Fraction(1, mesh)
    values = [SLAB_START] + [SLAB_START] * (mesh - 1) + [boundary]
    seen: list[tuple[Fraction, ...]] = []
    best = tuple(values)
    best_residual = _max_residual(best, step, mode)
    for _ in range(MAX_SWEEPS):
        current = tuple(values)
        if current in seen:
            break
        seen.append(current)
        values = _sweep(values, step, mode)
        candidate = tuple(values)
        residual = _max_residual(candidate, step, mode)
        if residual < best_residual:
            best = candidate
            best_residual = residual
    return best


def _max_residual(values: tuple[Fraction, ...], step: Fraction, mode: str) -> Fraction:
    mesh = len(values) - 1
    return max(
        abs(
            second_difference_residual(
                values[index - 1], values[index], values[index + 1], step, mode
            )
        )
        for index in range(1, mesh)
    )


def interior_deficit(mesh: int, orientation: str) -> int:
    """Sum of (6 - triangle count) on interior vertices of one diagonal orientation."""
    counts = {(row, col): 0 for row in range(mesh + 1) for col in range(mesh + 1)}
    for row in range(mesh):
        for col in range(mesh):
            if orientation == "slash":
                triangles = (
                    ((row, col), (row + 1, col), (row + 1, col + 1)),
                    ((row, col), (row + 1, col + 1), (row, col + 1)),
                )
            else:
                triangles = (
                    ((row, col), (row + 1, col), (row, col + 1)),
                    ((row + 1, col), (row + 1, col + 1), (row, col + 1)),
                )
            for triangle in triangles:
                for vertex in triangle:
                    counts[vertex] += 1
    total = 0
    for row in range(1, mesh):
        for col in range(1, mesh):
            total += 6 - counts[(row, col)]
    return total


def _interval_gap(value: Fraction, low: Fraction, high: Fraction) -> Fraction:
    if value < low:
        return low - value
    if value > high:
        return value - high
    return Fraction(0)


@dataclass(frozen=True, slots=True)
class MeshLevel:
    """Solved samples and sampled enclosures on one mesh."""

    mesh: int
    node_solution: tuple[Fraction, ...]
    cell_solution: tuple[Fraction, ...]
    sampled_low: tuple[Fraction, ...]
    sampled_high: tuple[Fraction, ...]
    node_max_residual: Fraction
    cell_max_residual: Fraction
    node_sampled_residual: Fraction
    cell_sampled_residual: Fraction
    node_midpoint_profile_source: Fraction
    cell_midpoint_profile_source: Fraction
    cell_stencil_source: Fraction
    node_geometric_error: Fraction
    cell_geometric_error: Fraction
    solution_gap: Fraction
    slash_deficit: int
    backslash_deficit: int

    @property
    def node_curvature_source(self) -> Fraction:
        """Original name for the node solution's midpoint profile source."""
        return self.node_midpoint_profile_source

    @property
    def cell_curvature_source(self) -> Fraction:
        """Original name for the cell solution's midpoint profile source."""
        return self.cell_midpoint_profile_source


@dataclass(frozen=True, slots=True)
class KasnerRefinementReport:
    """Three meshes. Continuum convergence is not claimed."""

    exponents: tuple[str, str, str]
    slab: tuple[Fraction, Fraction]
    ricci_zero_at_t1: bool
    kretschmann_at_t1: str
    boundary_low: Fraction
    boundary_high: Fraction
    fixed_boundary: Fraction
    grid_denominator: int
    max_sweeps: int
    levels: tuple[MeshLevel, ...]
    axis_stencil_energy: str
    rotated_stencil_energy: str
    solution_gap_persists: bool
    deficit_discrepancy_persists: bool
    anisotropy_persists: bool
    scope: str
    source_revision: str
    source_span: str
    implementation_base: str
    atlas_packet: str
    authority_effect: str = "None"


def _sampled_bounds(mesh: int) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    lows: list[Fraction] = []
    highs: list[Fraction] = []
    for index in range(mesh + 1):
        time = SLAB_START + Fraction(index, mesh)
        low, high = scale_enclosure(time, SAMPLE_BITS)
        lows.append(low)
        highs.append(high)
    return tuple(lows), tuple(highs)


def _level(mesh: int, boundary: Fraction) -> MeshLevel:
    step = Fraction(1, mesh)
    node = solve_interior(mesh, "node", boundary)
    cell = solve_interior(mesh, "cell", boundary)
    sampled_low, sampled_high = _sampled_bounds(mesh)
    middle = mesh // 2
    node_error = max(
        _interval_gap(node[index], sampled_low[index], sampled_high[index])
        for index in range(1, mesh)
    )
    cell_error = max(
        _interval_gap(cell[index], sampled_low[index], sampled_high[index])
        for index in range(1, mesh)
    )
    gap = max(abs(left - right) for left, right in zip(node, cell, strict=True))
    return MeshLevel(
        mesh=mesh,
        node_solution=node,
        cell_solution=cell,
        sampled_low=sampled_low,
        sampled_high=sampled_high,
        node_max_residual=_max_residual(node, step, "node"),
        cell_max_residual=_max_residual(cell, step, "cell"),
        node_sampled_residual=_max_residual(sampled_low, step, "node"),
        cell_sampled_residual=_max_residual(sampled_low, step, "cell"),
        node_midpoint_profile_source=RHS * node[middle] ** 4,
        cell_midpoint_profile_source=RHS * cell[middle] ** 4,
        cell_stencil_source=_cell_stencil_source(cell[middle - 1], cell[middle + 1]),
        node_geometric_error=node_error,
        cell_geometric_error=cell_error,
        solution_gap=gap,
        slash_deficit=interior_deficit(mesh, "slash"),
        backslash_deficit=interior_deficit(mesh, "backslash"),
    )


def _ricci_is_zero(table: object) -> bool:
    if not isinstance(table, list):
        return False
    for row in table:
        if not isinstance(row, list) or any(entry != "0" for entry in row):
            return False
    return len(table) == 4


def kasner_refinement_report() -> Result[KasnerRefinementReport, DomainError]:
    """Compare two Kasner profile stencils and count interior triangle deficits."""
    jet = curved_vacuum_test()
    if jet["kretschmann"] != "64/27" or not _ricci_is_zero(jet["ricci"]):
        return Err(DomainError("KASNER_REFERENCE", "t=1 Ricci or Kretschmann reference changed"))
    low, high, boundary = fixed_right_boundary()
    if not low ** 3 <= Fraction(1, 4) <= high ** 3:
        return Err(DomainError("BOUNDARY_ENCLOSURE", "2^{-2/3} enclosure failed"))
    levels = tuple(_level(mesh, boundary) for mesh in MESHES)
    anisotropy = lattice_anisotropy()
    rows = anisotropy["rows"]
    if not isinstance(rows, list) or any(
        not isinstance(row, dict)
        or row.get("axis_energy") != "1"
        or row.get("rotated_energy") != "7/5"
        for row in rows
    ):
        return Err(DomainError("ANISOTROPY_CONTROL", "Stencil energies were not 1 and 7/5"))
    gaps = tuple(level.solution_gap > 0 for level in levels)
    deficits = tuple(level.slash_deficit == level.backslash_deficit == 0 for level in levels)
    scope = (
        "Meshes 2, 4, and 8 on [1, 2] compare node and cell approximations to "
        "the scalar equation u''=(10/9)u^4 satisfied by the Kasner profile u=t^(-2/3). "
        "On this equation Ricci flatness also requires (u')^2=(4/9)u^5. "
        "Checking that constraint on the mesh states remains open. The slash and "
        "backslash deficits count interior triangles. The unreduced 4D hinge-deficit "
        "solve and continuum convergence remain open."
    )
    return Ok(
        KasnerRefinementReport(
            exponents=("2/3", "2/3", "-1/3"),
            slab=(SLAB_START, SLAB_END),
            ricci_zero_at_t1=True,
            kretschmann_at_t1="64/27",
            boundary_low=low,
            boundary_high=high,
            fixed_boundary=boundary,
            grid_denominator=GRID,
            max_sweeps=MAX_SWEEPS,
            levels=levels,
            axis_stencil_energy="1",
            rotated_stencil_energy="7/5",
            solution_gap_persists=all(gaps),
            deficit_discrepancy_persists=not all(deficits),
            anisotropy_persists=True,
            scope=scope,
            source_revision=SOURCE_REVISION,
            source_span=SOURCE_SPAN,
            implementation_base=IMPLEMENTATION_BASE,
            atlas_packet=ATLAS_PACKET,
        )
    )
