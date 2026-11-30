"""Kasner slab. Sampled enclosures and solved stencils stay separate."""

from __future__ import annotations

from fractions import Fraction

import pytest

from gr_l1.domain.cochain.relative_extension import lattice_anisotropy
from gr_l1.domain.regge.kasner import curved_vacuum_test
from gr_l1.domain.regge.kasner_refinement import (
    GRID,
    MESHES,
    RHS,
    cube_root_enclosure,
    interior_deficit,
    kasner_refinement_report,
    second_difference_residual,
)
from gr_l1.domain.result import Ok


def _bracketed(left: Fraction, mid: Fraction, right: Fraction, step: Fraction, mode: str) -> bool:
    here = second_difference_residual(left, mid, right, step, mode)
    if here == 0:
        return True
    neighbors = []
    if mid > 0:
        neighbors.append(mid - Fraction(1, GRID))
    if mid < 2:
        neighbors.append(mid + Fraction(1, GRID))
    return any(
        second_difference_residual(left, other, right, step, mode) * here <= 0
        for other in neighbors
    )


def test_reference_identity_and_boundary_enclosure() -> None:
    assert Fraction(-2, 3) * Fraction(-5, 3) == RHS
    assert 4 * Fraction(-2, 3) == Fraction(-8, 3)
    jet = curved_vacuum_test()
    assert jet["kretschmann"] == "64/27"
    ricci = jet["ricci"]
    assert isinstance(ricci, list)
    assert all(isinstance(row, list) and all(entry == "0" for entry in row) for row in ricci)
    low, high = cube_root_enclosure(Fraction(1, 4), 20)
    assert low ** 3 <= Fraction(1, 4) <= high ** 3
    assert low < high


def test_zero_scalar_residual_can_have_nonzero_ricci() -> None:
    u, du, ddu = Fraction(1), Fraction(0), Fraction(10, 9)
    assert ddu - RHS * u**4 == 0
    assert du**2 - Fraction(4, 9) * u**5 == Fraction(-4, 9)

    # In proper time, g_ii = a_i² with a_i = u^p. Compute the diagonal
    # Ricci components independently from the three expansion rates H_i.
    powers = (Fraction(-1), Fraction(-1), Fraction(1, 2))
    h = tuple(p * du / u for p in powers)
    dh = tuple(p * (ddu / u - (du / u)**2) for p in powers)
    ricci_tt = -sum(dhi + hi**2 for dhi, hi in zip(dh, h, strict=True))
    # All three g_ii equal 1 at this jet.
    ricci_space = tuple(dhi + hi * sum(h) for dhi, hi in zip(dh, h, strict=True))
    assert (ricci_tt, *ricci_space) == (
        Fraction(5, 3), Fraction(-10, 9), Fraction(-10, 9), Fraction(5, 9)
    )


def test_cube_root_enclosure_rejects_a_negative_target() -> None:
    with pytest.raises(ValueError, match="nonnegative"):
        cube_root_enclosure(Fraction(-1), 10)


def test_three_meshes_keep_boundary_and_compare_profile_sources() -> None:
    outcome = kasner_refinement_report()
    assert isinstance(outcome, Ok)
    report = outcome.value
    assert tuple(level.mesh for level in report.levels) == MESHES
    assert len({level.node_solution[0] for level in report.levels}) == 1
    assert len({level.node_solution[-1] for level in report.levels}) == 1
    assert report.fixed_boundary == report.boundary_low
    assert tuple(level.solution_gap for level in report.levels) == (
        Fraction(33, 1024), Fraction(1, 128), Fraction(1, 512)
    )
    assert report.kretschmann_at_t1 == "64/27"
    assert report.ricci_zero_at_t1 is True
    for level in report.levels:
        assert level.node_solution[0] == 1
        assert level.node_solution[-1] == report.fixed_boundary
        assert level.cell_solution[0] == 1
        assert level.cell_solution[-1] == report.fixed_boundary
        assert level.node_solution != level.sampled_low
        mid = level.mesh // 2
        assert level.node_midpoint_profile_source == RHS * level.node_solution[mid]**4
        left, center, right = level.cell_solution[mid - 1:mid + 2]
        assert level.cell_midpoint_profile_source == RHS * center**4
        assert level.cell_stencil_source == RHS * (left**4 + right**4) / 2
        assert level.node_curvature_source == level.node_midpoint_profile_source > 0
        assert level.cell_curvature_source == level.cell_midpoint_profile_source > 0
        if level.mesh == 2:
            assert level.cell_midpoint_profile_source != level.cell_stencil_source
        assert level.slash_deficit == 0
        assert level.backslash_deficit == 0
        step = Fraction(1, level.mesh)
        for index in range(1, level.mesh):
            assert _bracketed(
                level.node_solution[index - 1],
                level.node_solution[index],
                level.node_solution[index + 1],
                step,
                "node",
            )
            assert _bracketed(
                level.cell_solution[index - 1],
                level.cell_solution[index],
                level.cell_solution[index + 1],
                step,
                "cell",
            )
    assert report.deficit_discrepancy_persists is False
    assert report.anisotropy_persists is True
    assert "continuum convergence" in report.scope
    anisotropy = lattice_anisotropy()
    rows = anisotropy["rows"]
    assert isinstance(rows, list)
    assert all(row["axis_energy"] == "1" and row["rotated_energy"] == "7/5" for row in rows)
    assert interior_deficit(2, "slash") == 0
    assert interior_deficit(2, "backslash") == 0
