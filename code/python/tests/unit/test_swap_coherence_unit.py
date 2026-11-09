"""Unit tests for wdp.swap_coherence: star contraction, punctured square, and guarded 3-cube."""

from __future__ import annotations

import pytest

from wdp.swap_coherence import (
    StarShapedSwapSystem,
    contract_swap_loop,
    guarded_3cube_paths,
    punctured_square_obstruction,
)


def test_star_shaped_loop_contraction():
    # Simple integer-line schedule system centered at 0
    # Legal schedules: integers in [-5, 5]
    # Step to center moves toward 0: x -> x - 1 if x > 0 else x + 1
    system = StarShapedSwapSystem(
        center=0,
        legal_pred=lambda s: isinstance(s, int) and -5 <= s <= 5,
        adj_swap=lambda s, i: s + i,
        inv_dist=lambda s: abs(s),
        step_to_center=lambda s: s - 1 if s > 0 else (s + 1 if s < 0 else 0),
    )

    loop = (-2, -1, 1, 2)
    history = contract_swap_loop(system, loop)

    # Initial state
    assert history[0] == (-2, -1, 1, 2)
    # Final state is completely contracted to (0, 0, 0, 0)
    assert history[-1] == (0, 0, 0, 0)
    # Contraction happens monotonically in <= 3 steps
    assert len(history) <= 4


def test_punctured_square_obstruction():
    obs = punctured_square_obstruction()
    assert obs["is_unpunctured_contractible"] is True
    assert obs["unpunctured_circulation"] == 0
    assert obs["is_punctured_obstructed"] is True
    assert obs["punctured_winding_number"] == 1


def test_guarded_3cube_paths_coherence():
    cube = guarded_3cube_paths()
    assert cube["all_paths_commute"] is True
    assert len(cube["paths"]) == 6
    assert cube["face_boundary_d2_d1_zero"] is True
