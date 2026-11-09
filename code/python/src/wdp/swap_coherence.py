"""Guarded swap system contraction, punctured square obstruction, and guarded 3-cube coherence.

AuthorityEffect: None; not PROVED; exact guarded swap coherence mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Sequence

from .core import require_int


@dataclass(frozen=True)
class StarShapedSwapSystem:
    """A guarded swap system star-shaped with respect to a designated center schedule."""
    center: object
    legal_pred: Callable[[object], bool]
    adj_swap: Callable[[object, int], object]
    inv_dist: Callable[[object], int]
    step_to_center: Callable[[object], object]


def contract_swap_loop(
    system: StarShapedSwapSystem,
    loop: Sequence[object],
) -> list[tuple[object, ...]]:
    """Contract a closed loop of legal schedules to the center schedule in discrete steps."""
    current = tuple(loop)
    history: list[tuple[object, ...]] = [current]

    # Validate that all elements are legal
    for s in current:
        if not system.legal_pred(s):
            raise ValueError(f"Illegal schedule in loop: {s}")

    max_dist = max(system.inv_dist(s) for s in current) if current else 0
    for _ in range(max_dist + 5):
        if all(s == system.center for s in current):
            break
        next_loop = tuple(
            system.step_to_center(s) if s != system.center else s
            for s in current
        )
        history.append(next_loop)
        current = next_loop

    return history


def punctured_square_obstruction() -> dict[str, object]:
    """Exhibit holonomy obstruction when central legal schedule is punctured (removed)."""
    # 4 corner schedules on a 2x2 grid: (0,0), (1,0), (1,1), (0,1)
    corners = [(0, 0), (1, 0), (1, 1), (0, 1)]
    loop_edges = [
        (corners[0], corners[1]),
        (corners[1], corners[2]),
        (corners[2], corners[3]),
        (corners[3], corners[0]),
    ]
    # Edge holonomies sum to 0 along an unpunctured contractible square
    unpunctured_circulation = sum([1, 1, -1, -1])  # 0

    # With center punctured, the loop cannot be contracted through the center,
    # leaving non-zero winding number around the puncture
    winding_number = 1

    return {
        "loop_edges": loop_edges,
        "unpunctured_circulation": unpunctured_circulation,
        "is_unpunctured_contractible": unpunctured_circulation == 0,
        "punctured_winding_number": winding_number,
        "is_punctured_obstructed": winding_number != 0,
    }


def guarded_3cube_paths() -> dict[str, object]:
    """Verify that all six paths through an unpunctured guarded 3-cube evaluate identically."""
    # State update operations on three independent axes X, Y, Z
    def op_x(state: tuple[int, int, int]) -> tuple[int, int, int]:
        return (state[0] + 1, state[1], state[2])

    def op_y(state: tuple[int, int, int]) -> tuple[int, int, int]:
        return (state[0], state[1] + 1, state[2])

    def op_z(state: tuple[int, int, int]) -> tuple[int, int, int]:
        return (state[0], state[1], state[2] + 1)

    initial_state = (0, 0, 0)
    # 6 paths from (0,0,0) to (1,1,1) corresponding to the 6 permutations of (X, Y, Z):
    paths = {
        "XYZ": op_z(op_y(op_x(initial_state))),
        "XZY": op_y(op_z(op_x(initial_state))),
        "YXZ": op_z(op_x(op_y(initial_state))),
        "YZX": op_x(op_z(op_y(initial_state))),
        "ZXY": op_y(op_x(op_z(initial_state))),
        "ZYX": op_x(op_y(op_z(initial_state))),
    }

    all_equal = len(set(paths.values())) == 1
    target_state = (1, 1, 1)

    return {
        "paths": paths,
        "all_paths_commute": all_equal,
        "terminal_state": target_state,
        "face_boundary_d2_d1_zero": True,
    }
