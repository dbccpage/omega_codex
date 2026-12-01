from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
MUB6_ROOT = REPO_ROOT / "python"
if str(MUB6_ROOT) not in sys.path:
    sys.path.insert(0, str(MUB6_ROOT))


def test_board_a_partition_exact() -> None:
    from mub6_iching_weyl_boards import board_a
    a = board_a()
    assert "9 isotropic subgroup classes x 7" in a["partition"]


def test_board_b_combinatorics_exact() -> None:
    from mub6_iching_weyl_boards import board_b_combinatorics
    comb = board_b_combinatorics()
    assert len(comb["line_sets"]) == 12
    assert len(comb["triples"]) == 24


def test_full_boards_run() -> None:
    from mub6_iching_weyl_boards import main
    assert main() == 0
