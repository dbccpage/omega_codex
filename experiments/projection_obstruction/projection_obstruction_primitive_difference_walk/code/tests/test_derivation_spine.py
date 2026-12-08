"""Order and path checks for the derivation-spine stage list."""

from __future__ import annotations

import sys
from pathlib import Path

_CODE = Path(__file__).resolve().parents[1]
if str(_CODE) not in sys.path:
    sys.path.insert(0, str(_CODE))

from derivation_spine import derivation_stages

_ANA000 = "atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/paper.md"
_ANA001 = "atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md"
_WALK = "experiments/projection_obstruction/projection_obstruction_primitive_difference_walk"
_PO010 = (
    "atlas/papers/003_projection_obstruction/"
    "010_projection_obstruction/projection_obstruction.md"
)


def _repo_root() -> Path:
    here = Path(__file__).resolve()
    marker = Path(_ANA000)
    for parent in here.parents:
        if (parent / marker).is_file():
            return parent
    raise AssertionError("repo root not found from the test file location")


def test_stages_are_nonempty_and_ids_unique() -> None:
    rows = derivation_stages()
    assert rows
    ids = [row.id for row in rows]
    assert len(ids) == len(set(ids))


def test_every_source_path_exists() -> None:
    root = _repo_root()
    for row in derivation_stages():
        assert (root / row.source_path).exists(), row.source_path


def test_dropped_refs_are_not_stages() -> None:
    ids = {row.id for row in derivation_stages()}
    paths = " ".join(row.source_path for row in derivation_stages())
    for dropped in ("d015", "d016", "g023", "j008", "j011"):
        assert dropped not in ids
    for token in ("G023", "D015", "D016", "J008", "J011"):
        assert token not in paths
    for kept in ("d014", "e017", "e018", "e020", "e021"):
        assert kept in ids


def test_order_starts_with_ana000_and_ends_with_po010() -> None:
    paths = [row.source_path for row in derivation_stages()]
    assert paths[0] == _ANA000
    assert paths[-1] == _PO010
    assert paths.index(_ANA000) < paths.index(_ANA001)
    assert paths.index(_ANA001) < paths.index(_WALK)
    assert paths.index(_WALK) < paths.index(_PO010)
