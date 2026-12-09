"""Mutation-accounting markers are declarations, not measured receipts."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import mutation_accounting_ratchet as ratchet

ROOT = Path(__file__).resolve().parents[3]


def test_ratchet_refuses_new_tautology(tmp_path: Path) -> None:
    for name in ("a.rs", "b.rs"):
        (tmp_path / name).write_text("    " + ratchet.TAUTOLOGY + "\n", encoding="utf-8")
    found = ratchet.count_markers(tmp_path, ["a.rs", "b.rs"])
    with pytest.raises(ratchet.RatchetRefused) as error:
        ratchet.check(found, {"tautology": 1, "accounting": 0})
    assert (error.value.code, error.value.marker, error.value.found, error.value.pinned) == (
        "MUTATION_TAUTOLOGY_RATCHET_EXCEEDED", "tautology", 2, 1
    )
    assert error.value.paths == ("a.rs", "b.rs")


def test_ratchet_refuses_a_stale_pin_and_accepts_equal() -> None:
    found = {"tautology": {"x.rs": 1}, "accounting": {}}
    ratchet.check(found, {"tautology": 1, "accounting": 0})
    with pytest.raises(ratchet.RatchetRefused) as error:
        ratchet.check(found, {"tautology": 2, "accounting": 0})
    assert (error.value.code, error.value.marker, error.value.found, error.value.pinned) == (
        "MUTATION_TAUTOLOGY_RATCHET_STALE_PIN", "tautology", 1, 2
    )
    assert error.value.paths == ("x.rs",)


def test_prose_mentions_are_not_markers(tmp_path: Path) -> None:
    (tmp_path / "a.rs").write_text("// prose mentions Mutation Accounting: not a marker\n", encoding="utf-8")
    assert ratchet.count_markers(tmp_path, ["a.rs"]) == {"tautology": {}, "accounting": {}}


def test_live_tree_is_at_the_pin() -> None:
    pins = json.loads((ROOT / ratchet.PIN_REL).read_text(encoding="utf-8"))["pins"]
    found = ratchet.count_markers(ROOT, ratchet.tracked_rust_files(ROOT))
    assert pins == {"tautology": 306, "accounting": 3059}
    assert {marker: sum(counts.values()) for marker, counts in found.items()} == pins


def test_accounting_increase_is_refused(tmp_path: Path) -> None:
    (tmp_path / "a.rs").write_text(ratchet.ACCOUNTING + " declared only\n", encoding="utf-8")
    found = ratchet.count_markers(tmp_path, ["a.rs"])
    with pytest.raises(ratchet.RatchetRefused) as error:
        ratchet.check(found, {"tautology": 0, "accounting": 0})
    assert (error.value.code, error.value.marker, error.value.found, error.value.pinned, error.value.paths) == (
        "MUTATION_ACCOUNTING_RATCHET_EXCEEDED", "accounting", 1, 0, ("a.rs",)
    )


def test_git_failure_does_not_look_like_an_empty_inventory(tmp_path: Path) -> None:
    import subprocess

    with pytest.raises(subprocess.CalledProcessError):
        ratchet.tracked_rust_files(tmp_path)


def test_missing_tracked_source_is_not_silently_ignored(tmp_path: Path) -> None:
    with pytest.raises(FileNotFoundError):
        ratchet.count_markers(tmp_path, ["gone.rs"])
