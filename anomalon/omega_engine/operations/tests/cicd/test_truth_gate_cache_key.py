"""Relative and resolved spellings of one root share one truth-gate cache entry."""

from __future__ import annotations

from pathlib import Path

from anomalon.omega_engine.operations.domain.rop import Ok
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate import filesystem_cache as cache


def test_basenames_cache_is_keyed_on_the_resolved_root(tmp_path: Path, monkeypatch) -> None:
    (tmp_path / "a.txt").write_text("x", encoding="utf-8")
    monkeypatch.setattr(cache, "_TEST_NAMES", {})
    monkeypatch.chdir(tmp_path.parent)
    relative = Path(tmp_path.name)
    first = cache.test_basenames(relative)
    second = cache.test_basenames(tmp_path)
    third = cache.test_basenames(tmp_path / ".." / tmp_path.name)
    assert first == second == third == frozenset({"a.txt"})
    assert list(cache._TEST_NAMES) == [str(tmp_path.resolve())]


def test_unbuildable_cache_is_keyed_on_the_resolved_root(tmp_path: Path, monkeypatch) -> None:
    class Measurer:
        calls = 0

        def measure(self, root):
            Measurer.calls += 1
            return Ok({"Target": 1})

    monkeypatch.setattr(cache, "_UNBUILDABLE", {})
    monkeypatch.chdir(tmp_path.parent)
    cache.unbuildable_targets(Path(tmp_path.name), Measurer())
    cache.unbuildable_targets(tmp_path, Measurer())
    assert Measurer.calls == 1
    assert list(cache._UNBUILDABLE) == [str(tmp_path.resolve())]
