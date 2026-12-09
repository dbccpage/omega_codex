"""Filesystem discovery and caching for receipt truth checks."""

from __future__ import annotations

import os
import re
from pathlib import Path

from anomalon.omega_engine.operations.domain.cicd.ports import LeanTargetMeasurementPort
from anomalon.omega_engine.operations.domain.rop import Err, Ok, Refusal, Result

_TEST_NAMES: dict[str, frozenset[str]] = {}
_UNBUILDABLE: dict[str, dict[str, int]] = {}

_GLOBAL_SKIP_DIRS: frozenset[str] = frozenset(
    {
        ".git",
        ".lake",
        "target",
        "node_modules",
        "__pycache__",
        ".venv",
        "venv",
        ".mypy_cache",
        ".pytest_cache",
    }
)

_ROOT_SKIP_DIRS: frozenset[str] = frozenset(
    {
        ".gemini",
        ".claude",
        ".codex",
        ".roo",
        ".continue",
        "runs",
        "_intelligence", "intelligence_community",
        "worktrees",
        "codex-worktrees",
    }
)


def _cache_key(root: Path) -> str:
    """One entry per root, however the caller spelled it."""
    return str(Path(root).resolve())


def lake_targets(root: Path) -> set[str]:
    """Every lean_lib declared in the lakefile."""
    for cand in (root / "lean4" / "genx", root / "lean4", root / "omega_engine" / "lean4"):
        lf = cand / "lakefile.lean"
        if lf.is_file():
            text = lf.read_text(encoding="utf-8", errors="replace")
            return set(re.findall(r"lean_lib\s+[«\"]?([A-Za-z0-9_]+)", text))
    return set()


def test_basenames(root: Path) -> frozenset[str]:
    """Every file basename in the tree, walked once and cached per root."""
    key = _cache_key(root)
    if key not in _TEST_NAMES:
        names = set()
        for dirpath, dirnames, filenames in os.walk(root):
            if dirpath == str(root):
                dirnames[:] = [d for d in dirnames if d not in _GLOBAL_SKIP_DIRS and d not in _ROOT_SKIP_DIRS]
            else:
                dirnames[:] = [d for d in dirnames if d not in _GLOBAL_SKIP_DIRS]
            names.update(filenames)
        _TEST_NAMES[key] = frozenset(names)
    return _TEST_NAMES[key]


def unbuildable_targets(
    root: Path,
    measurer: LeanTargetMeasurementPort,
) -> Result[dict[str, int], Refusal]:
    """Return cached unbuildable targets through an injected measurement port."""
    key = _cache_key(root)
    if key in _UNBUILDABLE:
        return Ok(_UNBUILDABLE[key])
    measured = measurer.measure(root)
    if measured.is_err:
        return Err(measured.unwrap_err())
    _UNBUILDABLE[key] = dict(measured.unwrap())
    return Ok(_UNBUILDABLE[key])
