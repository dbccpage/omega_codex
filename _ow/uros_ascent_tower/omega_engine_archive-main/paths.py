"""Repo-relative path resolution for the enc_query package.

This file lives at ``.claude/skills/panepistimion-math-prof/enc_query/paths.py``;
the repo root is four parents up. An ``ANOMALON_REPO`` env override is honored
so tests/CLI can point at a fixture tree.
"""

from __future__ import annotations

import os
from pathlib import Path

_PKG = Path(__file__).resolve()
# enc_query / panepistimion-math-prof / skills / .claude / <repo root>
_DEFAULT_REPO = _PKG.parents[4]


def repo_root() -> Path:
    env = os.environ.get("ANOMALON_REPO")
    return Path(env).resolve() if env else _DEFAULT_REPO


def encyclopedia_root() -> Path:
    return repo_root() / "omega_engine" / "research" / "encyclopedia"


def ledgers_dir() -> Path:
    return encyclopedia_root() / "indexes" / "ledgers"


def sweep_dir() -> Path:
    env = os.environ.get("ANOMALON_SWEEP_DIR")
    return Path(env).resolve() if env else encyclopedia_root() / "indexes" / "sweep"


def model_runs_dir() -> Path:
    return (
        repo_root()
        / "omega_engine"
        / "research"
        / "omega_structure_sweep"
        / "04_model_runs"
    )


# Known paper -> sweep run directory. The first cut covers papers 000 and 001.
RUN_FOR_PAPER = {
    "000": "run_004_paper_000",
    "001": "run_003_paper_001",
}


def run_dir_for_paper(paper: str) -> Path:
    """Resolve a paper's sweep run directory (for on-the-fly normalization)."""
    name = RUN_FOR_PAPER.get(paper)
    if name is None:
        raise KeyError(f"no known sweep run for paper {paper!r}")
    return model_runs_dir() / name
