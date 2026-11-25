"""Filesystem inventory adapter for workbench paper folders.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

from apps.codex_papers.domain.workbench.boundary import PaperFolderFacts

_IGNORED_DIRECTORY_NAMES = frozenset(
    {
        ".git",
        ".mypy_cache",
        ".pytest_cache",
        ".venv",
        "__pycache__",
        "node_modules",
        "target",
        "vendor",
        "venv",
    }
)


def _iter_relevant_files(root: Path):
    for current, directory_names, filenames in os.walk(root):
        directory_names[:] = sorted(
            name for name in directory_names if name not in _IGNORED_DIRECTORY_NAMES
        )
        current_path = Path(current)
        for filename in sorted(filenames):
            yield current_path / filename


def count_source_suffixes(root: Path) -> tuple[int, int]:
    """Count Python and Lean files, omitting third-party, cache, and build trees."""

    python_file_count = 0
    lean_file_count = 0
    for path in _iter_relevant_files(root):
        suffix = path.suffix.lower()
        if suffix == ".py":
            python_file_count += 1
        elif suffix == ".lean":
            lean_file_count += 1
    return python_file_count, lean_file_count


def verifier_present(folder: Path) -> bool:
    """Return whether a paper verifier file exists.

    A help probe is attempted when the file exists. Probe failures still count
    as present, matching the historical file-existence result.
    """

    for candidate in ("verify_deposit.py", "verify.py"):
        target = folder / candidate
        if not target.is_file():
            continue
        try:
            subprocess.run(
                [sys.executable, target.name, "--help"],
                cwd=folder,
                capture_output=True,
                timeout=5,
            )
        except (OSError, subprocess.SubprocessError, ValueError):
            return True
        return True
    return False


def inspect_paper_folder(folder: Path) -> PaperFolderFacts:
    """Collect directory facts for one paper folder."""

    if not folder.is_dir():
        return PaperFolderFacts(
            is_directory=False,
            readme_present=False,
            python_file_count=0,
            lean_file_count=0,
            verifier_present=False,
        )
    python_file_count, lean_file_count = count_source_suffixes(folder)
    return PaperFolderFacts(
        is_directory=True,
        readme_present=(folder / "README.md").is_file(),
        python_file_count=python_file_count,
        lean_file_count=lean_file_count,
        verifier_present=verifier_present(folder),
    )


__all__ = ["count_source_suffixes", "inspect_paper_folder", "verifier_present"]
