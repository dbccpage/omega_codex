"""The docs tree is not part of this repository."""

from __future__ import annotations

from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_docs_tree_is_absent() -> None:
    """docs/ held dossiers and finished plans, not the current tree."""
    docs = REPO_ROOT / "docs"
    files = [path for path in docs.rglob("*") if path.is_file()] if docs.exists() else []
    assert files == []
