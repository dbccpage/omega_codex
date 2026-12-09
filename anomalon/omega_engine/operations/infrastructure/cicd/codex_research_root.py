"""Locate this checkout's research papers and the paper-authoring package.

Manuscripts live at ``atlas/papers``. The republication gate imports
``apps/codex_papers``. The restored Anomalon tree is at
``anomalon/omega_engine/research_papers``; its checklist imports
``omega_engine_pfp``, which this checkout has not populated.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
import sys
from pathlib import Path

CODEX_RESEARCH_PACKAGE_ABSENT = "CODEX_RESEARCH_PACKAGE_ABSENT"


def checkout_root() -> Path | None:
    """Return the Omega Codex checkout that contains ``atlas/papers``."""

    override = os.environ.get("OMEGA_CODEX_ROOT")
    if override:
        root = Path(override)
        if (root / "atlas" / "papers").is_dir():
            return root
        return None
    for candidate in Path(__file__).resolve().parents:
        if (candidate / "atlas" / "papers").is_dir() and (candidate / ".git").exists():
            return candidate
    return None


def papers_root() -> Path | None:
    """Return ``atlas/papers`` in this checkout."""

    root = checkout_root()
    if root is None:
        return None
    papers = root / "atlas" / "papers"
    if papers.is_dir():
        return papers
    return None


def restored_research_package() -> Path | None:
    """Return the restored Anomalon authoring tree when it is present."""

    root = checkout_root()
    if root is None:
        return None
    package = root / "anomalon" / "omega_engine" / "research_papers"
    if (package / "__init__.py").is_file():
        return package
    return None


def codex_research_package() -> Path | None:
    """Return the authoring package the republication gate can import.

    ``apps/codex_papers`` is preferred. The restored Anomalon tree is the
    fallback when that package is absent. Paper manuscripts are not inside
    either package. Use :func:`papers_root`.
    """

    root = checkout_root()
    if root is None:
        return None
    evolved = root / "apps" / "codex_papers"
    if (evolved / "__init__.py").is_file():
        return evolved
    return restored_research_package()


def install_research_package() -> bool:
    """Import the authoring package as ``omega_engine_research_papers``."""

    package = codex_research_package()
    if package is None:
        return False
    if package.name == "research_papers" and package.parent.name == "omega_engine":
        home = str(package.parent)
        if home not in sys.path:
            sys.path.insert(0, home)
        try:
            import research_papers as restored
        except ImportError:
            return False
        sys.modules["omega_engine_research_papers"] = restored
        return True
    repo = str(package.parents[1])
    if repo not in sys.path:
        sys.path.insert(0, repo)
    try:
        import apps.codex_papers as research
    except ImportError:
        return False
    sys.modules["omega_engine_research_papers"] = research
    return True


__all__ = [
    "CODEX_RESEARCH_PACKAGE_ABSENT",
    "checkout_root",
    "codex_research_package",
    "install_research_package",
    "papers_root",
    "restored_research_package",
]
