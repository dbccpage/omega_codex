"""Paper Edition & Scaffolding Use Case.

Provides scaffolding, harmonization, auto-rebuild, and republication lifecycle
management for CODA research papers.
AuthorityEffect: None.
"""

from __future__ import annotations

from .rebuild import rebuild_package
from .scaffold import align_paper_package, scaffold_paper_package

__all__ = ["scaffold_paper_package", "align_paper_package", "rebuild_package"]
