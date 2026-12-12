"""Small runtime object for the EIS Act III bout path.

This module does not import the Woland composition root.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from types import SimpleNamespace
from typing import Any


def build_adversary_runtime(
    *,
    output_dir: Path | str,
    fixture_mode: bool = False,
    host: Any = None,
) -> SimpleNamespace:
    """Bind a host and a placeholder scheduler so Act III can start."""
    return SimpleNamespace(
        output_dir=Path(output_dir),
        fixture_mode=bool(fixture_mode),
        host=host,
        seat_port=None,
        scheduler=object(),
        max_candidate_budget=1,
        emitters=None,
    )


__all__ = ["build_adversary_runtime"]
