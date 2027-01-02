"""Turn host filesystem failures into Refusal results."""

from __future__ import annotations

from collections.abc import Callable
from pathlib import Path
from typing import TypeVar

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop import Err, Ok, Refusal, Result

T = TypeVar("T")


def io_result(path: Path, action: Callable[[], T]) -> Result[T, Refusal]:
    """Run one port call. OSError becomes Err; values stay Ok."""
    try:
        return Ok(action())
    except OSError as exc:
        message = str(exc).strip() or "filesystem operation failed"
        return Err(Refusal(code="lean.source.io", message=message, locus=str(path)))
