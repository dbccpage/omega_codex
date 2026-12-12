from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, TextIO


@dataclass(frozen=True)
class AuditRenderRequest:
    """Presentation options for the architecture and pitfall scanner."""

    targets: Iterable[Path | str]
    arch_only: bool = False
    pitfalls_only: bool = False
    as_json: bool = False
    stream: TextIO | None = None
    project_root: Path | None = None
