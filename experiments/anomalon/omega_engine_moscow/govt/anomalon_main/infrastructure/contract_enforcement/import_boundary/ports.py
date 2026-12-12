"""Injected filesystem ports used by the import-boundary application service."""

from __future__ import annotations

from pathlib import Path
from typing import Protocol

from .reports import ImportBoundaryViolation


class PythonPathDiscoveryPort(Protocol):
    def __call__(
        self,
        root: Path,
    ) -> tuple[list[Path], list[ImportBoundaryViolation]]: ...


class PythonSourceReaderPort(Protocol):
    def __call__(self, path: Path) -> str: ...
