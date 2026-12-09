"""Filesystem adapter for LeanWorkspacePort. Does not invoke lake."""

from __future__ import annotations

from pathlib import Path


class FilesystemMechanizationSource:
    """Host filesystem reads and writes for target-resolution use cases."""

    def is_file(self, path: Path) -> bool:
        return path.is_file()

    def is_dir(self, path: Path) -> bool:
        return path.is_dir()

    def read_text(self, path: Path) -> str:
        with path.open(encoding="utf-8", errors="replace") as handle:
            return handle.read()

    def write_text(self, path: Path, text: str) -> None:
        with path.open("w", encoding="utf-8", newline="\n") as handle:
            handle.write(text)
