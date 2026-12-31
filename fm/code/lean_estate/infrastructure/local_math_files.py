"""Local file access for the math refresh (implements the ``MathFiles`` port)."""
from __future__ import annotations

from pathlib import Path


class LocalMathFiles:
    def lean_files(self, root: Path):
        if not root.is_dir():
            return
        for path in sorted(root.rglob("*.lean")):
            if not path.is_file() or path.is_symlink() or path.name == "lakefile.lean":
                continue
            if any(part in {".git", ".lake"} for part in path.relative_to(root).parts):
                continue
            yield path

    def read_text(self, path: Path) -> str:
        return path.read_text(encoding="utf-8")

    def write_text(self, path: Path, text: str) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")
