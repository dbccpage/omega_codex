"""Content-hash custody. Drift fails closed."""

from __future__ import annotations

import hashlib
import os
from dataclasses import dataclass
from pathlib import Path


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


@dataclass(frozen=True)
class Pin:
    path: str
    sha256: str


def _inside(root: Path, rel: str) -> Path | None:
    """The pinned file under ``root``, or None if ``rel`` is absolute or escapes it."""
    if Path(rel).is_absolute() or Path(rel).drive:
        return None
    base = root.resolve()
    target = (base / rel).resolve()
    return target if target.is_relative_to(base) else None


class CustodyChain:
    def __init__(self, root: Path, pins: tuple[Pin, ...]) -> None:
        self.root = root
        self.pins = pins

    def verify(self) -> list[str]:
        if not self.pins:
            return ["empty:no pins"]
        bad: list[str] = []
        seen: set[str] = set()
        for pin in self.pins:
            p = _inside(self.root, pin.path)
            if p is None:
                bad.append(f"outside:{pin.path}")
                continue
            # "a.txt", "./a.txt" and (on Windows) "A.TXT" name one file: one pin each.
            key = os.path.normcase(str(p))
            if key in seen:
                bad.append(f"duplicate:{pin.path}")
                continue
            seen.add(key)
            if not p.is_file():
                bad.append(f"missing:{pin.path}")
                continue
            got = sha256_file(p)
            if got != pin.sha256:
                bad.append(f"mismatch:{pin.path}")
        return bad

    def repin(self, path: str) -> Pin:
        p = _inside(self.root, path)
        if p is None:
            raise ValueError(f"pin path escapes the custody root: {path}")
        if not p.is_file():
            raise FileNotFoundError(path)
        return Pin(path, sha256_file(p))
