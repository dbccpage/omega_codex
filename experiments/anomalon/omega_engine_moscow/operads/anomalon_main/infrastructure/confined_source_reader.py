"""Bounded, handle-checked source reads under a lexically trusted local root."""

from __future__ import annotations

import os
from pathlib import Path
import stat

from ..domain.implementation_source_error import ImplementationSourceError


def check_components(path: Path) -> None:
    for component in reversed((path, *path.parents)):
        info = component.lstat()
        if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise ImplementationSourceError("IMPLEMENTATION_SOURCE_ALIAS", str(component))
        if component != path and not stat.S_ISDIR(info.st_mode):
            raise ImplementationSourceError("IMPLEMENTATION_SOURCE_INVALID", str(component))


def _identity(info: os.stat_result) -> tuple[int, int, int, int]:
    return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns


def read_confined(root: Path, name: str, limit: int) -> bytes:
    if (
        type(name) is not str
        or name.startswith("/")
        or "\\" in name
        or ":" in name
        or any(part in {"", ".", ".."} or part.endswith((".", " ")) for part in name.split("/"))
        or str(root).startswith(("\\\\", "//"))
        or any(part in {".", ".."} or part.endswith((".", " ")) for part in root.parts[1:])
    ):
        raise ImplementationSourceError(
            "IMPLEMENTATION_SOURCE_INVALID", "Source path is not canonical"
        )
    path = root / name
    check_components(path)
    before = path.lstat()
    if not stat.S_ISREG(before.st_mode) or before.st_nlink != 1:
        raise ImplementationSourceError("IMPLEMENTATION_SOURCE_ALIAS", name)
    if before.st_size > limit:
        raise ImplementationSourceError(
            "IMPLEMENTATION_SOURCE_INVALID", "Source exceeds its size bound"
        )
    descriptor = os.open(
        path,
        os.O_RDONLY
        | getattr(os, "O_BINARY", 0)
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_CLOEXEC", 0),
    )
    try:
        os.set_inheritable(descriptor, False)
        opened = os.fstat(descriptor)
        if (
            not stat.S_ISREG(opened.st_mode)
            or opened.st_nlink != 1
            or _identity(opened) != _identity(before)
        ):
            raise ImplementationSourceError("IMPLEMENTATION_SOURCE_ALIAS", name)
        chunks = []
        remaining = limit + 1
        while remaining:
            chunk = os.read(descriptor, min(remaining, 65536))
            if not chunk:
                break
            chunks.append(chunk)
            remaining -= len(chunk)
        raw = b"".join(chunks)
        after = os.fstat(descriptor)
        check_components(path)
        named = path.lstat()
        if (
            after.st_nlink != 1
            or _identity(after) != _identity(opened)
            or _identity(named) != _identity(opened)
        ):
            raise ImplementationSourceError("IMPLEMENTATION_SOURCE_CHANGED", name)
        if len(raw) > limit or len(raw) != opened.st_size:
            raise ImplementationSourceError(
                "IMPLEMENTATION_SOURCE_INVALID", "Source exceeds or changed its size bound"
            )
        return raw
    finally:
        os.close(descriptor)


def unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ImplementationSourceError(
                "IMPLEMENTATION_MANIFEST_INVALID", "Duplicate object key"
            )
        result[key] = value
    return result
