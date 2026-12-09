#!/usr/bin/env python3
"""Quarantine boundary for the retired Rust-to-Python surface generator.

The historical generator wrote structural mirrors into a package that has now
been deleted.  This module deliberately exposes validation and status APIs but
no successful generation path.  It never claims that the Rust mirror topology
is current or repaired.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Iterable, Mapping
from dataclasses import asdict, dataclass, field
from pathlib import Path, PurePath, PurePosixPath
from types import MappingProxyType
from typing import NoReturn

AUTHORITY_EFFECT = None
CREATES_EXECUTION_AUTHORITY = False
DELETED_CONTRACT_PACKAGE = "omega_contracts"
GENERATOR_STATUS = "QUARANTINED"

_WINDOWS_DRIVE = re.compile(r"^[A-Za-z]:")
_WINDOWS_SHORT_ALIAS = re.compile(r"^omega[^/]{0,12}~[0-9]+$", re.IGNORECASE)
_WINDOWS_RESERVED_STEMS = frozenset(
    {
        "aux",
        "con",
        "nul",
        "prn",
        *(f"com{index}" for index in range(1, 10)),
        *(f"lpt{index}" for index in range(1, 10)),
    }
)


class RustSurfaceSyncRefusal(ValueError):
    """A stable, typed refusal from the quarantined synchronizer."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        self.authority_effect = AUTHORITY_EFFECT
        self.creates_execution_authority = CREATES_EXECUTION_AUTHORITY
        super().__init__(f"{code}: {message}")

    def to_dict(self) -> dict[str, object]:
        return {
            "authority_effect": self.authority_effect,
            "code": self.code,
            "creates_execution_authority": self.creates_execution_authority,
            "message": self.message,
        }


@dataclass(frozen=True, slots=True)
class RustSurfaceSyncReport:
    """Evidence-only status for the retired generator."""

    status: str = field(default=GENERATOR_STATUS, init=False)
    reason_code: str = field(
        default="LEGACY_RUST_SURFACE_GENERATOR_QUARANTINED", init=False
    )
    rust_mirror_repaired: bool = field(default=False, init=False)
    behavioral_parity_claimed: bool = field(default=False, init=False)
    authority_effect: None = field(default=None, init=False)
    creates_execution_authority: bool = field(default=False, init=False)

    def to_dict(self) -> dict[str, object]:
        return asdict(self)


def _refuse(code: str, message: str) -> NoReturn:
    raise RustSurfaceSyncRefusal(code, message)


def _as_posix_relative_path(value: str | PurePath, *, context: str) -> PurePosixPath:
    if isinstance(value, PurePath):
        raw = value.as_posix()
    else:
        raw = value
        if "\\" in raw:
            _refuse("DESTINATION_NOT_POSIX", f"{context} must use POSIX separators")
    if not raw or raw in {".", ".."}:
        _refuse("DESTINATION_INVALID", f"{context} must be a non-empty relative path")
    if raw.startswith("/") or _WINDOWS_DRIVE.match(raw):
        _refuse("DESTINATION_ABSOLUTE", f"{context} must be relative")
    normalized = PurePosixPath(raw)
    if any(part in {"", ".", ".."} for part in normalized.parts):
        _refuse("DESTINATION_TRAVERSAL", f"{context} contains traversal segments")
    if normalized.as_posix() != raw:
        _refuse("DESTINATION_NOT_CANONICAL", f"{context} is not normalized")
    return normalized


def validate_python_destination(destination: str | PurePath) -> PurePosixPath:
    """Normalize one destination and refuse the deleted package, case-insensitively."""

    normalized = _as_posix_relative_path(destination, context="Python destination")
    windows_parts = tuple(part.rstrip(" .").casefold() for part in normalized.parts)
    first_part = windows_parts[0]
    first_stem = first_part.split(".", maxsplit=1)[0]
    if (
        first_part == DELETED_CONTRACT_PACKAGE.casefold()
        or first_stem == DELETED_CONTRACT_PACKAGE.casefold()
        or _WINDOWS_SHORT_ALIAS.fullmatch(first_part) is not None
    ):
        _refuse(
            "DELETED_CONTRACT_DESTINATION",
            f"destination {normalized.as_posix()!r} would recreate the deleted "
            f"{DELETED_CONTRACT_PACKAGE!r} package",
        )
    for original, windows_part in zip(normalized.parts, windows_parts, strict=True):
        if original != original.rstrip(" .") or ":" in original:
            _refuse(
                "DESTINATION_WINDOWS_ALIAS",
                "Python destination contains a Windows-normalized alias component",
            )
        if windows_part.split(".", maxsplit=1)[0] in _WINDOWS_RESERVED_STEMS:
            _refuse(
                "DESTINATION_WINDOWS_RESERVED",
                "Python destination contains a Windows reserved component",
            )
    return normalized


PYTHON_RELOCATIONS: Mapping[tuple[str, str], PurePosixPath] = MappingProxyType(
    {
        ("omega_contracts", "runtime/mod.rs"): PurePosixPath(
            "omega_runtimes/contracts/__init__.py"
        ),
        ("omega_contracts", "runtime/subsystem.rs"): PurePosixPath(
            "omega_runtimes/contracts/subsystem.py"
        ),
    }
)


def validate_runtime_relocations(
    relocations: Mapping[tuple[str, str], str | PurePath] = PYTHON_RELOCATIONS,
) -> tuple[PurePosixPath, ...]:
    """Validate every relocation without creating directories or files."""

    normalized: list[PurePosixPath] = []
    for key in sorted(relocations):
        if len(key) != 2 or not all(isinstance(part, str) and part for part in key):
            _refuse("RELOCATION_KEY_INVALID", f"invalid relocation key {key!r}")
        normalized.append(validate_python_destination(relocations[key]))
    return tuple(normalized)


def rust_to_python_relative(relative: str | PurePath) -> PurePosixPath:
    """Compute a relative Python filename without selecting a package root."""

    normalized = _as_posix_relative_path(relative, context="Rust source path")
    if normalized.suffix != ".rs":
        _refuse("RUST_SOURCE_SUFFIX_INVALID", "Rust source path must end in .rs")
    if normalized.name in {"lib.rs", "mod.rs"}:
        return normalized.parent / "__init__.py"
    return normalized.with_suffix(".py")


def resolve_python_destination(
    crate: str,
    rust_relative: str | PurePath,
    *,
    relocations: Mapping[tuple[str, str], str | PurePath] = PYTHON_RELOCATIONS,
) -> PurePosixPath:
    """Resolve a historical destination, refusing deleted-package recreation."""

    if not crate or "/" in crate or "\\" in crate or crate in {".", ".."}:
        _refuse("CRATE_NAME_INVALID", f"invalid crate name {crate!r}")
    relative = _as_posix_relative_path(rust_relative, context="Rust source path")
    relocation = relocations.get((crate, relative.as_posix()))
    if relocation is not None:
        return validate_python_destination(relocation)
    return validate_python_destination(
        PurePosixPath(crate) / rust_to_python_relative(relative)
    )


def legacy_generator_status() -> RustSurfaceSyncReport:
    """Return the immutable evidence-only quarantine status."""

    validate_runtime_relocations()
    return RustSurfaceSyncReport()


def sync_crate(repo_root: Path, python_root: Path, crate: str) -> NoReturn:
    """Refuse every generation attempt; retained only as a typed call boundary."""

    del repo_root, python_root
    if crate.casefold() == DELETED_CONTRACT_PACKAGE.casefold():
        resolve_python_destination(crate, "lib.rs")
    _refuse(
        "LEGACY_GENERATOR_QUARANTINED",
        "Rust surface generation is quarantined pending a separately designed mirror rail",
    )


def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Report the explicit quarantine of the legacy Rust surface generator."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="retained for callers; quarantine still returns a refusal exit status",
    )
    parser.parse_args(list(argv) if argv is not None else None)

    try:
        report = legacy_generator_status()
    except RustSurfaceSyncRefusal as exc:
        print(json.dumps(exc.to_dict(), sort_keys=True), file=sys.stderr)
        return 2
    print(json.dumps(report.to_dict(), sort_keys=True))
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
