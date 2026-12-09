"""Live provider discovery and inert-surface verification."""

from __future__ import annotations

import os
import unicodedata
from pathlib import Path, PurePosixPath
from typing import Any, Callable

from anomalon.omega_engine.operations.domain.packaging.inventory_models import (
    FILESYSTEM_PROVIDER_EXACT_PATHS,
    FILESYSTEM_PROVIDER_ROOTS,
    LIVE_SURFACE_ALLOWED_DIRECTORIES,
    LIVE_SURFACE_ALLOWED_FILES,
    LIVE_SURFACE_ROOTS,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.classifier import _classify
from anomalon.omega_engine.operations.use_cases.packaging.inventory.containment_findings import (
    _casefold_spelling_findings,
    _containment_finding,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.git_utils import (
    _is_excluded,
    _relative_if_inside,
)
from anomalon.omega_engine.operations.use_cases.packaging.inventory.overlay import _has_symlink_component

_PROVIDER_DIR_NAMES = {"agents", "hooks", "rules", "skills", "spines"}
_INSTRUCTION_NAMES = {"CLAUDE.md", "AGENTS.md"}


def _walk_directories(
    root: Path,
    surface: Path,
    visit_dir: Callable[[Path, str], bool],
    visit_file: Callable[[Path], None],
) -> None:
    """Top-down walk shared by both live-provider censuses. ``visit_dir`` chooses traversal."""
    for directory, directory_names, file_names in os.walk(
        surface, topdown=True, followlinks=False
    ):
        directory_path = Path(directory)
        traversable: list[str] = []
        for name in sorted(directory_names, key=str.casefold):
            child = directory_path / name
            if visit_dir(child, child.relative_to(root).as_posix()):
                traversable.append(name)
        directory_names[:] = traversable
        for name in sorted(file_names, key=str.casefold):
            visit_file(directory_path / name)


def _discover_live_provider_paths(
    root: Path, out_dir: Path
) -> tuple[set[str], list[dict[str, Any]]]:
    """Discover the live provider namespace deterministically without Git."""
    out_relative = _relative_if_inside(root, out_dir)
    discovered: set[str] = set()

    def normalize(relative: str) -> str:
        return unicodedata.normalize("NFC", relative.replace("\\", "/"))

    def record(relative: str) -> None:
        normalized = normalize(relative)
        if not _is_excluded(normalized, out_relative):
            discovered.add(normalized)

    for relative_root in FILESYSTEM_PROVIDER_ROOTS:
        _scan_provider_root(root, relative_root, out_relative, record)
    for relative in FILESYSTEM_PROVIDER_EXACT_PATHS:
        candidate = root / Path(*PurePosixPath(relative).parts)
        if os.path.lexists(candidate):
            record(relative)
    _scan_instruction_files(root, out_relative, record)
    return discovered, _provider_residuals(root, out_relative, normalize)


def _scan_provider_root(
    root: Path,
    relative_root: str,
    out_relative: str | None,
    record: Callable[[str], None],
) -> None:
    surface = root / Path(*PurePosixPath(relative_root).parts)
    if not os.path.lexists(surface):
        return
    if surface.is_symlink() or not surface.is_dir():
        record(relative_root)
        return

    def visit_dir(child: Path, child_relative: str) -> bool:
        if _is_excluded(child_relative, out_relative):
            return False
        if child.is_symlink():
            record(child_relative)
            return False
        return True

    def visit_file(path: Path) -> None:
        record(path.relative_to(root).as_posix())

    _walk_directories(root, surface, visit_dir, visit_file)


def _scan_instruction_files(
    root: Path, out_relative: str | None, record: Callable[[str], None]
) -> None:
    def visit_dir(child: Path, child_relative: str) -> bool:
        return not _is_excluded(child_relative, out_relative) and not child.is_symlink()

    def visit_file(path: Path) -> None:
        if path.name in _INSTRUCTION_NAMES:
            record(path.relative_to(root).as_posix())

    _walk_directories(root, root, visit_dir, visit_file)


def _provider_residuals(
    root: Path, out_relative: str | None, normalize: Callable[[str], str]
) -> list[dict[str, Any]]:
    residuals: list[dict[str, Any]] = []
    for provider_root in (root / ".claude", root / ".codex"):
        if not provider_root.is_dir() or provider_root.is_symlink():
            continue
        for child in sorted(provider_root.iterdir(), key=lambda item: item.name.casefold()):
            residual = _provider_residual(root, child, out_relative, normalize)
            if residual is not None:
                residuals.append(residual)
    return residuals


def _provider_residual(
    root: Path, child: Path, out_relative: str | None, normalize: Callable[[str], str]
) -> dict[str, Any] | None:
    relative = child.relative_to(root).as_posix()
    if _is_excluded(relative, out_relative):
        return None
    if child.is_dir() and not child.is_symlink() and child.name in _PROVIDER_DIR_NAMES:
        return None
    if child.is_file() and _classify(relative) is not None:
        return None
    return {
        "code": "unclassified-provider-root",
        "path": normalize(relative),
        "terminal": "OpenObstruction",
        "message": (
            "Provider root contains a live surface outside the closed "
            "A00 discovery classes."
        ),
    }


def _verify_live_surfaces(
    root: Path, out_dir: Path, locked_paths: set[str]
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    findings.extend(_missing_live_directories(root))
    findings.extend(_carrier_findings(root))
    findings.extend(_extra_live_surface_findings(root))
    findings.extend(_live_census_findings(root, out_dir, locked_paths))
    return findings


def _missing_live_directories(root: Path) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    for relative in sorted(LIVE_SURFACE_ALLOWED_DIRECTORIES):
        relative_path = PurePosixPath(relative)
        surface = root / Path(*relative_path.parts)
        if _has_symlink_component(root, relative_path) or not surface.is_dir():
            findings.append(
                _containment_finding(
                    "live-surface-missing-or-unsafe",
                    relative,
                    "Required inert live-provider directory is absent, unsafe, or not a directory.",
                )
            )
    return findings


def _carrier_findings(root: Path) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    for relative in sorted(LIVE_SURFACE_ALLOWED_FILES):
        _check_carrier(root, relative, findings)
    return findings


def _check_carrier(root: Path, relative: str, findings: list[dict[str, str]]) -> None:
    relative_path = PurePosixPath(relative)
    carrier = root / Path(*relative_path.parts)
    if _has_symlink_component(root, relative_path) or not carrier.is_file():
        findings.append(
            _containment_finding(
                "live-surface-carrier-missing-or-unsafe",
                relative,
                "Required inert .gitkeep carrier is absent, unsafe, or not a file.",
            )
        )
        return
    try:
        carrier_data = carrier.read_bytes()
    except OSError:
        findings.append(
            _containment_finding(
                "live-surface-carrier-missing-or-unsafe",
                relative,
                "Required inert .gitkeep carrier cannot be read.",
            )
        )
        return
    if carrier_data:
        findings.append(
            _containment_finding(
                "live-surface-carrier-nonempty",
                relative,
                "Required inert .gitkeep carrier must contain exactly zero bytes.",
            )
        )


def _extra_live_surface_findings(root: Path) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    for relative in LIVE_SURFACE_ROOTS:
        relative_path = PurePosixPath(relative)
        surface = root / Path(*relative_path.parts)
        if _has_symlink_component(root, relative_path) or not surface.is_dir():
            continue
        _walk_one_live_root(root, surface, findings)
    return findings


def _walk_one_live_root(root: Path, surface: Path, findings: list[dict[str, str]]) -> None:
    for directory, directory_names, file_names in os.walk(
        surface, topdown=True, followlinks=False
    ):
        directory_path = Path(directory)
        traversable: list[str] = []
        for name in sorted(directory_names):
            _note_live_child_dir(root, directory_path / name, traversable, findings)
        directory_names[:] = traversable
        for name in sorted(file_names):
            _note_live_child_file(root, directory_path / name, findings)


def _note_live_child_dir(
    root: Path, child: Path, traversable: list[str], findings: list[dict[str, str]]
) -> None:
    child_relative = child.relative_to(root).as_posix()
    if _has_symlink_component(root, PurePosixPath(child_relative)):
        findings.append(
            _containment_finding(
                "live-surface-symlink-or-reparse",
                child_relative,
                "Live provider surface contains a symlink or reparse component.",
            )
        )
        return
    if child_relative not in LIVE_SURFACE_ALLOWED_DIRECTORIES:
        findings.append(
            _containment_finding(
                "live-surface-extra-directory",
                child_relative,
                "Live provider surface contains a directory outside the closed inert tree.",
            )
        )
    traversable.append(child.name)


def _note_live_child_file(root: Path, child: Path, findings: list[dict[str, str]]) -> None:
    child_relative = child.relative_to(root).as_posix()
    if child_relative not in LIVE_SURFACE_ALLOWED_FILES:
        findings.append(
            _containment_finding(
                "live-surface-extra-file",
                child_relative,
                "Live provider surface contains a file outside the closed .gitkeep allowlist.",
            )
        )


def _live_census_findings(
    root: Path, out_dir: Path, locked_paths: set[str]
) -> list[dict[str, str]]:
    findings: list[dict[str, str]] = []
    discovered, residuals = _discover_live_provider_paths(root, out_dir)
    for residual in residuals:
        findings.append(
            _containment_finding(
                f"live-{residual['code']}",
                str(residual["path"]),
                str(residual["message"]),
            )
        )
    findings.extend(
        _casefold_spelling_findings(
            discovered,
            locked_paths,
            collision_code="live-provider-casefold-collision",
            mismatch_code="live-provider-spelling-mismatch",
            surface_label="Live provider census",
        )
    )
    locked_keys = {path.casefold() for path in locked_paths}
    for path in sorted(discovered):
        if path in locked_paths or path.casefold() in locked_keys:
            continue
        findings.append(
            _containment_finding(
                "unexpected-live-source",
                path,
                "Live agent-system source is absent from the containment lock.",
            )
        )
    return findings
