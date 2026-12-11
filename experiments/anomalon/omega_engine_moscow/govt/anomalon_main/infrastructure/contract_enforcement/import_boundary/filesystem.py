"""Filesystem application service for repository import-boundary audits."""

from __future__ import annotations

import io
import os
import tokenize
from collections.abc import Sequence
from pathlib import Path

from .policy import _EXCLUDED_DIRECTORY_NAMES
from .ports import PythonPathDiscoveryPort, PythonSourceReaderPort
from .reports import ContractImportBoundaryReport, ImportBoundaryViolation, _violation
from .scanner import _sort_violations, scan_forbidden_contract_imports


def _decode_python_source(path: Path) -> str:
    raw = path.read_bytes()
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        encoding, _ = tokenize.detect_encoding(io.BytesIO(raw).readline)
        return raw.decode(encoding, errors="strict")


def _display_path(path: Path, root: Path) -> str:
    try:
        return path.relative_to(root).as_posix()
    except ValueError:
        return path.as_posix()


def _filesystem_alias_kind(path: Path) -> str | None:
    if path.is_symlink():
        return "SYMLINK"
    is_junction = getattr(path, "is_junction", None)
    if callable(is_junction) and is_junction():
        return "JUNCTION"
    return None


def _unresolved_absolute(path: Path) -> Path:
    return path if path.is_absolute() else Path.cwd() / path


def _path_prefixes(path: Path) -> tuple[Path, ...]:
    absolute = _unresolved_absolute(path)
    prefixes: list[Path] = []
    current = Path(absolute.anchor)
    for part in absolute.parts[1:]:
        if part == "..":
            current = current.parent
            continue
        if part == ".":
            continue
        current /= part
        prefixes.append(current)
    return tuple(prefixes)


def _first_filesystem_alias(path: Path) -> tuple[Path, str] | None:
    for prefix in _path_prefixes(path):
        kind = _filesystem_alias_kind(prefix)
        if kind is not None:
            return prefix, kind
    return None


def _filesystem_violation(
    root: Path,
    path: Path,
    code: str,
    detail: str,
) -> ImportBoundaryViolation:
    return _violation(
        path=_display_path(path, root),
        node=None,
        code=code,
        target="",
        detail=detail,
    )


def _alias_violation(root: Path, path: Path, kind: str) -> ImportBoundaryViolation:
    return _filesystem_violation(
        root,
        path,
        f"{kind}_REFUSED",
        f"filesystem {kind.lower()} is outside the auditable file graph",
    )


def _discover_python_paths(
    root: Path,
) -> tuple[list[Path], list[ImportBoundaryViolation]]:
    paths: list[Path] = []
    violations: list[ImportBoundaryViolation] = []
    for current, directory_names, file_names in os.walk(root, followlinks=False):
        current_path = Path(current)
        current_alias = _first_filesystem_alias(current_path)
        if current_alias is not None:
            alias_path, kind = current_alias
            violations.append(_alias_violation(root, alias_path, kind))
            directory_names[:] = []
            continue
        kept_directories: list[str] = []
        for name in sorted(directory_names, key=lambda value: value.encode("utf-8")):
            candidate = current_path / name
            kind = _filesystem_alias_kind(candidate)
            if kind is not None:
                violations.append(_alias_violation(root, candidate, kind))
                continue
            if name in _EXCLUDED_DIRECTORY_NAMES:
                continue
            kept_directories.append(name)
        directory_names[:] = kept_directories
        for name in sorted(file_names, key=lambda value: value.encode("utf-8")):
            if not name.endswith(".py"):
                continue
            candidate = current_path / name
            kind = _filesystem_alias_kind(candidate)
            if kind is not None:
                violations.append(_alias_violation(root, candidate, kind))
            else:
                paths.append(candidate)
    return paths, violations


def _validate_explicit_paths(
    root: Path,
    paths: Sequence[str | Path],
) -> tuple[list[Path], list[ImportBoundaryViolation]]:
    selected: list[Path] = []
    violations: list[ImportBoundaryViolation] = []
    for supplied in paths:
        candidate = Path(supplied)
        if not candidate.is_absolute():
            candidate = root / candidate
        alias = _first_filesystem_alias(candidate)
        if alias is not None:
            alias_path, kind = alias
            violations.append(_alias_violation(root, alias_path, kind))
            continue
        resolved = candidate.resolve(strict=False)
        if not resolved.is_relative_to(root):
            violations.append(
                _filesystem_violation(
                    root,
                    candidate,
                    "PATH_ESCAPE",
                    "explicit source path resolves outside the audit root",
                )
            )
        elif resolved.suffix != ".py":
            violations.append(
                _filesystem_violation(
                    root,
                    resolved,
                    "NON_PYTHON_PATH",
                    "explicit source path must end in .py",
                )
            )
        else:
            selected.append(resolved)
    return selected, violations


def audit_contract_import_boundary(
    root: str | Path,
    *,
    paths: Sequence[str | Path] | None = None,
    discover_paths: PythonPathDiscoveryPort = _discover_python_paths,
    read_source: PythonSourceReaderPort = _decode_python_source,
) -> ContractImportBoundaryReport:
    """Audit Python files under one root without following filesystem aliases."""

    requested_root = _unresolved_absolute(Path(root))
    root_alias = _first_filesystem_alias(requested_root)
    if root_alias is not None:
        alias_path, kind = root_alias
        violation = _filesystem_violation(
            requested_root,
            alias_path,
            f"ROOT_{kind}_REFUSED",
            f"audit root traverses a filesystem {kind.lower()}",
        )
        return ContractImportBoundaryReport(
            root=requested_root.as_posix(), scanned_files=0, violations=(violation,)
        )
    root_path = requested_root.resolve(strict=False)
    if not root_path.is_dir():
        violation = _filesystem_violation(
            root_path,
            root_path,
            "ROOT_NOT_DIRECTORY",
            "audit root does not exist or is not a directory",
        )
        return ContractImportBoundaryReport(
            root=root_path.as_posix(), scanned_files=0, violations=(violation,)
        )

    if paths is None:
        selected, violations = discover_paths(root_path)
    else:
        selected, violations = _validate_explicit_paths(root_path, paths)

    if not selected and not violations:
        violations.append(
            _filesystem_violation(
                root_path,
                root_path,
                "EMPTY_IMPORT_BOUNDARY_SCOPE",
                "no Python source files were selected; zero-source audits are not acceptance",
            )
        )
    scanned_files = 0
    for path in sorted(set(selected), key=lambda item: item.as_posix().encode("utf-8")):
        display = _display_path(path, root_path)
        try:
            source = read_source(path)
        except (LookupError, OSError, SyntaxError, UnicodeError) as exc:
            violations.append(
                _filesystem_violation(
                    root_path,
                    path,
                    "SOURCE_READ_ERROR",
                    f"could not decode Python source: {exc}",
                )
            )
            continue
        scanned_files += 1
        violations.extend(scan_forbidden_contract_imports(source, source_path=display))

    return ContractImportBoundaryReport(
        root=root_path.as_posix(),
        scanned_files=scanned_files,
        violations=_sort_violations(violations),
    )
