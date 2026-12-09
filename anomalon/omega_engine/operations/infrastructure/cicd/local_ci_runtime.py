"""Hardened operating-system boundary for the local-CI host."""

from __future__ import annotations

import os
import re
import shutil
import stat
import unicodedata
from collections.abc import Mapping
from pathlib import Path, PurePosixPath
from typing import Final

from anomalon.omega_engine.operations.domain.cicd import (
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
)

_LOWER_COMMIT_OID: Final = re.compile(r"^[0-9a-f]{40}$")
_LOWER_SHA256: Final = re.compile(r"^[0-9a-f]{64}$")
_FORBIDDEN_GIT_ENV_EXACT: Final = frozenset(
    {
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_ATTR_SOURCE",
        "GIT_CEILING_DIRECTORIES",
        "GIT_COMMON_DIR",
        "GIT_CONFIG",
        "GIT_CONFIG_COUNT",
        "GIT_CONFIG_GLOBAL",
        "GIT_CONFIG_NOSYSTEM",
        "GIT_CONFIG_PARAMETERS",
        "GIT_CONFIG_SYSTEM",
        "GIT_DIR",
        "GIT_DISCOVERY_ACROSS_FILESYSTEM",
        "GIT_EXTERNAL_DIFF",
        "GIT_INDEX_FILE",
        "GIT_NAMESPACE",
        "GIT_OBJECT_DIRECTORY",
        "GIT_REPLACE_REF_BASE",
        "GIT_SHALLOW_FILE",
        "GIT_WORK_TREE",
    }
)
_FORBIDDEN_GIT_ENV_PREFIXES: Final = ("GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_")
_CHILD_ENV_ALLOWLIST: Final = frozenset(
    {
        "ALLUSERSPROFILE",
        "APPDATA",
        "CARGO_HOME",
        "COMSPEC",
        "HOMEDRIVE",
        "HOMEPATH",
        "LANG",
        "LC_ALL",
        "LOCALAPPDATA",
        "NUMBER_OF_PROCESSORS",
        "OS",
        "PATH",
        "PATHEXT",
        "PROCESSOR_ARCHITECTURE",
        "PROCESSOR_IDENTIFIER",
        "PROGRAMDATA",
        "PROGRAMFILES",
        "PROGRAMFILES(X86)",
        "PROGRAMW6432",
        "RUSTUP_HOME",
        "SYSTEMDRIVE",
        "SYSTEMROOT",
        "TEMP",
        "TMP",
        "TMPDIR",
        "USERPROFILE",
        "WINDIR",
    }
)


def repo_root() -> Path:
    """Return the lexical repository root containing this canonical script."""

    return Path(__file__).absolute().parents[3]


def _refuse(
    message: str,
    *,
    code: LocalCiReceiptErrorCode = LocalCiReceiptErrorCode.INVALID_RECORD,
) -> LocalCiReceiptError:
    return LocalCiReceiptError(code, message)


def _require_commit_oid(value: object, *, field: str) -> str:
    if not isinstance(value, str) or _LOWER_COMMIT_OID.fullmatch(value) is None:
        raise _refuse(f"{field} must be a full lowercase SHA-1 commit OID")
    return value


def _require_sha256(value: object, *, field: str) -> str:
    if not isinstance(value, str) or _LOWER_SHA256.fullmatch(value) is None:
        raise _refuse(f"{field} must be a lowercase SHA-256 digest")
    return value


def _normalize_repo_path(value: object, *, field: str = "repository path") -> str:
    if not isinstance(value, str) or not value or value != value.strip():
        raise _refuse(f"{field} must be a non-empty string without edge whitespace")
    if unicodedata.normalize("NFC", value) != value:
        raise _refuse(f"{field} must be NFC-normalized")
    if any(unicodedata.category(character) == "Cc" for character in value):
        raise _refuse(f"{field} must not contain control characters")
    if value.startswith("/") or "\\" in value or ":" in value:
        raise _refuse(f"{field} must be a relative POSIX path")
    parsed = PurePosixPath(value)
    if any(part in {"", ".", ".."} for part in parsed.parts) or str(parsed) != value:
        raise _refuse(f"{field} must already be normalized")
    return value


def _is_app_exec_link(path: Path) -> bool:
    if os.name != "nt" or path.suffix.lower() != ".exe":
        return False
    try:
        import ctypes
        from ctypes import wintypes

        kernel32 = ctypes.windll.kernel32

        class WIN32_FIND_DATAW(ctypes.Structure):
            _fields_ = [
                ("dwFileAttributes", wintypes.DWORD),
                ("ftCreationTime", wintypes.FILETIME),
                ("ftLastAccessTime", wintypes.FILETIME),
                ("ftLastWriteTime", wintypes.FILETIME),
                ("nFileSizeHigh", wintypes.DWORD),
                ("nFileSizeLow", wintypes.DWORD),
                ("dwReserved0", wintypes.DWORD),
                ("dwReserved1", wintypes.DWORD),
                ("cFileName", ctypes.c_wchar * 260),
                ("cAlternateFileName", ctypes.c_wchar * 14),
            ]

        FindFirstFileW = kernel32.FindFirstFileW
        FindFirstFileW.argtypes = [ctypes.c_wchar_p, ctypes.POINTER(WIN32_FIND_DATAW)]
        FindFirstFileW.restype = wintypes.HANDLE

        FindClose = kernel32.FindClose
        FindClose.argtypes = [wintypes.HANDLE]
        FindClose.restype = wintypes.BOOL

        wfd = WIN32_FIND_DATAW()
        handle = FindFirstFileW(str(path), ctypes.byref(wfd))
        if handle in (wintypes.HANDLE(-1).value, -1, 0xFFFFFFFFFFFFFFFF):
            return False
        FindClose(handle)
        return bool(wfd.dwReserved0 == 0x8000001B)
    except Exception:
        return False


def _path_has_reparse_attribute(path: Path) -> bool:
    try:
        metadata = path.lstat()
    except OSError as error:
        raise _refuse(
            f"cannot inspect filesystem locus {path}: {error}",
            code=LocalCiReceiptErrorCode.IO_ERROR,
        ) from error
    attributes = getattr(metadata, "st_file_attributes", 0)
    reparse_flag = getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0x400)
    if path.is_symlink() or bool(attributes & reparse_flag):
        if _is_app_exec_link(path):
            return False
        return True
    return False


def _existing_ancestors(path: Path) -> tuple[Path, ...]:
    current = path
    ancestors: list[Path] = []
    while True:
        if current.exists() or current.is_symlink():
            ancestors.append(current)
        parent = current.parent
        if parent == current:
            break
        current = parent
    return tuple(reversed(ancestors))


def _assert_no_reparse_ancestors(path: Path) -> None:
    for locus in _existing_ancestors(path):
        if _path_has_reparse_attribute(locus):
            raise _refuse(
                f"symlink, junction, or reparse locus refused: {locus}",
                code=LocalCiReceiptErrorCode.REPARSE_POINT_REFUSED,
            )


def _same_path(left: Path, right: Path) -> bool:
    return os.path.normcase(os.path.abspath(left)) == os.path.normcase(os.path.abspath(right))


def _inside_root(root: Path, target: Path) -> bool:
    try:
        common = os.path.commonpath((str(root), str(target)))
    except ValueError:
        return False
    return os.path.normcase(os.path.abspath(common)) == os.path.normcase(os.path.abspath(root))


def _refuse_git_environment_overrides(environment: Mapping[str, str]) -> None:
    offenders: list[str] = []
    for key in environment:
        upper = key.upper()
        if upper in _FORBIDDEN_GIT_ENV_EXACT or any(
            upper.startswith(prefix) for prefix in _FORBIDDEN_GIT_ENV_PREFIXES
        ):
            offenders.append(key)
    if offenders:
        raise _refuse(
            "ambient Git repository/config/object override variables are refused: "
            + ", ".join(sorted(offenders, key=str.casefold))
        )


def _base_process_environment() -> dict[str, str]:
    source = os.environ
    environment = {
        key: value
        for key, value in source.items()
        if key.upper() in _CHILD_ENV_ALLOWLIST and key.upper() not in {"PATH", "PATHEXT"}
    }
    environment.update(
        {
            "GIT_ATTR_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_NO_REPLACE_OBJECTS": "1",
            "GIT_OPTIONAL_LOCKS": "0",
            "PYTHONDONTWRITEBYTECODE": "1",
            "PYTHONHASHSEED": "0",
            **({} if os.name == "nt" else {"PYTHONNOUSERSITE": "1"}),
            "PYTHONUTF8": "1",
            "PYTEST_DISABLE_PLUGIN_AUTOLOAD": "1",
        }
    )
    git_tool = _optional_host_tool("git")
    if git_tool is not None:
        environment["OMEGA_TRUSTED_GIT"] = git_tool
    cargo_tool = _optional_host_tool("cargo")
    if cargo_tool is not None:
        environment["OMEGA_TRUSTED_CARGO"] = cargo_tool
    return environment


def _optional_host_tool(name: str) -> str | None:
    """Absolute tool path from the parent PATH, before gate children lose it."""

    located = shutil.which(name)
    if not located:
        return None
    candidate = Path(os.path.abspath(located))
    if not candidate.is_file():
        return None
    return str(candidate)


def _canonical_executable_path(candidate: Path, *, repository_root: Path, tool_id: str) -> Path:
    """Resolve and validate the immutable filesystem locus of one executable."""

    if os.name == "nt" and _is_app_exec_link(candidate):
        return candidate
    try:
        canonical = candidate.resolve(strict=True)
    except OSError as error:
        raise _refuse(f"{tool_id} executable cannot be resolved: {error}") from error
    if not _same_path(candidate, canonical):
        raise _refuse(f"{tool_id} executable path must already be canonical")
    _assert_no_reparse_ancestors(canonical)
    if _inside_root(repository_root, canonical):
        raise _refuse(f"{tool_id} executable resolves inside the audited repository")
    if not stat.S_ISREG(canonical.stat().st_mode):
        raise _refuse(f"{tool_id} executable is not a regular file")
    return canonical


def _verify_windows_executable(canonical: Path, *, tool_id: str) -> None:
    """Verify a non-AppExecLink Windows executable has a bounded PE header."""

    if canonical.suffix.lower() != ".exe":
        raise _refuse(f"{tool_id} must resolve to an .exe binary on Windows")
    if _is_app_exec_link(canonical):
        return
    try:
        metadata = canonical.stat()
        with canonical.open("rb") as stream:
            dos_header = stream.read(64)
            if len(dos_header) < 64 or dos_header[:2] != b"MZ":
                raise _refuse(f"{tool_id} .exe does not have a complete DOS header")
            pe_offset = int.from_bytes(dos_header[60:64], "little")
            if pe_offset < 64 or pe_offset > metadata.st_size - 4:
                raise _refuse(f"{tool_id} .exe has an invalid PE header offset")
            stream.seek(pe_offset)
            signature = stream.read(4)
    except OSError as error:
        raise _refuse(f"{tool_id} executable cannot be read: {error}") from error
    if signature != b"PE\0\0":
        raise _refuse(f"{tool_id} .exe does not have a PE signature")


def _resolve_trusted_host_executable(
    executable: str,
    *,
    repository_root: Path,
    search_path: bool,
    tool_id: str,
) -> str:
    """Resolve one executable once and refuse path-mediated substitution."""

    if not isinstance(executable, str) or not executable:
        raise _refuse(f"{tool_id} executable name must be non-empty")
    located = shutil.which(executable) if search_path else executable
    if located is None:
        raise _refuse(f"{tool_id} executable is unavailable")
    candidate = Path(os.path.abspath(located))
    _assert_no_reparse_ancestors(candidate)
    if not candidate.is_file():
        raise _refuse(f"{tool_id} executable must be a regular file")
    if _inside_root(repository_root, candidate):
        raise _refuse(f"{tool_id} executable must be outside the audited repository")
    canonical = _canonical_executable_path(
        candidate, repository_root=repository_root, tool_id=tool_id
    )
    if os.name == "nt":
        _verify_windows_executable(canonical, tool_id=tool_id)
    elif not os.access(canonical, os.X_OK):
        raise _refuse(f"{tool_id} executable is not executable")
    return str(canonical)
