"""Infrastructure file storage and atomic receipt persistence for local_ci Bounded Context.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/infrastructure/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:infrastructure:cicd:storage:v1
Scope fence: Bounded receipt reads, validated output destination paths, and fsynced atomic replacement; creates no execution authority.
"""

from __future__ import annotations

import contextlib
import os
import stat
import tempfile
from pathlib import Path, PureWindowsPath
from typing import Any

from anomalon.omega_engine.operations.domain.cicd import LocalCiExecutionReceiptV3
from anomalon.omega_engine.operations.domain.cicd.constants import (
    _CONCRETE_PATH_TYPE,
    MAX_RECEIPT_BYTES,
)
from anomalon.omega_engine.operations.domain.cicd.errors import (
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
)
from anomalon.omega_engine.operations.infrastructure.cicd.serialization import (
    canonical_local_ci_json_bytes,
    parse_local_ci_receipt,
)


def get_receipt_path(output_dir: Path, filename: str) -> Path:
    """Create ``output_dir`` and return a validated direct-child receipt path."""
    candidate = Path(filename)
    if (
        not filename
        or candidate.is_absolute()
        or PureWindowsPath(filename).is_absolute()
        or candidate.name != filename
        or "/" in filename
        or "\\" in filename
        or filename in {".", ".."}
    ):
        raise ValueError("filename must be one nonempty relative path component")

    destination = Path(output_dir)
    destination.mkdir(parents=True, exist_ok=True)
    return destination / filename


def _read_receipt_buffer_once(path: Path) -> bytes:
    """Open once and perform one bounded max-plus-one receipt read."""
    try:
        with path.open("rb") as stream:
            data = stream.read(MAX_RECEIPT_BYTES + 1)
    except (OSError, TypeError, ValueError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.IO_ERROR,
            f"cannot read receipt file: {error}",
        ) from error
    if len(data) > MAX_RECEIPT_BYTES:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INPUT_TOO_LARGE,
            "receipt exceeds the byte ceiling",
        )
    return data


def load_local_ci_receipt(path: str | os.PathLike[str]) -> LocalCiExecutionReceiptV3:
    """Read and strictly parse one receipt file."""
    try:
        exact_path = Path(path)
    except (TypeError, ValueError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.IO_ERROR,
            f"cannot read receipt file: {error}",
        ) from error
    return parse_local_ci_receipt(_read_receipt_buffer_once(exact_path))


def _path_is_reparse_point(path: Path) -> bool:
    try:
        metadata = os.lstat(path)
    except FileNotFoundError:
        return False
    except (OSError, ValueError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.IO_ERROR,
            f"cannot inspect atomic-write path component: {error}",
        ) from error
    windows_reparse_flag = getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0x400)
    file_attributes = getattr(metadata, "st_file_attributes", 0)
    return stat.S_ISLNK(metadata.st_mode) or bool(
        file_attributes & windows_reparse_flag
    )


def _validate_atomic_target(path: Any) -> Path:
    if not isinstance(path, Path) or path.__class__ is not _CONCRETE_PATH_TYPE:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            "atomic receipt target must be an exact concrete pathlib.Path",
        )
    if not _is_normalized_scalar_path(path):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            "atomic receipt target is not a normalized scalar file path",
        )
    try:
        target = path.absolute()
    except (OSError, RuntimeError, ValueError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            "atomic receipt target cannot be normalized",
        ) from error
    _validate_atomic_parent(target.parent)
    _validate_existing_atomic_target(target)
    return target


def _is_normalized_scalar_path(path: Path) -> bool:
    path_text = str(path)
    return bool(path_text) and not (
        "\0" in path_text
        or any(character in path_text for character in ("\n", "\r", "\t"))
        or any(part in {".", ".."} for part in path.parts)
        or path.name in {"", ".", ".."}
    )


def _validate_atomic_parent(parent: Path) -> None:
    cursor = parent
    while True:
        if _path_is_reparse_point(cursor):
            raise LocalCiReceiptError(
                LocalCiReceiptErrorCode.REPARSE_POINT_REFUSED,
                f"atomic receipt parent is a symlink, junction, or reparse point: {cursor}",
            )
        if cursor == cursor.parent:
            break
        cursor = cursor.parent
    try:
        parent_metadata = os.lstat(parent)
    except (OSError, ValueError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            "atomic receipt parent must be an existing directory",
        ) from error
    if not stat.S_ISDIR(parent_metadata.st_mode):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            "atomic receipt parent must be an existing directory",
        )


def _validate_existing_atomic_target(target: Path) -> None:
    if not os.path.lexists(target):
        return
    if _path_is_reparse_point(target):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.REPARSE_POINT_REFUSED,
            "atomic receipt target must not be a symlink or reparse point",
        )
    try:
        target_metadata = os.lstat(target)
    except (OSError, ValueError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.IO_ERROR,
            "cannot inspect existing atomic receipt target",
        ) from error
    if not stat.S_ISREG(target_metadata.st_mode):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            "existing atomic receipt target must be a regular file",
        )


def _fsync_parent_directory(parent: Path) -> None:
    """Fsync a directory where the host exposes POSIX directory descriptors."""
    if os.name == "nt":
        return
    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0)
    descriptor = os.open(parent, flags)
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)


def _cleanup_atomic_temp(
    descriptor: int | None, temporary: Path | None
) -> None:
    if descriptor is not None:
        os.close(descriptor)
    if temporary is not None:
        with contextlib.suppress(OSError):
            temporary.unlink(missing_ok=True)


def write_local_ci_receipt_atomic(
    path: Path, receipt: LocalCiExecutionReceiptV3
) -> None:
    """Persist via a same-directory, file-fsynced atomic replacement."""
    target = _validate_atomic_target(path)
    data = canonical_local_ci_json_bytes(receipt)
    temporary: Path | None = None
    descriptor: int | None = None
    try:
        descriptor, temporary_name = tempfile.mkstemp(
            prefix=f".{target.name}.", suffix=".tmp", dir=target.parent
        )
        temporary = Path(temporary_name)
        with os.fdopen(descriptor, "wb", closefd=True) as stream:
            descriptor = None
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        _fsync_parent_directory(target.parent)
        _validate_atomic_target(target)
        os.replace(temporary, target)
        temporary = None
        _fsync_parent_directory(target.parent)
    except (OSError, RuntimeError, ValueError) as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.IO_ERROR,
            f"atomic receipt write failed: {error}",
        ) from error
    finally:
        _cleanup_atomic_temp(descriptor, temporary)


class AtomicReceiptSink:
    """Concrete ReceiptSinkProtocol adapter persisting receipts atomically."""

    def write_receipt(
        self, receipt: LocalCiExecutionReceiptV3, destination_path: Path
    ) -> None:
        write_local_ci_receipt_atomic(destination_path, receipt)
