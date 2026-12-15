"""Fresh nonce-scoped local-CI invocation and cleanup lifecycle."""

from __future__ import annotations

import os
import secrets
import shutil
import tempfile
from dataclasses import dataclass
from pathlib import Path

from .review_contracts import (
    _LOWER_SHA256,
    CleanupResult,
    CleanupStatus,
    LocalCiReviewerInvocation,
    LocalCiReviewRequest,
    ReviewRefusal,
)
from .review_runtime import (
    _canonical_existing_path,
    _inside_root,
    _path_has_reparse_attribute,
    _require_commit_oid,
    resolve_local_ci_runner,
    resolve_pinned_interpreter,
)
from .review_trusted_runtime import resolve_trusted_verifier_context


def create_local_ci_invocation(request: LocalCiReviewRequest) -> LocalCiReviewerInvocation:
    root = _canonical_existing_path(request.repository, label="audited repository")
    pr_label = request.expected_head[:12]
    head = _require_commit_oid(request.expected_head, field="expected_head")
    main = _require_commit_oid(request.expected_main, field="expected_main")
    trusted_context = resolve_trusted_verifier_context(
        root,
        trusted_repository=request.trusted_repository,
        trusted_head=request.trusted_head,
    )
    runner = resolve_local_ci_runner(trusted_context.repository)
    interpreter = resolve_pinned_interpreter(root)
    nonce, temporary_directory, receipt_file = _new_receipt_target(root, pr_label)
    command = _local_ci_command(
        _LocalCiCommandParts(
            interpreter, root, trusted_context.head_oid, head, main, nonce, receipt_file
        )
    )
    return LocalCiReviewerInvocation(
        repository=root,
        trusted_repository=trusted_context.repository,
        trusted_head=trusted_context.head_oid,
        runner=runner,
        interpreter=interpreter,
        expected_head=head,
        expected_main=main,
        nonce=nonce,
        temporary_directory=temporary_directory,
        receipt_file=receipt_file,
        command=command,
    )


def _make_receipt_temporary_directory(repository: Path, pr_label: str) -> Path:
    directory = Path(tempfile.mkdtemp(prefix=f"omega-review-pr-{pr_label}-receipt-"))
    try:
        canonical = _canonical_existing_path(directory, label="receipt temporary directory")
        if _inside_root(repository, canonical):
            raise ReviewRefusal(
                "RECEIPT_DIRECTORY_INSIDE_LOCUS",
                "reviewer receipt directory must be outside audited repository",
            )
        if any(canonical.iterdir()):
            raise ReviewRefusal(
                "FOREIGN_RECEIPT_DIRECTORY", "fresh receipt directory is not empty"
            )
        return canonical
    except Exception:
        try:
            if directory.is_dir() and not directory.is_symlink() and not any(directory.iterdir()):
                directory.rmdir()
        except OSError:
            pass
        raise


def _new_receipt_target(repository: Path, pr_label: str) -> tuple[str, Path, Path]:
    nonce = secrets.token_hex(32)
    if _LOWER_SHA256.fullmatch(nonce) is None:
        raise ReviewRefusal("NONCE_GENERATION_FAILED", "nonce is not lowercase 256-bit hex")
    directory = _make_receipt_temporary_directory(repository, pr_label)
    receipt_file = directory / f"local-ci-{nonce}.json"
    if receipt_file.exists() or receipt_file.is_symlink():
        cleanup = cleanup_owned_directory(directory)
        raise ReviewRefusal(
            "NONCE_REUSE_REFUSED", f"fresh receipt target exists; cleanup={cleanup.status.value}"
        )
    return nonce, directory, receipt_file


@dataclass(frozen=True, slots=True)
class _LocalCiCommandParts:
    interpreter: Path
    repository: Path
    trusted_head: str
    expected_head: str
    expected_main: str
    nonce: str
    receipt_file: Path


def _local_ci_command(parts: _LocalCiCommandParts) -> tuple[str, ...]:
    return (
        str(parts.interpreter), "-B", "-m",
        "omega_engine_operations.entrypoints.local_ci",
        "--repository", str(parts.repository),
        "--trusted-head", parts.trusted_head,
        "--expected-head", parts.expected_head,
        "--expected-main", parts.expected_main,
        "--nonce", parts.nonce,
        "--report-file", str(parts.receipt_file),
    )


def cleanup_owned_directory(directory: Path) -> CleanupResult:
    exact = Path(os.path.abspath(directory))
    try:
        if not exact.is_dir() or exact.is_symlink() or _path_has_reparse_attribute(exact):
            raise ReviewRefusal(
                "TEMP_CLEANUP_REFUSED", "owned temporary directory is missing or reparse"
            )
        shutil.rmtree(exact)
        if exact.exists() or exact.is_symlink():
            raise ReviewRefusal(
                "TEMP_CLEANUP_FAILED", "owned temporary directory remains after cleanup"
            )
        return CleanupResult(CleanupStatus.SUCCEEDED, str(exact), "removed")
    except Exception as error:  # noqa: BLE001 - cleanup must report host failures
        return CleanupResult(CleanupStatus.FAILED, str(exact), str(error))
