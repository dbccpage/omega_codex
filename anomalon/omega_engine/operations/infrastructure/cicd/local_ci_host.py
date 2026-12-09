"""Canonical orchestration adapter for strict authority-null local CI."""

from __future__ import annotations

import argparse
import os
import sys
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Final

from pydantic import ValidationError

from anomalon.omega_engine.operations.domain.cicd import (
    LocalCiExecutionReceiptV3,
    LocalCiInvocationV1,
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
    LocalCiVerificationInputsV1,
    TrustedEvaluatorAnchorV1,
    get_local_ci_serializer,
)
from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_execution import _execute_gate_catalog
from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_repository import (
    _assert_worktree_bindings,
    _build_candidate_manifest,
    _build_evaluator_anchors,
    _GitRepository,
    _open_repository,
    build_candidate_manifest,
    derive_trusted_evaluator_baseline,
    identity_gate_disposition,
    read_blob_by_oid,
    resolve_blob_oid,
    validate_candidate_evaluator_anchors,
)
from anomalon.omega_engine.operations.infrastructure.cicd.local_ci_runtime import (
    _assert_no_reparse_ancestors,
    _inside_root,
    _refuse,
    _require_commit_oid,
    _require_sha256,
    _same_path,
    repo_root,
)
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import build_local_ci_receipt
from anomalon.omega_engine.operations.use_cases.cicd.receipt_verifier import verify_local_ci_receipt

_REPORT_PREFIX: Final = "local-ci-"

def _observe_repository(
    repository: _GitRepository, *, expected_head: str, expected_main: str
) -> tuple[str, str]:
    repository.assert_repository_floor()
    repository.assert_clean()
    observed_head = repository.observe_head()
    observed_main = repository.observe_origin_main()
    if observed_head != expected_head:
        raise _refuse("observed HEAD does not equal expected_head")
    if observed_main != expected_main:
        raise _refuse("observed refs/remotes/origin/main does not equal expected_main")
    repository.assert_base_relation(
        expected_main=expected_main,
        expected_head=expected_head,
    )
    return observed_head, observed_main


def _construct_invocation(
    repository: _GitRepository,
    *,
    expected_head: str,
    expected_main: str,
    nonce: str,
) -> LocalCiInvocationV1:
    observed_head, observed_main = _observe_repository(
        repository,
        expected_head=expected_head,
        expected_main=expected_main,
    )
    manifest = _build_candidate_manifest(
        repository,
        expected_main=expected_main,
        expected_head=expected_head,
    )
    anchors = _build_evaluator_anchors(repository, expected_head=expected_head)
    _assert_worktree_bindings(repository, manifest=manifest, anchors=anchors)
    return LocalCiInvocationV1(
        expected_head=expected_head,
        observed_head_before=observed_head,
        expected_main=expected_main,
        observed_main_before=observed_main,
        nonce=nonce,
        gate_catalog_sha256=get_local_ci_serializer().canonical_gate_catalog_sha256(),
        candidate_manifest=manifest,
        evaluator_anchors=anchors,
    )


def execute_local_ci_invocation(
    repository: str | os.PathLike[str],
    *,
    invocation: LocalCiInvocationV1,
) -> LocalCiExecutionReceiptV3:
    """Reobserve exact inputs, run the catalog, and build a strict receipt."""

    if type(invocation) is not LocalCiInvocationV1:
        raise _refuse("invocation must be the exact protocol model")
    git = _open_repository(repository)
    current = _construct_invocation(
        git,
        expected_head=invocation.expected_head,
        expected_main=invocation.expected_main,
        nonce=invocation.nonce,
    )
    if current != invocation:
        raise _refuse("invocation manifest or evaluator anchors changed before run")
    results = _execute_gate_catalog(git, manifest=invocation.candidate_manifest)
    observed_head_after, observed_main_after = _observe_repository(
        git,
        expected_head=invocation.expected_head,
        expected_main=invocation.expected_main,
    )
    return build_local_ci_receipt(
        invocation,
        observed_head_after=observed_head_after,
        observed_main_after=observed_main_after,
        results=results,
    )


def execute_trusted_local_ci_invocation(
    candidate_repository: str | os.PathLike[str],
    *,
    invocation: LocalCiInvocationV1,
    trusted_repository: str | os.PathLike[str],
    trusted_head: str,
    trusted_baseline: tuple[TrustedEvaluatorAnchorV1, ...],
) -> LocalCiExecutionReceiptV3:
    """Execute trusted orchestration only after two exact baseline censuses."""

    if type(invocation) is not LocalCiInvocationV1:
        raise _refuse("invocation must be the exact protocol model")
    derived_baseline = derive_trusted_evaluator_baseline(
        trusted_repository,
        trusted_head=trusted_head,
    )
    if derived_baseline != trusted_baseline:
        raise _refuse("trusted evaluator baseline changed before execution")
    candidate_anchors = validate_candidate_evaluator_anchors(
        candidate_repository,
        candidate_head=invocation.expected_head,
        trusted_baseline=derived_baseline,
    )
    if candidate_anchors != invocation.evaluator_anchors:
        raise _refuse("invocation anchors differ from trusted evaluator baseline")

    candidate = _open_repository(candidate_repository)
    current = _construct_invocation(
        candidate,
        expected_head=invocation.expected_head,
        expected_main=invocation.expected_main,
        nonce=invocation.nonce,
    )
    if current != invocation:
        raise _refuse("invocation manifest or evaluator anchors changed before run")

    # Repeat immediately before the first gate spawn.  Candidate result/status
    # records never enter this path; this trusted host constructs every result.
    validate_candidate_evaluator_anchors(
        candidate_repository,
        candidate_head=invocation.expected_head,
        trusted_baseline=derived_baseline,
    )
    final_trusted_baseline = derive_trusted_evaluator_baseline(
        trusted_repository,
        trusted_head=trusted_head,
    )
    if (
        final_trusted_baseline != trusted_baseline
        or final_trusted_baseline != derived_baseline
    ):
        raise _refuse("trusted evaluator baseline changed at dispatch boundary")
    results = _execute_gate_catalog(
        candidate,
        manifest=invocation.candidate_manifest,
    )
    observed_head_after, observed_main_after = _observe_repository(
        candidate,
        expected_head=invocation.expected_head,
        expected_main=invocation.expected_main,
    )
    return build_local_ci_receipt(
        invocation,
        observed_head_after=observed_head_after,
        observed_main_after=observed_main_after,
        results=results,
    )


def observe_local_ci_verification_inputs(
    repository: str | os.PathLike[str],
    *,
    receipt: LocalCiExecutionReceiptV3,
    expected_results_sha256: str,
) -> LocalCiVerificationInputsV1:
    """Independently remeasure every repository binding used by verification."""

    if type(receipt) is not LocalCiExecutionReceiptV3:
        raise _refuse("receipt must be the exact protocol model")
    expected_results_sha256 = _require_sha256(
        expected_results_sha256,
        field="expected_results_sha256",
    )
    git = _open_repository(repository)
    observed_head_before, observed_main_before = _observe_repository(
        git,
        expected_head=receipt.expected_head,
        expected_main=receipt.expected_main,
    )
    manifest = _build_candidate_manifest(
        git,
        expected_main=receipt.expected_main,
        expected_head=receipt.expected_head,
    )
    anchors = _build_evaluator_anchors(git, expected_head=receipt.expected_head)
    _assert_worktree_bindings(git, manifest=manifest, anchors=anchors)
    observed_head_after, observed_main_after = _observe_repository(
        git,
        expected_head=receipt.expected_head,
        expected_main=receipt.expected_main,
    )
    return LocalCiVerificationInputsV1(
        observed_head_before=observed_head_before,
        observed_head_after=observed_head_after,
        observed_main_before=observed_main_before,
        observed_main_after=observed_main_after,
        expected_results_sha256=expected_results_sha256,
        candidate_manifest=manifest,
        evaluator_anchors=anchors,
    )


def _validate_report_target(report_file: Path, *, nonce: str, root: Path) -> Path:
    if not report_file.is_absolute():
        raise _refuse(
            "report file must be absolute",
            code=LocalCiReceiptErrorCode.INVALID_PATH,
        )
    target = Path(os.path.abspath(report_file))
    if target.name != f"{_REPORT_PREFIX}{nonce}.json":
        raise _refuse(
            "report file name must be exactly nonce-scoped as local-ci-<nonce>.json",
            code=LocalCiReceiptErrorCode.INVALID_PATH,
        )
    if _inside_root(root, target):
        raise _refuse(
            "report file must be outside the audited repository",
            code=LocalCiReceiptErrorCode.INVALID_PATH,
        )
    if target.exists() or target.is_symlink():
        raise _refuse("fresh nonce report target must not already exist")
    parent = target.parent
    if not parent.is_dir():
        raise _refuse(
            "report parent must already exist",
            code=LocalCiReceiptErrorCode.INVALID_PATH,
        )
    _assert_no_reparse_ancestors(parent)
    try:
        resolved_parent = parent.resolve(strict=True)
    except OSError as error:
        raise _refuse(
            f"report parent cannot be canonically resolved: {error}",
            code=LocalCiReceiptErrorCode.INVALID_PATH,
        ) from error
    if not _same_path(parent, resolved_parent):
        raise _refuse(
            "report parent must be an exact canonical path",
            code=LocalCiReceiptErrorCode.INVALID_PATH,
        )
    return target


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="local_ci")
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--trusted-head", required=True)
    parser.add_argument("--expected-head", required=True)
    parser.add_argument("--expected-main", required=True)
    parser.add_argument("--nonce", required=True)
    parser.add_argument("--report-file", type=Path, required=True)
    return parser


def main(
    argv: Sequence[str] | None = None,
    *,
    receipt_writer: Callable[[Path, LocalCiExecutionReceiptV3], None] | None = None,
) -> int:
    """Execute one exact invocation and emit one digest line after verification."""

    arguments = _parser().parse_args(argv)
    try:
        expected_head = _require_commit_oid(
            arguments.expected_head,
            field="expected_head",
        )
        expected_main = _require_commit_oid(
            arguments.expected_main,
            field="expected_main",
        )
        nonce = _require_sha256(arguments.nonce, field="nonce")
        trusted_head = _require_commit_oid(
            arguments.trusted_head,
            field="trusted_head",
        )
        trusted_root = repo_root()
        trusted_baseline = derive_trusted_evaluator_baseline(
            trusted_root,
            trusted_head=trusted_head,
        )
        root = Path(os.path.abspath(arguments.repository))
        validate_candidate_evaluator_anchors(
            root,
            candidate_head=expected_head,
            trusted_baseline=trusted_baseline,
        )
        report_file = _validate_report_target(
            arguments.report_file,
            nonce=nonce,
            root=root,
        )
        git = _open_repository(root)
        invocation = _construct_invocation(
            git,
            expected_head=expected_head,
            expected_main=expected_main,
            nonce=nonce,
        )
        receipt = execute_trusted_local_ci_invocation(
            root,
            invocation=invocation,
            trusted_repository=trusted_root,
            trusted_head=trusted_head,
            trusted_baseline=trusted_baseline,
        )
        external_results_sha256 = receipt.results_sha256
        if receipt_writer is None:
            raise _refuse(
                "receipt writer port was not supplied by the composition root",
                code=LocalCiReceiptErrorCode.VERIFIER_ADAPTER_UNAVAILABLE,
            )
        receipt_writer(report_file, receipt)
        verification_inputs = observe_local_ci_verification_inputs(
            root,
            receipt=receipt,
            expected_results_sha256=external_results_sha256,
        )
        verify_local_ci_receipt(
            receipt,
            expected_head=expected_head,
            expected_main=expected_main,
            nonce=nonce,
            verification_inputs=verification_inputs,
        )
    except (LocalCiReceiptError, ValidationError) as error:
        print(f"local_ci: REFUSED: {error}", file=sys.stderr)
        return 2
    print(f"OMEGA_LOCAL_CI_RESULTS_SHA256={external_results_sha256}")
    return 0


__all__ = (
    "build_candidate_manifest",
    "derive_trusted_evaluator_baseline",
    "execute_local_ci_invocation",
    "execute_trusted_local_ci_invocation",
    "identity_gate_disposition",
    "main",
    "observe_local_ci_verification_inputs",
    "read_blob_by_oid",
    "repo_root",
    "resolve_blob_oid",
    "validate_candidate_evaluator_anchors",
)
