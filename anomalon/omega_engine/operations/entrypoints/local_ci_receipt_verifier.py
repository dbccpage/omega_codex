"""Trusted command boundary for verification of one local-CI receipt.

This module is intentionally a small composition root.  Domain contracts,
canonical serialization, storage, and receipt evaluation live in their
respective inward layers; this entry point only binds those collaborators to
the exact trusted checkout selected by the caller.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import sys
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType

from pydantic import ValidationError

from anomalon.omega_engine.operations.domain.cicd import (
    _CANONICAL_MODULE_NAME,
    _RECEIPT_DIGEST_PREFIX,
    LocalCiExecutionReceiptV3,
    LocalCiReceiptError,
    LocalCiReceiptErrorCode,
    LocalCiVerificationInputsV1,
    TrustedEvaluatorAnchorV1,
    _git_oid,
    _sha256,
)
from anomalon.omega_engine.operations.infrastructure.cicd.serialization import (
    parse_local_ci_receipt_bytes,
)
from anomalon.omega_engine.operations.infrastructure.cicd.storage import (
    _read_receipt_buffer_once,
)
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
    _rehydrate_verification_inputs,
)
from anomalon.omega_engine.operations.use_cases.cicd.receipt_verifier import (
    verify_local_ci_receipt,
)

HostObserver = Callable[..., LocalCiVerificationInputsV1 | Mapping[str, object]]
ReceiptReader = Callable[[Path], bytes]
ReceiptParser = Callable[[bytes], LocalCiExecutionReceiptV3]
ReceiptVerifier = Callable[..., LocalCiExecutionReceiptV3]


@dataclass(frozen=True)
class TrustedVerifierContext:
    """Exact trusted host module and its immutable evaluator baseline."""

    host_adapter: ModuleType
    evaluator_anchors: tuple[TrustedEvaluatorAnchorV1, ...]


@dataclass(frozen=True)
class VerifierDependencies:
    """Injectable outer-boundary operations used by :func:`main`."""

    receipt_reader: ReceiptReader
    receipt_parser: ReceiptParser
    receipt_verifier: ReceiptVerifier


def _default_dependencies() -> VerifierDependencies:
    return VerifierDependencies(
        receipt_reader=_read_receipt_buffer_once,
        receipt_parser=parse_local_ci_receipt_bytes,
        receipt_verifier=verify_local_ci_receipt,
    )


def _verification_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="local_ci_receipt_verifier")
    subcommands = parser.add_subparsers(dest="command", required=True)
    verify = subcommands.add_parser("verify")
    verify.add_argument("--trusted-repository", type=Path, required=True)
    verify.add_argument("--trusted-head", required=True)
    verify.add_argument("--repository", type=Path, required=True)
    verify.add_argument("--receipt-file", type=Path, required=True)
    verify.add_argument("--expected-head", required=True)
    verify.add_argument("--expected-main", required=True)
    verify.add_argument("--nonce", required=True)
    verify.add_argument("--expected-results-sha256", required=True)
    return parser


def _same_absolute_path(left: Path, right: Path) -> bool:
    return os.path.normcase(os.path.abspath(left)) == os.path.normcase(
        os.path.abspath(right)
    )


def _bind_canonical_module_identity() -> None:
    """Bind ``-m`` execution to one non-substitutable module object."""

    current = sys.modules.get(__name__)
    if current is None:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "running verifier module is absent from sys.modules",
        )
    if __name__ == _CANONICAL_MODULE_NAME:
        if sys.modules.get(_CANONICAL_MODULE_NAME) is not current:
            raise LocalCiReceiptError(
                LocalCiReceiptErrorCode.INVALID_RECORD,
                "canonical verifier module identity is inconsistent",
            )
        return
    if __name__ != "__main__":
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "receipt verifier must use its canonical module name",
        )
    specification = getattr(current, "__spec__", None)
    if (
        specification is None
        or specification.name != _CANONICAL_MODULE_NAME
        or __package__ != _CANONICAL_MODULE_NAME.rpartition(".")[0]
    ):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "receipt verifier must be executed with python -m "
            f"{_CANONICAL_MODULE_NAME}",
        )
    existing = sys.modules.get(_CANONICAL_MODULE_NAME)
    if existing is not None and existing is not current:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_RECORD,
            "canonical verifier module name is bound to another object",
        )
    sys.modules[_CANONICAL_MODULE_NAME] = current


def _resolve_exact_directory(path: Path, *, label: str) -> Path:
    requested = Path(os.path.abspath(path))
    try:
        resolved = requested.resolve(strict=True)
    except OSError as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            f"{label} repository cannot resolve: {error}",
        ) from error
    if not _same_absolute_path(requested, resolved) or not resolved.is_dir():
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            f"{label} repository must be an exact canonical directory",
        )
    return resolved


def _require_disjoint_roots(trusted: Path, candidate: Path) -> None:
    try:
        common = Path(os.path.commonpath((str(trusted), str(candidate))))
    except ValueError:
        return
    if _same_absolute_path(common, trusted) or _same_absolute_path(common, candidate):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            "trusted and candidate repositories must be disjoint",
        )


def _require_module_locus(
    observed_file: str,
    expected_file: Path,
    *,
    label: str,
) -> None:
    try:
        observed = Path(observed_file).resolve(strict=True)
        expected = expected_file.resolve(strict=True)
    except OSError as error:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            f"trusted {label} module is missing: {error}",
        ) from error
    if not _same_absolute_path(observed, expected):
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.INVALID_PATH,
            f"trusted {label} module locus drifted from trusted repository",
        )


def _bind_trusted_verifier_context(
    *,
    trusted_repository: Path,
    trusted_head: str,
    candidate_repository: Path,
) -> TrustedVerifierContext:
    """Bind the verifier and host to one clean, disjoint trusted checkout."""

    from anomalon.omega_engine.operations.infrastructure.cicd import (
        local_ci_host as host_adapter,
    )

    expected_head = _git_oid(trusted_head, field="trusted_head")
    trusted = _resolve_exact_directory(trusted_repository, label="trusted")
    candidate = _resolve_exact_directory(candidate_repository, label="candidate")
    _require_disjoint_roots(trusted, candidate)
    _require_module_locus(
        __file__,
        trusted
        / "anomalon/omega_engine/operations"
        / "entrypoints"
        / "local_ci_receipt_verifier.py",
        label="verifier",
    )
    _require_module_locus(
        host_adapter.__file__,
        trusted
        / "anomalon/omega_engine/operations"
        / "infrastructure"
        / "cicd"
        / "local_ci_host.py",
        label="host",
    )
    baseline = host_adapter.derive_trusted_evaluator_baseline(
        trusted,
        trusted_head=expected_head,
    )
    return TrustedVerifierContext(host_adapter, baseline)


def _observe_inputs(
    context: TrustedVerifierContext,
    *,
    repository: Path,
    receipt: LocalCiExecutionReceiptV3,
    expected_results_sha256: str,
) -> LocalCiVerificationInputsV1:
    observer: HostObserver | None = getattr(
        context.host_adapter,
        "observe_local_ci_verification_inputs",
        None,
    )
    if observer is None:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.VERIFIER_ADAPTER_UNAVAILABLE,
            "local_ci host adapter does not expose verification observations",
        )
    observed = observer(
        repository,
        receipt=receipt,
        expected_results_sha256=expected_results_sha256,
    )
    if isinstance(observed, Mapping):
        observed = LocalCiVerificationInputsV1.model_validate(observed, strict=True)
    exact = _rehydrate_verification_inputs(observed)
    if exact.evaluator_anchors != context.evaluator_anchors:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
            "candidate evaluator anchors differ from trusted-HEAD baseline",
        )
    if exact.expected_results_sha256 != expected_results_sha256:
        raise LocalCiReceiptError(
            LocalCiReceiptErrorCode.RECEIPT_BINDING_MISMATCH,
            "host-observed results digest does not match the external digest",
        )
    return exact


def main(
    argv: Sequence[str] | None = None,
    *,
    dependencies: VerifierDependencies | None = None,
) -> int:
    """Verify one bounded receipt against fresh host observations."""

    active_dependencies = dependencies or _default_dependencies()
    try:
        _bind_canonical_module_identity()
        arguments = _verification_parser().parse_args(argv)
        context = _bind_trusted_verifier_context(
            trusted_repository=arguments.trusted_repository,
            trusted_head=arguments.trusted_head,
            candidate_repository=arguments.repository,
        )
        receipt_bytes = active_dependencies.receipt_reader(arguments.receipt_file)
        receipt_sha256 = hashlib.sha256(receipt_bytes).hexdigest()
        receipt = active_dependencies.receipt_parser(receipt_bytes)
        external_results_sha256 = _sha256(
            arguments.expected_results_sha256,
            field="expected_results_sha256",
        )
        observed = _observe_inputs(
            context,
            repository=arguments.repository,
            receipt=receipt,
            expected_results_sha256=external_results_sha256,
        )
        active_dependencies.receipt_verifier(
            receipt,
            expected_head=arguments.expected_head,
            expected_main=arguments.expected_main,
            nonce=arguments.nonce,
            verification_inputs=observed,
        )
    except (LocalCiReceiptError, ValidationError) as error:
        print(f"local_ci_receipt_verifier: REFUSED: {error}", file=sys.stderr)
        return 2
    print(f"{_RECEIPT_DIGEST_PREFIX}{receipt_sha256}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
