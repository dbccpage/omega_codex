"""Domain ports and interfaces for CI/CD preflight verification and gate execution.

Clean Architecture Layer: Domain Ports / Interfaces
AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:protocols:v1
Scope fence: Pure domain protocol interfaces and port registry; creates no execution authority.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from pathlib import Path
from typing import Any, Protocol, runtime_checkable

from pydantic import BaseModel

from anomalon.omega_engine.operations.domain.cicd.models import (
    CanonicalCandidateManifestV1,
    GateResult,
    LocalCiExecutionReceiptV3,
)


class GateExecutorProtocol(Protocol):
    """Abstract interface for executing an isolated verification gate."""

    def execute_gate(
        self,
        gate_id: str,
        repo_root: Path,
        timeout_seconds: int,
    ) -> GateResult: ...


class GitReaderProtocol(Protocol):
    """Abstract interface for committed-byte git object retrieval."""

    def cat_file(self, revision: str, file_path: str) -> bytes: ...

    def get_commit_oid(self, revision: str = "HEAD") -> str: ...


class ReceiptSinkProtocol(Protocol):
    """Abstract interface for persisting local CI execution receipts."""

    def write_receipt(
        self, receipt: LocalCiExecutionReceiptV3, destination_path: Path
    ) -> None: ...


class LocalCiRunnerProtocol(Protocol):
    """Abstract interface for running complete preflight verification suites."""

    def run_all_active_gates(
        self,
        base_oid: str | None = None,
        head_oid: str | None = None,
    ) -> tuple[LocalCiExecutionReceiptV3, tuple[GateResult, ...]]: ...


@runtime_checkable
class LocalCiSerializerProtocol(Protocol):
    """Abstract domain port for canonical serialization and cryptographic digests in CI/CD."""

    def canonical_gate_catalog_sha256(self) -> str:
        """Digest only immutable catalog bytes, never candidate-derived arguments."""
        ...

    def canonical_gate_results_sha256(self, results: Sequence[GateResult]) -> str:
        """Bind the ordered, strictly rehydrated measured result sequence."""
        ...

    def resolved_invocation_digest(
        self,
        gate_id: str,
        resolved_argv: tuple[str, ...],
        resolved_inputs: tuple[str, ...],
    ) -> str:
        """Compute the domain-separated digest of a resolved gate invocation."""
        ...

    def canonical_candidate_manifest_sha256(
        self, manifest: CanonicalCandidateManifestV1
    ) -> str:
        """Return the domain-separated digest of one exact candidate manifest."""
        ...

    def canonical_local_ci_json_bytes(self, record: BaseModel) -> bytes:
        """Return compact sorted NFC UTF-8 bytes with exactly one trailing LF."""
        ...

    def parse_local_ci_receipt(self, data: bytes) -> LocalCiExecutionReceiptV3:
        """Parse only the exact canonical bytes of a strict v3 receipt."""
        ...


@runtime_checkable
class GateEvaluatorProtocol(Protocol):
    """Abstract port for the native local-CI gate evaluator.

    `evaluate` takes one `omega.policy.local_ci_gate_request.v1` request as
    plain JSON values and returns the decoded
    `omega.policy.local_ci_gate_receipt.v1` receipt. The rule lives in Rust
    (`omega_policy::local_ci_gates`); Python only shapes the request.
    """

    def evaluate(self, request: Mapping[str, Any]) -> Mapping[str, Any]:
        """Return the receipt, or raise LocalCiReceiptError when unavailable."""
        ...


class _ProtocolRegistry:
    """Process-local port registry without module-global reassignment."""

    __slots__ = ("evaluator", "serializer", "serializer_factory")

    def __init__(self) -> None:
        self.evaluator: GateEvaluatorProtocol | None = None
        self.serializer: LocalCiSerializerProtocol | None = None
        self.serializer_factory: Callable[[], LocalCiSerializerProtocol] | None = None


_REGISTRY = _ProtocolRegistry()


def register_gate_evaluator(evaluator: GateEvaluatorProtocol | None) -> None:
    """Register (or, with None, clear) the active gate evaluator adapter."""
    _REGISTRY.evaluator = evaluator


def get_gate_evaluator() -> GateEvaluatorProtocol | None:
    """Return the registered gate evaluator, or None when none is bound."""
    return _REGISTRY.evaluator


def register_local_ci_serializer(serializer: LocalCiSerializerProtocol) -> None:
    """Register the active LocalCiSerializerProtocol port adapter."""
    _REGISTRY.serializer = serializer


def register_local_ci_serializer_factory(
    factory: Callable[[], LocalCiSerializerProtocol],
) -> None:
    """Register a lazy factory for LocalCiSerializerProtocol."""
    _REGISTRY.serializer_factory = factory


def get_local_ci_serializer() -> LocalCiSerializerProtocol:
    """Return the active LocalCiSerializerProtocol port adapter."""
    if _REGISTRY.serializer is None and _REGISTRY.serializer_factory is not None:
        _REGISTRY.serializer = _REGISTRY.serializer_factory()
    if _REGISTRY.serializer is None:
        raise RuntimeError(
            "No LocalCiSerializerProtocol adapter registered in domain port registry."
        )
    return _REGISTRY.serializer


__all__ = (
    "GateEvaluatorProtocol",
    "GateExecutorProtocol",
    "GitReaderProtocol",
    "LocalCiRunnerProtocol",
    "LocalCiSerializerProtocol",
    "ReceiptSinkProtocol",
    "get_gate_evaluator",
    "get_local_ci_serializer",
    "register_gate_evaluator",
    "register_local_ci_serializer",
    "register_local_ci_serializer_factory",
)
