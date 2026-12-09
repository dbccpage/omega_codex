"""Lazy PEP 562 barrel for CI/CD infrastructure adapters.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/infrastructure/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:infrastructure:cicd:package:v1
Scope fence: Concrete serialization, storage, git, and execution adapters; creates no execution authority.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context import (
        CiExecutionContext,
        ExecutionContextConfig,
    )
    from anomalon.omega_engine.operations.infrastructure.cicd.committed_byte_git_reader import (
        SubprocessGitReader,
    )
    from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
        ensure_gate_catalog,
    )
    from anomalon.omega_engine.operations.infrastructure.cicd.serialization import (
        LocalCiSerializer,
        canonical_candidate_manifest_sha256,
        canonical_gate_catalog_sha256,
        canonical_gate_results_sha256,
        canonical_local_ci_json_bytes,
        parse_local_ci_receipt,
        parse_local_ci_receipt_bytes,
        resolved_invocation_digest,
    )
    from anomalon.omega_engine.operations.infrastructure.cicd.storage import (
        AtomicReceiptSink,
        get_receipt_path,
        load_local_ci_receipt,
        write_local_ci_receipt_atomic,
    )

__all__ = (
    "AtomicReceiptSink",
    "CiExecutionContext",
    "ExecutionContextConfig",
    "LocalCiSerializer",
    "SubprocessGitReader",
    "canonical_candidate_manifest_sha256",
    "canonical_gate_catalog_sha256",
    "canonical_gate_results_sha256",
    "canonical_local_ci_json_bytes",
    "ensure_gate_catalog",
    "get_receipt_path",
    "load_local_ci_receipt",
    "parse_local_ci_receipt",
    "parse_local_ci_receipt_bytes",
    "resolved_invocation_digest",
    "write_local_ci_receipt_atomic",
)

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    "AtomicReceiptSink": (
        "anomalon.omega_engine.operations.infrastructure.cicd.storage",
        "AtomicReceiptSink",
    ),
    "CiExecutionContext": (
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context",
        "CiExecutionContext",
    ),
    "ExecutionContextConfig": (
        "anomalon.omega_engine.operations.infrastructure.cicd.ci_execution_context",
        "ExecutionContextConfig",
    ),
    "LocalCiSerializer": (
        "anomalon.omega_engine.operations.infrastructure.cicd.serialization",
        "LocalCiSerializer",
    ),
    "SubprocessGitReader": (
        "anomalon.omega_engine.operations.infrastructure.cicd.committed_byte_git_reader",
        "SubprocessGitReader",
    ),
    "canonical_candidate_manifest_sha256": (
        "anomalon.omega_engine.operations.infrastructure.cicd.serialization",
        "canonical_candidate_manifest_sha256",
    ),
    "canonical_gate_catalog_sha256": (
        "anomalon.omega_engine.operations.infrastructure.cicd.serialization",
        "canonical_gate_catalog_sha256",
    ),
    "canonical_gate_results_sha256": (
        "anomalon.omega_engine.operations.infrastructure.cicd.serialization",
        "canonical_gate_results_sha256",
    ),
    "canonical_local_ci_json_bytes": (
        "anomalon.omega_engine.operations.infrastructure.cicd.serialization",
        "canonical_local_ci_json_bytes",
    ),
    "ensure_gate_catalog": (
        "anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader",
        "ensure_gate_catalog",
    ),
    "get_receipt_path": (
        "anomalon.omega_engine.operations.infrastructure.cicd.storage",
        "get_receipt_path",
    ),
    "load_local_ci_receipt": (
        "anomalon.omega_engine.operations.infrastructure.cicd.storage",
        "load_local_ci_receipt",
    ),
    "parse_local_ci_receipt": (
        "anomalon.omega_engine.operations.infrastructure.cicd.serialization",
        "parse_local_ci_receipt",
    ),
    "parse_local_ci_receipt_bytes": (
        "anomalon.omega_engine.operations.infrastructure.cicd.serialization",
        "parse_local_ci_receipt_bytes",
    ),
    "resolved_invocation_digest": (
        "anomalon.omega_engine.operations.infrastructure.cicd.serialization",
        "resolved_invocation_digest",
    ),
    "write_local_ci_receipt_atomic": (
        "anomalon.omega_engine.operations.infrastructure.cicd.storage",
        "write_local_ci_receipt_atomic",
    ),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
