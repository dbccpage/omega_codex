"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/runtime/subsystem.rs
Rust SHA-256: fd615b975e8ab8b9f681dde781d92b6a724a66ada0dbe30d015590cf1c631fd8
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/runtime/subsystem.rs"
RUST_SOURCE_SHA256 = "fd615b975e8ab8b9f681dde781d92b6a724a66ada0dbe30d015590cf1c631fd8"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(frozen=True)
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class ReportManifestError(Enum):
    DecisionCapabilityForbidden = "DecisionCapabilityForbidden"
    MutationCapabilityForbidden = "MutationCapabilityForbidden"
    ExecutionCapabilityForbidden = "ExecutionCapabilityForbidden"


@dataclass
class ArtifactId:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class CanonicalTimestamp:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class ContentHash:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class RendererVersion:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class ReportAuthority:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class ReportGenerationContext:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class ReportManifest:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class ReportSchemaId:
    fields: Mapping[str, Any] = field(default_factory=dict)


def context(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/runtime/subsystem.rs::context"
    )


def default(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/runtime/subsystem.rs::default"
    )


def dummy(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/runtime/subsystem.rs::dummy"
    )


def new(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/runtime/subsystem.rs::new"
    )


def report_manifest_defaults_to_evidence_only(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/runtime/subsystem.rs::report_manifest_defaults_to_evidence_only"
    )


def report_manifest_refuses_decision_mutation_and_execution_capabilities(
    *args: Any, **kwargs: Any
) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/runtime/subsystem.rs::report_manifest_refuses_decision_mutation_and_execution_capabilities"
    )


RUST_DECLARATIONS = [
    {
        "kind": "enum",
        "name": "ReportManifestError",
        "detail": {
            "variants": [
                "DecisionCapabilityForbidden",
                "MutationCapabilityForbidden",
                "ExecutionCapabilityForbidden",
            ]
        },
    },
    {"kind": "struct", "name": "ArtifactId", "detail": {}},
    {"kind": "struct", "name": "CanonicalTimestamp", "detail": {}},
    {"kind": "struct", "name": "ContentHash", "detail": {}},
    {"kind": "struct", "name": "RendererVersion", "detail": {}},
    {"kind": "struct", "name": "ReportAuthority", "detail": {}},
    {"kind": "struct", "name": "ReportGenerationContext", "detail": {}},
    {"kind": "struct", "name": "ReportManifest", "detail": {}},
    {"kind": "struct", "name": "ReportSchemaId", "detail": {}},
    {"kind": "function", "name": "context", "detail": {}},
    {"kind": "function", "name": "default", "detail": {}},
    {"kind": "function", "name": "dummy", "detail": {}},
    {"kind": "function", "name": "new", "detail": {}},
    {
        "kind": "function",
        "name": "report_manifest_defaults_to_evidence_only",
        "detail": {},
    },
    {
        "kind": "function",
        "name": "report_manifest_refuses_decision_mutation_and_execution_capabilities",
        "detail": {},
    },
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
