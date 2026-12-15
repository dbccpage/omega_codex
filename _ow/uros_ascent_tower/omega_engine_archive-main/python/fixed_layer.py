"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/traits/fixed_layer.rs
Rust SHA-256: 7b49a418bee8b426451b4fd6b4ee403bd311f5fe031ed335b87a6d4f2c1c8307
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/traits/fixed_layer.rs"
RUST_SOURCE_SHA256 = "7b49a418bee8b426451b4fd6b4ee403bd311f5fe031ed335b87a6d4f2c1c8307"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(frozen=True)
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class OperatorClass(Enum):
    E = "E"
    I = "I"  # noqa: E741
    C = "C"
    R = "R"
    M = "M"


@dataclass
class ClassificationResult:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class ClassifiedAction:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class ClassifiedActionId:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class DeclaredActionId:
    fields: Mapping[str, Any] = field(default_factory=dict)


class FixedLayerClassifier:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


def classification_results_are_evidence_or_decision_not_execution(
    *args: Any, **kwargs: Any
) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/fixed_layer.rs::classification_results_are_evidence_or_decision_not_execution"
    )


def evidence_only(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/fixed_layer.rs::evidence_only"
    )


def is_admitted(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/fixed_layer.rs::is_admitted"
    )


def is_non_execution_authority(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/fixed_layer.rs::is_non_execution_authority"
    )


def is_non_refusal_class(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/fixed_layer.rs::is_non_refusal_class"
    )


def new(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/fixed_layer.rs::new"
    )


def requests_decision(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/fixed_layer.rs::requests_decision"
    )


RUST_DECLARATIONS = [
    {
        "kind": "enum",
        "name": "OperatorClass",
        "detail": {"variants": ["E", "I", "C", "R", "M"]},
    },
    {"kind": "struct", "name": "ClassificationResult", "detail": {}},
    {"kind": "struct", "name": "ClassifiedAction", "detail": {}},
    {"kind": "struct", "name": "ClassifiedActionId", "detail": {}},
    {"kind": "struct", "name": "DeclaredActionId", "detail": {}},
    {"kind": "trait", "name": "FixedLayerClassifier", "detail": {}},
    {
        "kind": "function",
        "name": "classification_results_are_evidence_or_decision_not_execution",
        "detail": {},
    },
    {"kind": "function", "name": "evidence_only", "detail": {}},
    {"kind": "function", "name": "is_admitted", "detail": {}},
    {"kind": "function", "name": "is_non_execution_authority", "detail": {}},
    {"kind": "function", "name": "is_non_refusal_class", "detail": {}},
    {"kind": "function", "name": "new", "detail": {}},
    {"kind": "function", "name": "requests_decision", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
