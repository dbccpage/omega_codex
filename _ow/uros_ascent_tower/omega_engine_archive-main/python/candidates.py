"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/traits/candidates.rs
Rust SHA-256: 9d9ff0e43b70a6ce203033e23dfe4372b99364f01447d52b73471b6481da39d4
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/traits/candidates.rs"
RUST_SOURCE_SHA256 = "9d9ff0e43b70a6ce203033e23dfe4372b99364f01447d52b73471b6481da39d4"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(frozen=True)
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class CandidateKind(Enum):
    Lambda = "Lambda"
    Reducer = "Reducer"
    Normalizer = "Normalizer"
    Transform = "Transform"
    Other = "Other"


class LossClass(Enum):
    Structural = "Structural"
    Semantic = "Semantic"
    QuotientRelevant = "QuotientRelevant"


class ReflectionMode(Enum):
    Quotation = "Quotation"
    StructuralReflection = "StructuralReflection"
    MetaReflection = "MetaReflection"


@dataclass
class LawDeclaration:
    fields: Mapping[str, Any] = field(default_factory=dict)


@dataclass
class LossDeclaration:
    fields: Mapping[str, Any] = field(default_factory=dict)


class DeclaredActionCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class ForgetfulActionCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class LambdaCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class NormalizerCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class ProjectorCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class ProposalGeneratorCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class ReducerCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class ReflectorCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class TransformCandidate:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


def apply_candidate(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::apply_candidate"
    )


def authority_effect(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::authority_effect"
    )


def candidate_kind(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::candidate_kind"
    )


def discarded_dimensions(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::discarded_dimensions"
    )


def generate_proposals(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::generate_proposals"
    )


def law_declaration(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::law_declaration"
    )


def loss_declaration(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::loss_declaration"
    )


def preserved_invariants(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::preserved_invariants"
    )


def reflection_mode(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/traits/candidates.rs::reflection_mode"
    )


RUST_DECLARATIONS = [
    {
        "kind": "enum",
        "name": "CandidateKind",
        "detail": {
            "variants": ["Lambda", "Reducer", "Normalizer", "Transform", "Other"]
        },
    },
    {
        "kind": "enum",
        "name": "LossClass",
        "detail": {"variants": ["Structural", "Semantic", "QuotientRelevant"]},
    },
    {
        "kind": "enum",
        "name": "ReflectionMode",
        "detail": {"variants": ["Quotation", "StructuralReflection", "MetaReflection"]},
    },
    {"kind": "struct", "name": "LawDeclaration", "detail": {}},
    {"kind": "struct", "name": "LossDeclaration", "detail": {}},
    {"kind": "trait", "name": "DeclaredActionCandidate", "detail": {}},
    {"kind": "trait", "name": "ForgetfulActionCandidate", "detail": {}},
    {"kind": "trait", "name": "LambdaCandidate", "detail": {}},
    {"kind": "trait", "name": "NormalizerCandidate", "detail": {}},
    {"kind": "trait", "name": "ProjectorCandidate", "detail": {}},
    {"kind": "trait", "name": "ProposalGeneratorCandidate", "detail": {}},
    {"kind": "trait", "name": "ReducerCandidate", "detail": {}},
    {"kind": "trait", "name": "ReflectorCandidate", "detail": {}},
    {"kind": "trait", "name": "TransformCandidate", "detail": {}},
    {"kind": "function", "name": "apply_candidate", "detail": {}},
    {"kind": "function", "name": "authority_effect", "detail": {}},
    {"kind": "function", "name": "candidate_kind", "detail": {}},
    {"kind": "function", "name": "discarded_dimensions", "detail": {}},
    {"kind": "function", "name": "generate_proposals", "detail": {}},
    {"kind": "function", "name": "law_declaration", "detail": {}},
    {"kind": "function", "name": "loss_declaration", "detail": {}},
    {"kind": "function", "name": "preserved_invariants", "detail": {}},
    {"kind": "function", "name": "reflection_mode", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
