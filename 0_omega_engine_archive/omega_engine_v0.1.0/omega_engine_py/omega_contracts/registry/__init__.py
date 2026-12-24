"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/registry/mod.rs
Rust SHA-256: f2ddf6df1f926ce0961e8c2cd2353a8462da55289dd7e879dd7f6dde46c38877
"""

from __future__ import annotations as annotations

from dataclasses import dataclass as dataclass, field as field
from enum import Enum as Enum
from pathlib import Path as Path
from typing import Any as Any, Mapping as Mapping, Sequence as Sequence

RUST_SOURCE_PATH = "src/registry/mod.rs"
RUST_SOURCE_SHA256 = "f2ddf6df1f926ce0961e8c2cd2353a8462da55289dd7e879dd7f6dde46c38877"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(frozen=True)
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


RUST_DECLARATIONS = [
    {"kind": "module", "name": "math_corpus", "detail": {}},
    {"kind": "module", "name": "v1_loader", "detail": {}},
    {"kind": "module", "name": "v1_types", "detail": {}},
    {"kind": "module", "name": "v1_validate", "detail": {}},
    {"kind": "module", "name": "v1_vocabulary", "detail": {}},
    {
        "kind": "pub_use",
        "name": "math_corpus::{validate_math_corpus, MathCorpusError, MathCorpusReport}",
        "detail": {},
    },
    {
        "kind": "pub_use",
        "name": "v1_loader::{load_v1_dir, V1LoadError, V1LoadReport}",
        "detail": {},
    },
    {
        "kind": "pub_use",
        "name": "v1_types::{ContractKind, DescriptorBlock, OmegaContractV1, OmegaContractV1Status}",
        "detail": {},
    },
    {"kind": "pub_use", "name": "v1_validate::validate_v1", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
