"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/validation/mod.rs
Rust SHA-256: 6add5fb7e08d081a374bd5cf5ce73fce69e31d4552f2fea9e735b61278ecf219
"""

from __future__ import annotations as annotations

from dataclasses import dataclass as dataclass, field as field
from enum import Enum as Enum
from pathlib import Path as Path
from typing import Any as Any, Mapping as Mapping, Sequence as Sequence

RUST_SOURCE_PATH = "src/validation/mod.rs"
RUST_SOURCE_SHA256 = "6add5fb7e08d081a374bd5cf5ce73fce69e31d4552f2fea9e735b61278ecf219"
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
    {"kind": "module", "name": "artifact", "detail": {}},
    {"kind": "module", "name": "assertions", "detail": {}},
    {"kind": "module", "name": "decision", "detail": {}},
    {"kind": "module", "name": "file_audit", "detail": {}},
    {"kind": "module", "name": "generated", "detail": {}},
    {"kind": "module", "name": "invariant_atlas", "detail": {}},
    {"kind": "module", "name": "registry", "detail": {}},
    {"kind": "module", "name": "rules", "detail": {}},
    {"kind": "module", "name": "validator", "detail": {}},
    {"kind": "module", "name": "violation", "detail": {}},
    {"kind": "pub_use", "name": "artifact::*", "detail": {}},
    {"kind": "pub_use", "name": "assertions::*", "detail": {}},
    {"kind": "pub_use", "name": "decision::*", "detail": {}},
    {"kind": "pub_use", "name": "file_audit::*", "detail": {}},
    {"kind": "pub_use", "name": "generated::*", "detail": {}},
    {"kind": "pub_use", "name": "invariant_atlas::*", "detail": {}},
    {"kind": "pub_use", "name": "registry::*", "detail": {}},
    {"kind": "pub_use", "name": "rules::*", "detail": {}},
    {"kind": "pub_use", "name": "validator::*", "detail": {}},
    {"kind": "pub_use", "name": "violation::*", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
