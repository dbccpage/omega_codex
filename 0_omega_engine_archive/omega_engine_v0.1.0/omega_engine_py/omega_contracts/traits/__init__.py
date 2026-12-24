"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/traits/mod.rs
Rust SHA-256: e6e3a3354fe93dd733e5aed0dcf782befca08afeb651363bb734057ac57f1f8c
"""

from __future__ import annotations as annotations

from dataclasses import dataclass as dataclass, field as field
from enum import Enum as Enum
from pathlib import Path as Path
from typing import Any as Any, Mapping as Mapping, Sequence as Sequence

RUST_SOURCE_PATH = "src/traits/mod.rs"
RUST_SOURCE_SHA256 = "e6e3a3354fe93dd733e5aed0dcf782befca08afeb651363bb734057ac57f1f8c"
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
    {"kind": "module", "name": "analysis", "detail": {}},
    {"kind": "module", "name": "authority_laws", "detail": {}},
    {"kind": "module", "name": "candidates", "detail": {}},
    {"kind": "module", "name": "evidence", "detail": {}},
    {"kind": "module", "name": "execution", "detail": {}},
    {"kind": "module", "name": "fixed_layer", "detail": {}},
    {"kind": "module", "name": "governance", "detail": {}},
    {"kind": "module", "name": "identity", "detail": {}},
    {"kind": "module", "name": "intake", "detail": {}},
    {"kind": "module", "name": "operators", "detail": {}},
    {"kind": "module", "name": "representation", "detail": {}},
    {"kind": "module", "name": "structure", "detail": {}},
    {"kind": "pub_use", "name": "analysis::*", "detail": {}},
    {"kind": "pub_use", "name": "authority_laws::*", "detail": {}},
    {"kind": "pub_use", "name": "candidates::*", "detail": {}},
    {"kind": "pub_use", "name": "evidence::*", "detail": {}},
    {"kind": "pub_use", "name": "execution::*", "detail": {}},
    {"kind": "pub_use", "name": "fixed_layer::*", "detail": {}},
    {"kind": "pub_use", "name": "governance::*", "detail": {}},
    {"kind": "pub_use", "name": "identity::*", "detail": {}},
    {"kind": "pub_use", "name": "intake::*", "detail": {}},
    {"kind": "pub_use", "name": "operators::*", "detail": {}},
    {"kind": "pub_use", "name": "representation::*", "detail": {}},
    {"kind": "pub_use", "name": "structure::*", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
