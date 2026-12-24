"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/witness/mod.rs
Rust SHA-256: 4a856c9a0e3b344574da07df8ae0cc171cf4f20066d8731629eb3feea9eb6d9f
"""

from __future__ import annotations as annotations

from dataclasses import dataclass as dataclass, field as field
from enum import Enum as Enum
from pathlib import Path as Path
from typing import Any as Any, Mapping as Mapping, Sequence as Sequence

RUST_SOURCE_PATH = "src/witness/mod.rs"
RUST_SOURCE_SHA256 = "4a856c9a0e3b344574da07df8ae0cc171cf4f20066d8731629eb3feea9eb6d9f"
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
    {"kind": "module", "name": "capability", "detail": {}},
    {"kind": "module", "name": "directive", "detail": {}},
    {"kind": "module", "name": "empirical", "detail": {}},
    {"kind": "module", "name": "evidence", "detail": {}},
    {"kind": "module", "name": "law_checker", "detail": {}},
    {"kind": "module", "name": "property_macros", "detail": {}},
    {"kind": "module", "name": "totality_macros", "detail": {}},
    {"kind": "module", "name": "witness", "detail": {}},
    {"kind": "pub_use", "name": "capability::*", "detail": {}},
    {"kind": "pub_use", "name": "directive::*", "detail": {}},
    {"kind": "pub_use", "name": "directive::witness_properties", "detail": {}},
    {"kind": "pub_use", "name": "empirical::*", "detail": {}},
    {"kind": "pub_use", "name": "evidence::*", "detail": {}},
    {"kind": "pub_use", "name": "law_checker::*", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
