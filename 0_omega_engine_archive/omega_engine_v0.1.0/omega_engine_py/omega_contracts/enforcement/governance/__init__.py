"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/enforcement/governance/mod.rs
Rust SHA-256: 1187469468d86fc9fa1cb412f888dee1846af5dee6379bbb121eb2434cfc705b
"""

from __future__ import annotations as annotations

from dataclasses import dataclass as dataclass, field as field
from enum import Enum as Enum
from pathlib import Path as Path
from typing import Any as Any, Mapping as Mapping, Sequence as Sequence

RUST_SOURCE_PATH = "src/enforcement/governance/mod.rs"
RUST_SOURCE_SHA256 = "1187469468d86fc9fa1cb412f888dee1846af5dee6379bbb121eb2434cfc705b"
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
    {"kind": "module", "name": "blackrod", "detail": {}},
    {"kind": "module", "name": "errors", "detail": {}},
    {"kind": "module", "name": "woland", "detail": {}},
    {"kind": "pub_use", "name": "blackrod::*", "detail": {}},
    {"kind": "pub_use", "name": "errors::*", "detail": {}},
    {"kind": "pub_use", "name": "woland::*", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
