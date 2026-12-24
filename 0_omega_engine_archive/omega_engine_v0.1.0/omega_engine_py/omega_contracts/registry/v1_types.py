"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/registry/v1_types.rs
Rust SHA-256: ce7be59d67cbce7265e2427e567c8edbee8e3a3f1535ee54d0888c85da194695
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/registry/v1_types.rs"
RUST_SOURCE_SHA256 = "ce7be59d67cbce7265e2427e567c8edbee8e3a3f1535ee54d0888c85da194695"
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
    {
        "kind": "pub_use",
        "name": "omega_contract_core::registry::v1_types::*",
        "detail": {},
    }
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
