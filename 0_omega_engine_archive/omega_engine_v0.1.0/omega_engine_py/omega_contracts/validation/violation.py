"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/validation/violation.rs
Rust SHA-256: 73139458c55fa18ba5cf31bcf99c741cb700079102378f10e4fbf5c472b82b34
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/validation/violation.rs"
RUST_SOURCE_SHA256 = "73139458c55fa18ba5cf31bcf99c741cb700079102378f10e4fbf5c472b82b34"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(frozen=True)
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class ValidationViolation:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


def code(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/validation/violation.rs::code"
    )


RUST_DECLARATIONS = [
    {"kind": "trait", "name": "ValidationViolation", "detail": {}},
    {"kind": "function", "name": "code", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
