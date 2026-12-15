"""Python mirror of the Rust omega_contracts source file.

This module is generated as an executable Python QA surface for the
leading-edge omega_engine_py stack. It preserves Rust provenance and
declared symbols without minting authority or pretending that every
Rust implementation has already been semantically hand-ported.

Rust source: src/witness/directive.rs
Rust SHA-256: 92704e017769749069af851f80190630332db785d0051745c0370ac4b1cee739
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence

RUST_SOURCE_PATH = "src/witness/directive.rs"
RUST_SOURCE_SHA256 = "92704e017769749069af851f80190630332db785d0051745c0370ac4b1cee739"
PORT_STATUS = "mechanical_python_mirror"


class RustPortPending(NotImplementedError):
    """Raised when a Rust implementation body still needs a semantic Python port."""

    pass


@dataclass(frozen=True)
class RustDeclaration:
    kind: str
    name: str
    detail: Mapping[str, Any] = field(default_factory=dict)


class WitnessDirective:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class allows:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


class RustKeyword_for:
    """Protocol-style mirror of a Rust trait; methods require semantic porting."""

    pass


def required_witness_properties(*args: Any, **kwargs: Any) -> Any:
    raise RustPortPending(
        "Semantic Python port required for src/witness/directive.rs::required_witness_properties"
    )


RUST_DECLARATIONS = [
    {"kind": "trait", "name": "WitnessDirective", "detail": {}},
    {"kind": "trait", "name": "allows", "detail": {}},
    {"kind": "trait", "name": "for", "detail": {}},
    {"kind": "function", "name": "required_witness_properties", "detail": {}},
]


def declarations() -> Sequence[RustDeclaration]:
    return tuple(RustDeclaration(**item) for item in RUST_DECLARATIONS)


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_contracts/src/witness/directive.rs
# Rust sha256: 92704e017769749069af851f80190630332db785d0051745c0370ac4b1cee739
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


# The Rust value is intentionally not guessed by the structural mirror.
PHI_MONOTONICITY: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
IDEMPOTENCE: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
DETERMINISM: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
TOTALITY: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
REPLAY_INTEGRITY: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
HASH_VERIFICATION: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
SOURCE_ARTIFACTS: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
SCHEMA_HASH: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
BASIS_LINEAR_INDEPENDENCE: Any = None


# The Rust value is intentionally not guessed by the structural mirror.
VECTOR_SPACE_ADMISSIBILITY: Any = None


# END GENERATED RUST SURFACE
