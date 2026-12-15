"""Structural Python mirror for ``omega_engine/crates/omega_homotopy_type_theory/src/substitution.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homotopy_type_theory/src/substitution.rs
# Rust sha256: bf7e93855d972d378704e9d09893817ffb2ceffea76806b41e846fdc9aea2263
# Structural parity only; no behavioral or authority claim.
from typing import Any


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


def shift(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``shift``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/substitution.rs::shift"
    )


def substitute(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``substitute``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/substitution.rs::substitute"
    )


def instantiate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``instantiate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/substitution.rs::instantiate"
    )


# END GENERATED RUST SURFACE
