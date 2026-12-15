"""Dual space witness structures."""

from __future__ import annotations
from dataclasses import dataclass
import numpy as np


@dataclass
class DualWitness:
    primal_vector: np.ndarray
    dual_functional: np.ndarray

    def pairing(self) -> float:
        """Evaluates ⟨f, x⟩ = f^T x."""
        return float(np.dot(self.dual_functional, self.primal_vector))

    def verify_duality_gap(self, expected_value: float, tol: float = 1e-6) -> bool:
        return abs(self.pairing() - expected_value) <= tol


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_functional/src/dual_witness.rs
# Rust sha256: 1e030202dc1190ecd902f12d0926b704a0d88cdc450055efa9656b01a6e80bc8
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from typing import Any  # noqa: E402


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


def from_verified(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``from_verified``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_functional/src/dual_witness.rs::from_verified"
    )


# END GENERATED RUST SURFACE
