"""Structural Python mirror for ``omega_engine/crates/omega_solvers/src/phi1/d_sel.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/phi1/d_sel.rs
# Rust sha256: 8927c987167eb4ed8372f7d5a95cc736f3e5145cedd5a301e1f324e27051934b
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from enum import Enum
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


# The Rust value is intentionally not guessed by the structural mirror.
D_SEL_RULE_ID: Any = None


@dataclass(init=False)
class DSelReceipt(_RustSurfaceObject):
    """Structural mirror of Rust ``DSelReceipt``."""

    rule_id: Any = None
    phi: Any = None
    delta_irr: Any = None
    potential: Any = None
    dual_witness: Any = None
    vertex_load: Any = None
    mean_load: Any = None
    peak_load: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "rule_id",
            "phi",
            "delta_irr",
            "potential",
            "dual_witness",
            "vertex_load",
            "mean_load",
            "peak_load",
        )
        if len(args) > len(names):
            raise TypeError("DSelReceipt received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


DSelError = Enum(
    "DSelError",
    {
        "Solver": "Solver",
        "OmegaLengthMismatch": "OmegaLengthMismatch",
        "EndpointOutOfRange": "EndpointOutOfRange",
        "SelfLoop": "SelfLoop",
        "EmptyCarrier": "EmptyCarrier",
    },
    type=str,
)
DSelError.__doc__ = "Structural mirror of Rust ``DSelError`` variants."


def select_delta_irr(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``select_delta_irr``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/phi1/d_sel.rs::select_delta_irr"
    )


def e7a_lower_bound(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``e7a_lower_bound``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/phi1/d_sel.rs::e7a_lower_bound"
    )


def e7_upper_bound(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``e7_upper_bound``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/phi1/d_sel.rs::e7_upper_bound"
    )


# The Rust value is intentionally not guessed by the structural mirror.
D_SEL_L2_RULE_ID: Any = None


@dataclass(init=False)
class DSelL2Receipt(_RustSurfaceObject):
    """Structural mirror of Rust ``DSelL2Receipt``."""

    rule_id: Any = None
    delta_harmonic: Any = None
    l1_of_harmonic: Any = None
    phi_l1_min: Any = None
    is_l1_optimal: Any = None
    vertex_load: Any = None
    mean_load: Any = None
    peak_load: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "rule_id",
            "delta_harmonic",
            "l1_of_harmonic",
            "phi_l1_min",
            "is_l1_optimal",
            "vertex_load",
            "mean_load",
            "peak_load",
        )
        if len(args) > len(names):
            raise TypeError("DSelL2Receipt received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def select_delta_irr_l2(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``select_delta_irr_l2``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/phi1/d_sel.rs::select_delta_irr_l2"
    )


# END GENERATED RUST SURFACE
