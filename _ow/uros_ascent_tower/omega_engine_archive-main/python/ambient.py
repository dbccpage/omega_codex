"""(∞, 1)-ambient category structure."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import List


@dataclass
class InfinityOneCategory:
    name: str
    objects: List[str] = field(default_factory=list)
    mapping_spaces: List[str] = field(default_factory=list)


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_higher_category_theory/src/infinity_one/ambient.rs
# Rust sha256: 2e02c4f65050bb6ec525a19240803292abb5af5fcc6134bd53ee42644c325f00
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402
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


@dataclass(init=False)
class ObjectId(_RustSurfaceObject):
    """Structural mirror of Rust ``ObjectId``."""

    id: Any = None
    layer: Any = None
    protected_skeleton_refs: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("id", "layer", "protected_skeleton_refs")
        if len(args) > len(names):
            raise TypeError("ObjectId received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class MorphismId(_RustSurfaceObject):
    """Structural mirror of Rust ``MorphismId``."""

    id: Any = None
    layer: Any = None
    protected_skeleton_refs: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("id", "layer", "protected_skeleton_refs")
        if len(args) > len(names):
            raise TypeError("MorphismId received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class Cell2Id(_RustSurfaceObject):
    """Structural mirror of Rust ``Cell2Id``."""

    id: Any = None
    layer: Any = None
    protected_skeleton_refs: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("id", "layer", "protected_skeleton_refs")
        if len(args) > len(names):
            raise TypeError("Cell2Id received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class HigherObject(_RustSurfaceObject):
    """Structural mirror of Rust ``HigherObject``."""

    id: Any = None
    layer: Any = None
    protected_skeleton_refs: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("id", "layer", "protected_skeleton_refs")
        if len(args) > len(names):
            raise TypeError("HigherObject received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class HigherMorphism(_RustSurfaceObject):
    """Structural mirror of Rust ``HigherMorphism``."""

    id: Any = None
    source: Any = None
    target: Any = None
    kind: Any = None
    certificate_ref: Any = None
    loss_ledger_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("id", "source", "target", "kind", "certificate_ref", "loss_ledger_ref")
        if len(args) > len(names):
            raise TypeError("HigherMorphism received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


MorphismKind = Enum(
    "MorphismKind",
    {
        "Descent": "Descent",
        "RepresentationTransport": "RepresentationTransport",
        "CompletionEmbedding": "CompletionEmbedding",
        "ShadowTransition": "ShadowTransition",
        "ClosureUnit": "ClosureUnit",
        "Lift": "Lift",
        "Refine": "Refine",
        "Forget": "Forget",
    },
    type=str,
)
MorphismKind.__doc__ = "Structural mirror of Rust ``MorphismKind`` variants."


@dataclass(init=False)
class HigherCell2(_RustSurfaceObject):
    """Structural mirror of Rust ``HigherCell2``."""

    id: Any = None
    to: Any = None
    certificate_ref: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("id", "from", "to", "certificate_ref")
        if len(args) > len(names):
            raise TypeError("HigherCell2 received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class AmbientInfinityOneCategory(_RustSurfaceObject):
    """Structural mirror of Rust ``AmbientInfinityOneCategory``."""

    objects: Any = None
    morphisms: Any = None
    cells_2: Any = None
    finite_limits_declared: Any = None
    pushouts_declared: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "objects",
            "morphisms",
            "cells_2",
            "finite_limits_declared",
            "pushouts_declared",
        )
        if len(args) > len(names):
            raise TypeError(
                "AmbientInfinityOneCategory received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_higher_category_theory/src/infinity_one/ambient.rs::validate"
    )


AmbientError = Enum(
    "AmbientError",
    {
        "MorphismEndpointMissing": "MorphismEndpointMissing",
        "MissingTransportCertificate": "MissingTransportCertificate",
        "MissingLossLedger": "MissingLossLedger",
        "CellBoundaryMissing": "CellBoundaryMissing",
        "MissingCellCertificate": "MissingCellCertificate",
    },
    type=str,
)
AmbientError.__doc__ = "Structural mirror of Rust ``AmbientError`` variants."


# END GENERATED RUST SURFACE
