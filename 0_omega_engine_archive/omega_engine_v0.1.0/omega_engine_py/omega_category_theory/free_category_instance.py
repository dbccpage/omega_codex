"""Structural Python mirror for ``omega_engine/crates/omega_category_theory/src/free_category_instance.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_category_theory/src/free_category_instance.rs
# Rust sha256: caa863ca2c26823b09a94c8f1b1a34e334d3e44ee2cb152e50c3f2813a6fa602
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


ArtifactKind = Enum(
    "ArtifactKind",
    {
        "SprintPlan": "SprintPlan",
        "TestManifest": "TestManifest",
        "ReviewVerdict": "ReviewVerdict",
        "EvidenceTrace": "EvidenceTrace",
        "SparseIdea": "SparseIdea",
        "GodelCoal": "GodelCoal",
    },
    type=str,
)
ArtifactKind.__doc__ = "Structural mirror of Rust ``ArtifactKind`` variants."


ArtifactStatus = Enum(
    "ArtifactStatus",
    {"Void": "Void", "Goo": "Goo", "Coal": "Coal", "Diamond": "Diamond"},
    type=str,
)
ArtifactStatus.__doc__ = "Structural mirror of Rust ``ArtifactStatus`` variants."


@dataclass(init=False)
class Artifact(_RustSurfaceObject):
    """Structural mirror of Rust ``Artifact``."""

    kind: Any = None
    status: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("kind", "status")
        if len(args) > len(names):
            raise TypeError("Artifact received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class Evidence(_RustSurfaceObject):
    """Structural mirror of Rust ``Evidence``."""

    value: Any = None
    trace_id: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("value", "trace_id")
        if len(args) > len(names):
            raise TypeError("Evidence received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


License = Enum(
    "License",
    {
        "Identity": "Identity",
        "ReviewGovernance": "ReviewGovernance",
        "TestAudit": "TestAudit",
        "WriteCode": "WriteCode",
        "TemporalizePath": "TemporalizePath",
    },
    type=str,
)
License.__doc__ = "Structural mirror of Rust ``License`` variants."


Constraint = Enum(
    "Constraint",
    {
        "ForbidMissingTests": "ForbidMissingTests",
        "ForbidSelfCertification": "ForbidSelfCertification",
        "ForbidTrivialAssert": "ForbidTrivialAssert",
        "RequireManifest": "RequireManifest",
        "ForbidInventedBuildResults": "ForbidInventedBuildResults",
        "ForbidApprovalWithoutTests": "ForbidApprovalWithoutTests",
    },
    type=str,
)
Constraint.__doc__ = "Structural mirror of Rust ``Constraint`` variants."


SkillId = Enum("SkillId", {"Atomic": "Atomic", "Composite": "Composite"}, type=str)
SkillId.__doc__ = "Structural mirror of Rust ``SkillId`` variants."


@dataclass(init=False)
class SkillMorphism(_RustSurfaceObject):
    """Structural mirror of Rust ``SkillMorphism``."""

    id: Any = None
    src: Any = None
    tgt: Any = None
    licenses: Any = None
    constraints: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("id", "src", "tgt", "licenses", "constraints")
        if len(args) > len(names):
            raise TypeError("SkillMorphism received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class ArtifactCategory(_RustSurfaceObject):
    """Structural mirror of Rust ``ArtifactCategory``."""

    id: Any = None
    src: Any = None
    tgt: Any = None
    licenses: Any = None
    constraints: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("id", "src", "tgt", "licenses", "constraints")
        if len(args) > len(names):
            raise TypeError("ArtifactCategory received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


GaugeKind = Enum(
    "GaugeKind",
    {
        "SovietInspector": "SovietInspector",
        "Blackrod": "Blackrod",
        "ProductOwner": "ProductOwner",
        "Researcher": "Researcher",
        "Woland": "Woland",
    },
    type=str,
)
GaugeKind.__doc__ = "Structural mirror of Rust ``GaugeKind`` variants."


@dataclass(init=False)
class GaugeFunctor(_RustSurfaceObject):
    """Structural mirror of Rust ``GaugeFunctor``."""

    kind: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("kind",)
        if len(args) > len(names):
            raise TypeError("GaugeFunctor received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


# END GENERATED RUST SURFACE
