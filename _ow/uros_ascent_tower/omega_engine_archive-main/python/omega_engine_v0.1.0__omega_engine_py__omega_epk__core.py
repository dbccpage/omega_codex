import math
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Any, Mapping

from omega_types.refusal import Refusal, Result


def _require_nonempty_str(value: str, name: str) -> str:
    if not isinstance(value, str):
        raise ValueError(f"{name} must be a string")
    if not value:
        raise ValueError(f"{name} cannot be empty")
    return value


def _require_bool(value: bool, name: str) -> bool:
    if not isinstance(value, bool):
        raise ValueError(f"{name} must be bool")
    return value


def _require_finite_nonnegative(value: float, name: str) -> float:
    if isinstance(value, bool):
        raise ValueError(f"{name} must be numeric, not bool")
    value = float(value)
    if not math.isfinite(value):
        raise ValueError(f"{name} must be finite")
    if value < 0.0:
        raise ValueError(f"{name} must be non-negative")
    return value


def _freeze_metadata(value: Mapping[str, Any], name: str) -> Mapping[str, Any]:
    if not isinstance(value, Mapping):
        raise ValueError(f"{name} must be a mapping")
    return MappingProxyType({key: _freeze_value(item) for key, item in value.items()})


def _freeze_value(value: Any) -> Any:
    if isinstance(value, Mapping):
        return MappingProxyType(
            {key: _freeze_value(item) for key, item in value.items()}
        )
    if isinstance(value, list | tuple):
        return tuple(_freeze_value(item) for item in value)
    if isinstance(value, set | frozenset):
        return frozenset(_freeze_value(item) for item in value)
    return value


@dataclass(frozen=True, slots=True)
class State:
    id: str
    metadata: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        object.__setattr__(self, "id", _require_nonempty_str(self.id, "State id"))
        object.__setattr__(
            self, "metadata", _freeze_metadata(self.metadata, "State metadata")
        )


@dataclass(frozen=True, slots=True)
class PathSegment:
    id: str
    source: State
    target: State
    cost: float
    eval_pass: bool
    metadata: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not isinstance(self.source, State):
            raise ValueError("PathSegment source must be a State")
        if not isinstance(self.target, State):
            raise ValueError("PathSegment target must be a State")
        object.__setattr__(self, "id", _require_nonempty_str(self.id, "PathSegment id"))
        _require_nonempty_str(self.source.id, "PathSegment source state id")
        _require_nonempty_str(self.target.id, "PathSegment target state id")
        object.__setattr__(
            self, "cost", _require_finite_nonnegative(self.cost, "PathSegment cost")
        )
        object.__setattr__(
            self, "eval_pass", _require_bool(self.eval_pass, "PathSegment eval_pass")
        )
        object.__setattr__(
            self, "metadata", _freeze_metadata(self.metadata, "PathSegment metadata")
        )


@dataclass(frozen=True, slots=True)
class ComposedPath:
    id: str
    first: PathSegment
    second: PathSegment
    global_eval_pass: bool
    composed_cost: float | None = None
    metadata: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if not isinstance(self.first, PathSegment):
            raise ValueError("ComposedPath first must be a PathSegment")
        if not isinstance(self.second, PathSegment):
            raise ValueError("ComposedPath second must be a PathSegment")
        object.__setattr__(
            self, "id", _require_nonempty_str(self.id, "ComposedPath id")
        )
        if self.first.target.id != self.second.source.id:
            raise ValueError(
                f"Paths are not glued at boundary: first target {self.first.target.id} "
                f"does not match second source {self.second.source.id}"
            )
        object.__setattr__(
            self,
            "global_eval_pass",
            _require_bool(self.global_eval_pass, "ComposedPath global_eval_pass"),
        )
        if self.composed_cost is not None:
            object.__setattr__(
                self,
                "composed_cost",
                _require_finite_nonnegative(
                    self.composed_cost, "ComposedPath composed_cost"
                ),
            )
        object.__setattr__(
            self, "metadata", _freeze_metadata(self.metadata, "ComposedPath metadata")
        )


def create_state(id: str, metadata: Mapping[str, Any] | None = None) -> Result[State]:
    """Safely construct a State, returning Refusal on failure for packet replay."""
    try:
        if metadata is None:
            metadata = {}
        return State(id=id, metadata=metadata)
    except ValueError as e:
        return Refusal("StateConstructionFailed", str(e))


def create_path_segment(
    id: str,
    source: State,
    target: State,
    cost: float,
    eval_pass: bool,
    metadata: Mapping[str, Any] | None = None,
) -> Result[PathSegment]:
    """Safely construct a PathSegment, returning Refusal on failure for packet replay."""
    try:
        if metadata is None:
            metadata = {}
        return PathSegment(
            id=id,
            source=source,
            target=target,
            cost=cost,
            eval_pass=eval_pass,
            metadata=metadata,
        )
    except ValueError as e:
        return Refusal("PathSegmentConstructionFailed", str(e))


def create_composed_path(
    id: str,
    first: PathSegment,
    second: PathSegment,
    global_eval_pass: bool,
    composed_cost: float | None = None,
    metadata: Mapping[str, Any] | None = None,
) -> Result[ComposedPath]:
    """Safely construct a ComposedPath, returning Refusal on failure for packet replay."""
    try:
        if metadata is None:
            metadata = {}
        return ComposedPath(
            id=id,
            first=first,
            second=second,
            global_eval_pass=global_eval_pass,
            composed_cost=composed_cost,
            metadata=metadata,
        )
    except ValueError as e:
        return Refusal("ComposedPathConstructionFailed", str(e))


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_epk/src/core.rs
# Rust sha256: 4fb838e45d1538aaad3e7b623f9b3e30d2b2c049e3d9df2056e5db652bbc9e60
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


@dataclass(init=False)
class TraceRecord(_RustSurfaceObject):
    """Structural mirror of Rust ``TraceRecord``."""

    trace_id: Any = None
    task_id: Any = None
    stage: Any = None
    parent_trace_id: Any = None
    input_hash: Any = None
    output_hash: Any = None
    cost: Any = None
    residual_risk: Any = None
    evaluator_pass: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "trace_id",
            "task_id",
            "stage",
            "parent_trace_id",
            "input_hash",
            "output_hash",
            "cost",
            "residual_risk",
            "evaluator_pass",
        )
        if len(args) > len(names):
            raise TypeError("TraceRecord received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::new"
    )


@dataclass(init=False)
class EvaluatorEvent(_RustSurfaceObject):
    """Structural mirror of Rust ``EvaluatorEvent``."""

    trace_id: Any = None
    evaluator: Any = None
    eval_pass: Any = None
    stage: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("trace_id", "evaluator", "eval_pass", "stage")
        if len(args) > len(names):
            raise TypeError("EvaluatorEvent received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def fold_evaluator_events(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``fold_evaluator_events``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::fold_evaluator_events"
    )


@dataclass(init=False)
class BoundarySlice(_RustSurfaceObject):
    """Structural mirror of Rust ``BoundarySlice``."""

    name: Any = None
    states: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("name", "states")
        if len(args) > len(names):
            raise TypeError("BoundarySlice received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def contains(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``contains``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::contains"
    )


@dataclass(init=False)
class CompositionRecord(_RustSurfaceObject):
    """Structural mirror of Rust ``CompositionRecord``."""

    composed_trace_id: Any = None
    left_trace_id: Any = None
    right_trace_id: Any = None
    local_left_pass: Any = None
    local_right_pass: Any = None
    global_pass: Any = None
    composed_cost: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "composed_trace_id",
            "left_trace_id",
            "right_trace_id",
            "local_left_pass",
            "local_right_pass",
            "global_pass",
            "composed_cost",
        )
        if len(args) > len(names):
            raise TypeError("CompositionRecord received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def local_product(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``local_product``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::local_product"
    )


@dataclass(init=False)
class TraceLedger(_RustSurfaceObject):
    """Structural mirror of Rust ``TraceLedger``."""

    records: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("records",)
        if len(args) > len(names):
            raise TypeError("TraceLedger received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def from_records(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``from_records``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::from_records"
    )


def insert(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``insert``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::insert"
    )


def get(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``get``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::get"
    )


def len(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``len``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::len"
    )


def is_empty(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_empty``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::is_empty"
    )


def resolve_boundary(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``resolve_boundary``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_epk/src/core.rs::resolve_boundary"
    )


# END GENERATED RUST SURFACE
