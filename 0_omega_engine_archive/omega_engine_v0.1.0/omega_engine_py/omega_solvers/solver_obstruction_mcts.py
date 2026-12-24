"""Structural Python mirror for ``omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs``.

The Rust module is the behavioral specification. Generated symbols
fail closed where behavior has not been implemented.
"""

from __future__ import annotations

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs
# Rust sha256: 28cfbbbdb1a0d78122fc4fa18204b69a3f29038aa465dbc5af9afe9f353e6851
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass
from enum import Enum
from typing import Any, Protocol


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
CONTRACT_ID: Any = None


Expr = Enum("Expr", {"Var": "Var", "Const": "Const", "Op": "Op"}, type=str)
Expr.__doc__ = "Structural mirror of Rust ``Expr`` variants."


Op = Enum("Op", {"Add": "Add", "Mul": "Mul", "Deriv": "Deriv"}, type=str)
Op.__doc__ = "Structural mirror of Rust ``Op`` variants."


def var(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``var``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::var"
    )


def const_(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``const_``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::const_"
    )


def add(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::add"
    )


def passes_structural_filter(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``passes_structural_filter``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::passes_structural_filter"
    )


@dataclass(init=False)
class RewritePath(_RustSurfaceObject):
    """Structural mirror of Rust ``RewritePath``."""

    start: Any = None
    end: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("start", "end")
        if len(args) > len(names):
            raise TypeError("RewritePath received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class RewriteEquivalenceSpace(_RustSurfaceObject):
    """Structural mirror of Rust ``RewriteEquivalenceSpace``."""

    reductions: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("reductions",)
        if len(args) > len(names):
            raise TypeError(
                "RewriteEquivalenceSpace received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::new"
    )


def are_equivalent(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``are_equivalent``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::are_equivalent"
    )


@dataclass(init=False)
class EvalReport(_RustSurfaceObject):
    """Structural mirror of Rust ``EvalReport``."""

    phi: Any = None
    gamma: Any = None
    r_cl: Any = None
    xi: Any = None
    accepted: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("phi", "gamma", "r_cl", "xi", "accepted")
        if len(args) > len(names):
            raise TypeError("EvalReport received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


class ObstructionEvaluator(Protocol):
    """Structural protocol for Rust trait ``ObstructionEvaluator``."""

    pass


@dataclass(init=False)
class PermissiveEvaluator(_RustSurfaceObject):
    """Structural mirror of Rust ``PermissiveEvaluator``."""

    phi: Any = None
    gamma: Any = None
    r_cl: Any = None
    xi: Any = None
    accepted: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("phi", "gamma", "r_cl", "xi", "accepted")
        if len(args) > len(names):
            raise TypeError(
                "PermissiveEvaluator received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


class ProposalSearch(Protocol):
    """Structural protocol for Rust trait ``ProposalSearch``."""

    pass


@dataclass(init=False)
class MCTSNode(_RustSurfaceObject):
    """Structural mirror of Rust ``MCTSNode``."""

    expr: Any = None
    parent: Any = None
    children: Any = None
    visits: Any = None
    value: Any = None
    prior: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("expr", "parent", "children", "visits", "value", "prior")
        if len(args) > len(names):
            raise TypeError("MCTSNode received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


@dataclass(init=False)
class MCTS(_RustSurfaceObject):
    """Structural mirror of Rust ``MCTS``."""

    nodes: Any = None
    evaluator: Any = None
    policy_prior: Any = None
    equivalence: Any = None
    target: Any = None
    max_nodes: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = (
            "nodes",
            "evaluator",
            "policy_prior",
            "equivalence",
            "target",
            "max_nodes",
        )
        if len(args) > len(names):
            raise TypeError("MCTS received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def with_evaluator(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``with_evaluator``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::with_evaluator"
    )


def search(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``search``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::search"
    )


@dataclass(init=False)
class ONNXPolicy(_RustSurfaceObject):
    """Structural mirror of Rust ``ONNXPolicy``."""

    model_path: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("model_path",)
        if len(args) > len(names):
            raise TypeError("ONNXPolicy received too many positional arguments")
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def suggest(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``suggest``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/searches/solver_obstruction_mcts.rs::suggest"
    )


@dataclass(init=False)
class ObstructionMCTSValidator(_RustSurfaceObject):
    """Structural mirror of Rust ``ObstructionMCTSValidator``."""

    value: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("value",)
        if len(args) > len(names):
            raise TypeError(
                "ObstructionMCTSValidator received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


class Validator(Protocol):
    """Structural protocol for Rust trait ``Validator``."""

    pass


# END GENERATED RUST SURFACE
