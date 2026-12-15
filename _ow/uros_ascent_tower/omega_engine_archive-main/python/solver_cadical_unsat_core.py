"""Port of ``omega_solvers/src/certifiers/solver_cadical_unsat_core.rs``.

Already a stub in the Rust source: ``localize`` returns ``None`` ("Stubbed out
because solver_cdcl is archived"). The bookkeeping surface (add clauses,
labels, status, reset) is ported faithfully; ``localize`` returns ``None``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum, auto
from typing import Dict, List, Optional

from .solver_compliance import SolverResult


@dataclass
class UnsatCoreLocalization:
    core_indices: List[int] = field(default_factory=list)
    semantic_trace: List[str] = field(default_factory=list)

    def with_semantic_labels(
        self, label_map: Dict[int, str]
    ) -> "UnsatCoreLocalization":
        self.semantic_trace = [
            label_map[idx] for idx in self.core_indices if idx in label_map
        ]
        return self

    def blames(self, label: str) -> bool:
        return any(lit == label for lit in self.semantic_trace)

    def core_size(self) -> int:
        return len(self.core_indices)

    def is_empty(self) -> bool:
        return len(self.core_indices) == 0


class SolverStatus(Enum):
    Sat = auto()
    Unsat = auto()
    Pending = auto()


class CadicalUnsatCoreLocalizer:
    def __init__(self, num_vars: int):
        if num_vars < 0:
            raise ValueError("num_vars must be non-negative")
        self.num_vars = num_vars
        self.clauses: List[List[int]] = []
        self.label_map: Dict[int, str] = {}
        self.status = SolverStatus.Pending

    def _validate_literals(self, literals: List[int]) -> None:
        for lit in literals:
            if lit == 0 or abs(lit) > self.num_vars:
                raise ValueError(
                    f"invalid literal {lit}: variable id must be in 1..={self.num_vars} "
                    f"(sign for polarity)"
                )

    def add_clause(self, literals: List[int]) -> None:
        self._validate_literals(literals)
        self.clauses.append(list(literals))
        self.status = SolverStatus.Pending

    def add_labeled_clause(self, literals: List[int], label: str) -> None:
        self._validate_literals(literals)
        idx = len(self.clauses)
        self.clauses.append(list(literals))
        self.label_map[idx] = label
        self.status = SolverStatus.Pending

    def clause_count(self) -> int:
        return len(self.clauses)

    def get_label_map(self) -> Dict[int, str]:
        return dict(self.label_map)  # copy: callers cannot mutate internal state

    def localize(self) -> Optional[SolverResult]:
        # Stubbed out because solver_cdcl is archived (mirrors Rust: returns None).
        return None

    def reset(self) -> None:
        self.clauses.clear()
        self.label_map.clear()
        self.status = SolverStatus.Pending

    def get_status(self) -> SolverStatus:
        return self.status


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs
# Rust sha256: bbc211df89f7ed65cd862af12f951b775780a9bf6cae3ccea7331d152fb4c902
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


def with_semantic_labels(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``with_semantic_labels``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::with_semantic_labels"
    )


def blames(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``blames``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::blames"
    )


def core_size(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``core_size``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::core_size"
    )


def is_empty(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_empty``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::is_empty"
    )


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::new"
    )


def add_clause(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_clause``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::add_clause"
    )


def add_labeled_clause(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``add_labeled_clause``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::add_labeled_clause"
    )


def clause_count(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``clause_count``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::clause_count"
    )


def label_map(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``label_map``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::label_map"
    )


def localize(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``localize``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::localize"
    )


def reset(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``reset``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::reset"
    )


def status(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``status``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_cadical_unsat_core.rs::status"
    )


# END GENERATED RUST SURFACE
