"""Port of ``omega_solvers/src/sat/solver_z3_interface.rs``.

Z3 Interface Stub. Z3 is disabled on Windows in Rust due to C++ link errors;
only stub types are defined there. We mirror those stub types. A real backend
would need the ``z3-solver`` package; intentionally NOT implemented.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List


class ConstraintParser:
    pass


@dataclass
class Expr:
    """``Expr`` enum (stub): only ``Bool(bool)`` exists."""

    value: bool


class Z3InterfaceSolver:
    pass


@dataclass
class Valuation:
    """``Valuation`` enum (stub): only ``Bool(bool)`` exists."""

    value: bool


class SmtResult:
    """``SmtResult`` enum (stub): Sat / UnsatCore / Unknown / Unsat."""

    SAT = "Sat"
    UNSAT_CORE = "UnsatCore"
    UNKNOWN = "Unknown"
    UNSAT = "Unsat"

    def __init__(self, kind: str, data=None):
        self.kind = kind
        self.data = data

    @classmethod
    def sat(cls, valuations: List[Valuation]):
        return cls(cls.SAT, valuations)

    @classmethod
    def unsat_core(cls, core: List[str]):
        return cls(cls.UNSAT_CORE, core)

    @classmethod
    def unknown(cls):
        return cls(cls.UNKNOWN)

    @classmethod
    def unsat(cls):
        return cls(cls.UNSAT)
