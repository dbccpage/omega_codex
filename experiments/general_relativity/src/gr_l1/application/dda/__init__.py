"""Application-layer DDA, cascade solver, and growth iterator package.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.application.dda.cascade_solver import CascadeSolver, SolverCascadeReceipt
from gr_l1.application.dda.engine import (
    DDAEngine,
    DDAStepCert,
    DiscreteDescentEngine,
    FoundationCert,
    TerminationCert,
    TerminationStatus,
    WindowLiftCert,
)
from gr_l1.application.dda.growth_iterator import (
    AutopoeticIterator,
    CellGrowthIterator,
    IteratorResult,
)
from gr_l1.application.dda.router import DdaCascadeRouter, QuotientDescentRouter

__all__ = [
    "AutopoeticIterator",
    "CascadeSolver",
    "CellGrowthIterator",
    "DDAEngine",
    "DDAStepCert",
    "DdaCascadeRouter",
    "DiscreteDescentEngine",
    "FoundationCert",
    "IteratorResult",
    "QuotientDescentRouter",
    "SolverCascadeReceipt",
    "TerminationCert",
    "TerminationStatus",
    "WindowLiftCert",
]
