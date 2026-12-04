"""Application-layer DDC (Discrete Deformation Calculus), cascade solver, and growth iterator.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.application.ddc.cascade_solver import CascadeSolver, SolverCascadeReceipt
from gr_l1.application.ddc.engine import (
    DDCEngine,
    DDCStepCert,
    DiscreteDescentEngine,
    FoundationCert,
    TerminationCert,
    TerminationStatus,
    WindowLiftCert,
)
from gr_l1.application.ddc.growth_iterator import (
    AutopoeticIterator,
    CellGrowthIterator,
    IteratorResult,
)
from gr_l1.application.ddc.router import DdcCascadeRouter, QuotientDescentRouter

__all__ = [
    "AutopoeticIterator",
    "CascadeSolver",
    "CellGrowthIterator",
    "DDCEngine",
    "DDCStepCert",
    "DdcCascadeRouter",
    "DiscreteDescentEngine",
    "FoundationCert",
    "IteratorResult",
    "QuotientDescentRouter",
    "SolverCascadeReceipt",
    "TerminationCert",
    "TerminationStatus",
    "WindowLiftCert",
]
