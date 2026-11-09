"""Dedicated Gauge Selection Package.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from gauge_selection.gs000_coord_additivity import (
    check_coord_additivity_axioms,
    l1_norm,
    weighted_l1_norm,
)
from gauge_selection.gs001_m_compatible import is_m_compatible, order_reversal_check
from gauge_selection.gs002_so_k import mixed_l2_l1_norm, so_k_cycle_obstruction_norm
from gauge_selection.gs003_observer_geometries import (
    helstrom_trace_distance_qubit,
    triangle_separation_benchmark,
)

__all__ = [
    "check_coord_additivity_axioms",
    "l1_norm",
    "weighted_l1_norm",
    "is_m_compatible",
    "order_reversal_check",
    "mixed_l2_l1_norm",
    "so_k_cycle_obstruction_norm",
    "helstrom_trace_distance_qubit",
    "triangle_separation_benchmark",
]
