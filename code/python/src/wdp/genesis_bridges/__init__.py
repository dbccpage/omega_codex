"""Genesis Bridges (Wave 4) package for Witnessed Difference Programme.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from .vacuum_inscription import (
    VacuumState,
    ProposalAdmissionGuard,
    ReplayState,
    deterministic_replay,
)
from .scale_factor_operators import (
    ArityUniquenessReport,
    scale_factor_difference,
    verify_arity_cost_uniqueness,
)
from .difference_boundaries import (
    RetentionPacket,
    PacketCensusReport,
    evaluate_retention_conditions,
    classify_all_1024_packets,
)
from .gauge_and_transport import (
    root_gauge_normalize,
    verify_marked_transport,
)
from .causal_poset_swaps import (
    CausalSwapSystem,
    verify_swap_diamond,
    check_star_shaped_simple_connectivity,
)
from .observer_future_compression import (
    CompressionReport,
    CollisionWitness,
    compute_sharp_completion_dimensions,
    evaluate_future_horizon_compression,
    verify_horizon_collision_at_2h_plus_1,
)

__all__ = [
    "VacuumState",
    "ProposalAdmissionGuard",
    "ReplayState",
    "deterministic_replay",
    "ArityUniquenessReport",
    "scale_factor_difference",
    "verify_arity_cost_uniqueness",
    "RetentionPacket",
    "PacketCensusReport",
    "evaluate_retention_conditions",
    "classify_all_1024_packets",
    "root_gauge_normalize",
    "verify_marked_transport",
    "CausalSwapSystem",
    "verify_swap_diamond",
    "check_star_shaped_simple_connectivity",
    "CompressionReport",
    "CollisionWitness",
    "compute_sharp_completion_dimensions",
    "evaluate_future_horizon_compression",
    "verify_horizon_collision_at_2h_plus_1",
]
