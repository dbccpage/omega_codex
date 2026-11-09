"""GS-002: SO(k)-invariant gauge rigidity on Euclidean stalks and cycle closed forms.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Sequence, Tuple

from po.core import require_fraction, require_vector


def so_k_cycle_obstruction_norm(
    cycle_edge_vectors: Sequence[Sequence[object]],
    weights: Sequence[object],
) -> Fraction:
    """Evaluate exact closed form for simple directed cycle under SO(k) stalk invariance.

    For a simple directed cycle C_n with vector cochain values v_e and weights w_e:
        Phi = (min_e w_e) * ||sum_e v_e||_2
    In exact rational setting, we evaluate the squared norm:
        Phi^2 = (min_e w_e)^2 * ||sum_e v_e||_2^2
    """
    qw = require_vector(weights)
    min_w = min(qw)

    # Sum of cycle edge vectors
    k_dim = len(cycle_edge_vectors[0]) if cycle_edge_vectors else 0
    total_vec = [Fraction(0)] * k_dim
    for edge_v in cycle_edge_vectors:
        qv = require_vector(edge_v)
        if len(qv) != k_dim:
            raise ValueError("All cycle edge vectors must have identical dimension k")
        for i in range(k_dim):
            total_vec[i] += qv[i]

    norm_sq = sum(comp * comp for comp in total_vec)
    return (min_w * min_w) * norm_sq


def mixed_l2_l1_norm(
    edge_vectors: Sequence[Sequence[object]],
    weights: Sequence[object],
) -> Fraction:
    """Outer L1 aggregation of local inner L2 stalk norms squared."""
    qw = require_vector(weights)
    if len(edge_vectors) != len(qw):
        raise ValueError("Edge count does not match weights count")

    total = Fraction(0)
    for edge_v, w in zip(edge_vectors, qw):
        qv = require_vector(edge_v)
        norm_sq = sum(c * c for c in qv)
        total += w * norm_sq
    return total
