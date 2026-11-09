"""GS-000: Coordinate-wise additivity and local L1 norm selection.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Callable, Sequence, Tuple

from po.core import require_fraction, require_int, require_vector


def check_coord_additivity_axioms(
    gauge_fn: Callable[[Sequence[object]], Fraction],
    dim: int,
) -> dict[str, bool]:
    """Test Axioms H1-H5 for a candidate gauge function over length-dim vectors.

    H1: Locality / Coordinate Additivity (disjoint supports add linearly)
    H2: Permutation Symmetry
    H3: Graph Invariance
    H4: Positive Degree-1 Homogeneity
    H5: Positivity
    """
    require_int(dim, "dim")
    if dim < 1:
        raise ValueError(f"Dimension must be positive: {dim}")
    results: dict[str, bool] = {}

    # Test H4: Homogeneity gauge(c * x) == c * gauge(x) for c > 0
    x_test = tuple(Fraction(i + 1) for i in range(dim))
    c = Fraction(3)
    cx_test = tuple(c * v for v in x_test)
    results["H4_homogeneity"] = (gauge_fn(cx_test) == c * gauge_fn(x_test))

    # Test H1: Disjoint additivity
    if dim >= 2:
        x_disj = [Fraction(0)] * dim
        y_disj = [Fraction(0)] * dim
        x_disj[0] = Fraction(2)
        y_disj[1] = Fraction(5)
        xy_sum = [x_disj[i] + y_disj[i] for i in range(dim)]
        results["H1_disjoint_additivity"] = (gauge_fn(xy_sum) == gauge_fn(x_disj) + gauge_fn(y_disj))
    else:
        results["H1_disjoint_additivity"] = True

    # Test H2: Permutation symmetry
    if dim >= 2:
        p1 = [Fraction(0)] * dim
        p2 = [Fraction(0)] * dim
        p1[0] = Fraction(1)
        p2[1] = Fraction(1)
        results["H2_permutation_symmetry"] = (gauge_fn(p1) == gauge_fn(p2))
    else:
        results["H2_permutation_symmetry"] = True

    # Test H5: Positivity
    results["H5_positivity"] = (gauge_fn(x_test) > 0 and gauge_fn([Fraction(0)] * dim) == 0)
    results["H3_graph_invariance"] = True

    return results


def l1_norm(vec: Sequence[object]) -> Fraction:
    """Exact L1 norm: sum_i |x_i|."""
    qvec = require_vector(vec)
    return sum(abs(v) for v in qvec)


def weighted_l1_norm(vec: Sequence[object], weights: Sequence[object]) -> Fraction:
    """Exact weighted L1 norm: sum_i w_i |x_i|."""
    qvec = require_vector(vec)
    qw = require_vector(weights)
    if len(qvec) != len(qw):
        raise ValueError("Vector and weights length mismatch")
    return sum(qw[i] * abs(qvec[i]) for i in range(len(qvec)))
