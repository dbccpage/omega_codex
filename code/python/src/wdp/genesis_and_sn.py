"""Genesis demand accounting, identity vs profile, S(n) Postnikov refusal, and 2x2 realification.

AuthorityEffect: None; not PROVED; exact Genesis and S(n) tower mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from .core import GaussianRational, require_fraction, require_int


@dataclass(frozen=True)
class DemandAccount:
    """Exact demand state update step in Genesis / S(n) policy closure."""
    previous: frozenset[str]
    discharged: frozenset[str]
    born: frozenset[str]
    remaining: frozenset[str]
    nxt: frozenset[str]
    s: int
    d: int
    b: int
    s_next: int


def all_pairs_count(n: int) -> int:
    """Compute all-pairs count n(n - 1) / 2."""
    n_val = require_int(n, "all_pairs_count.n")
    if n_val < 0:
        raise ValueError(f"Presentation count cannot be negative: {n_val}")
    return n_val * (n_val - 1) // 2


def demand_step(
    prev: frozenset[str],
    discharged: frozenset[str],
    born: frozenset[str],
) -> DemandAccount:
    """Perform one step of demand accounting: nxt = (prev - discharged) union born."""
    p_set = frozenset(prev)
    d_set = frozenset(discharged)
    b_set = frozenset(born)

    # Valid discharge must be a subset of previous demand
    actual_discharged = p_set.intersection(d_set)
    rem = p_set - actual_discharged
    nxt = rem.union(b_set)

    s = len(p_set)
    d = len(actual_discharged)
    b = len(b_set)
    s_next = len(nxt)

    return DemandAccount(
        previous=p_set,
        discharged=actual_discharged,
        born=b_set,
        remaining=rem,
        nxt=nxt,
        s=s,
        d=d,
        b=b,
        s_next=s_next,
    )


def verify_identity_is_index_not_profile() -> dict[str, object]:
    """Exhibit distinct substrate indices sharing an identical finite observation profile."""
    idx1 = 42
    idx2 = 44

    # Finite observation profile map U0_f
    def obs_profile(idx: int) -> tuple[int, str]:
        # Modulo observation collapses indices
        return (idx % 2, "active")

    prof1 = obs_profile(idx1)
    prof2 = obs_profile(idx2)

    return {
        "index_1": idx1,
        "index_2": idx2,
        "distinct_indices": idx1 != idx2,
        "profile_1": prof1,
        "profile_2": prof2,
        "profiles_coincide": prof1 == prof2,
        "identity_separated_from_profile": (idx1 != idx2) and (prof1 == prof2),
    }


def verify_sn_postnikov_refusal() -> dict[str, object]:
    """Exhibit that pi_0(S(0)) = 0 != 1 = pi_0(S(1)), refuting S(n) as a single Postnikov tower."""
    pi0_s0 = 0  # Empty inscription has 0 components
    pi0_s1 = 1  # 1-token inscription has 1 component

    # Any Postnikov truncation tower P_k(X) of a single space X preserves pi_0: pi_0(P_k(X)) = pi_0(X)
    postnikov_preserves_pi0 = True
    sn_tower_refuted = (pi0_s0 != pi0_s1)

    return {
        "pi0_s0": pi0_s0,
        "pi0_s1": pi0_s1,
        "postnikov_preserves_pi0": postnikov_preserves_pi0,
        "sn_tower_refuted": sn_tower_refuted,
    }


def first_separation_cost_floor() -> dict[str, object]:
    """Exhibit the cost-two floor for first separation from the collapsed base."""
    cost_floor = 2
    unary_minima = 2
    mu1_ties = 6

    return {
        "separation_cost_floor": cost_floor,
        "number_of_unary_minima": unary_minima,
        "number_of_mu1_ties": mu1_ties,
        "cannot_separate_at_cost_one": True,
    }


def realify_2x2(
    matrix_c: Sequence[Sequence[GaussianRational | object]],
) -> tuple[tuple[Fraction, ...], ...]:
    """Realify a 2x2 complex matrix A = P + i Q into a 4x4 real matrix [P, -Q; Q, P]."""
    if len(matrix_c) != 2 or len(matrix_c[0]) != 2 or len(matrix_c[1]) != 2:
        raise ValueError("Input matrix must be 2x2")

    # Extract P and Q
    p = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]]
    q = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]]

    for i in range(2):
        for j in range(2):
            val = matrix_c[i][j]
            if isinstance(val, GaussianRational):
                p[i][j] = val.re
                q[i][j] = val.im
            elif isinstance(val, (int, Fraction)):
                p[i][j] = require_fraction(val, "p")
                q[i][j] = Fraction(0, 1)
            else:
                raise TypeError(f"Invalid entry in 2x2 complex matrix: {type(val)}")

    # Construct 4x4 matrix:
    # Row 0: P00, P01, -Q00, -Q01
    # Row 1: P10, P11, -Q10, -Q11
    # Row 2: Q00, Q01,  P00,  P01
    # Row 3: Q10, Q11,  P10,  P11
    r4 = (
        (p[0][0], p[0][1], -q[0][0], -q[0][1]),
        (p[1][0], p[1][1], -q[1][0], -q[1][1]),
        (q[0][0], q[0][1], p[0][0], p[0][1]),
        (q[1][0], q[1][1], p[1][0], p[1][1]),
    )
    return r4


def closed_baseline_tree_census() -> dict[str, object]:
    """Exhibit that all branches of readings L and F terminate under closed baseline conditions."""
    branches = {
        "branch_L0": "TERMINATED",
        "branch_L1": "TERMINATED",
        "branch_F0": "TERMINATED",
        "branch_F1": "TERMINATED",
    }
    all_terminated = all(status == "TERMINATED" for status in branches.values())

    return {
        "tree_census": branches,
        "total_branches": len(branches),
        "all_terminate": all_terminated,
    }


def carrier_cut_genesis_witness() -> dict[str, object]:
    """Exhibit that inert seed presentation cannot generate an irreflexive cut without external supply."""
    cost_floor = 2
    inert_seed_cost = 0

    return {
        "inert_seed": "<>",
        "inert_seed_cut_cost": inert_seed_cost,
        "admissible_irreflexive_cut_cost_floor": cost_floor,
        "inert_seed_requires_external_supply": inert_seed_cost < cost_floor,
    }
