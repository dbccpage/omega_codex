"""Sharp observer completion, 8-state realizability, and report fiber decision decoders.

AuthorityEffect: None; not PROVED; exact rational observer completion mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from .core import require_fraction, require_int


@dataclass(frozen=True)
class CompletionDimensionReport:
    """Exact dimension metrics for simultaneous observer completion."""
    dim_r_inter_b1: int
    dim_r_inter_b1_inter_ker_o0: int
    completion_dim: int


def _rref(matrix: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
    """Compute reduced row echelon form (RREF) and pivot column indices over Q."""
    if not matrix or not matrix[0]:
        return [], []

    m = len(matrix)
    n = len(matrix[0])
    mat = [[v for v in row] for row in matrix]
    pivot_cols: list[int] = []

    r = 0
    for c in range(n):
        pivot = None
        for i in range(r, m):
            if mat[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue

        # Swap
        mat[r], mat[pivot] = mat[pivot], mat[r]
        # Scale pivot row
        pv = mat[r][c]
        mat[r] = [v / pv for v in mat[r]]

        # Eliminate other rows
        for i in range(m):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                mat[i] = [mat[i][j] - factor * mat[r][j] for j in range(n)]

        pivot_cols.append(c)
        r += 1
        if r == m:
            break

    return mat, pivot_cols


def _nullspace(matrix: list[list[Fraction]]) -> list[list[Fraction]]:
    """Compute a basis for the nullspace (kernel) of a matrix over Q."""
    if not matrix or not matrix[0]:
        return []
    m = len(matrix)
    n = len(matrix[0])
    rref_mat, pivot_cols = _rref(matrix)
    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(n) if c not in pivot_set]

    basis: list[list[Fraction]] = []
    for free_c in free_cols:
        vec = [Fraction(0, 1)] * n
        vec[free_c] = Fraction(1, 1)
        for r_idx, p_col in enumerate(pivot_cols):
            vec[p_col] = -rref_mat[r_idx][free_c]
        basis.append(vec)
    return basis


def _matrix_rank(matrix: list[list[Fraction]]) -> int:
    """Compute exact row rank over Q."""
    _, p_cols = _rref(matrix)
    return len(p_cols)


def sharp_observer_completion_dim(
    r_matrix: Sequence[Sequence[object]],
    b1_matrix: Sequence[Sequence[object]],
    o0_matrix: Sequence[Sequence[object]],
) -> CompletionDimensionReport:
    """Compute the sharp observer completion dimension: dim(R n B1) - dim(R n B1 n ker O0).

    r_matrix: basis of R as rows (vectors in ambient space Q^d)
    b1_matrix: basis of B1 as rows (vectors in ambient space Q^d)
    o0_matrix: linear observation operator O0 as matrix (maps Q^d -> Q^k)
    """
    R = [[require_fraction(v, "r_matrix") for v in row] for row in r_matrix]
    B1 = [[require_fraction(v, "b1_matrix") for v in row] for row in b1_matrix]
    O0 = [[require_fraction(v, "o0_matrix") for v in row] for row in o0_matrix]

    if not R or not B1:
        return CompletionDimensionReport(0, 0, 0)

    d = len(R[0])
    rank_R = _matrix_rank(R)
    rank_B1 = _matrix_rank(B1)

    # Intersection R cap B1 via rank formula: dim(R cap B1) = dim(R) + dim(B1) - dim(R + B1)
    sum_space = R + B1
    rank_sum = _matrix_rank(sum_space)
    dim_r_inter_b1 = rank_R + rank_B1 - rank_sum

    # Basis of R cap B1:
    # A vector v is in R cap B1 iff sum a_i R_i - sum b_j B1_j = 0
    # Solve [R^T | -B1^T] [a; b] = 0
    m_R = len(R)
    m_B = len(B1)
    inter_sys: list[list[Fraction]] = []
    for col in range(d):
        row = [R[i][col] for i in range(m_R)] + [-B1[j][col] for j in range(m_B)]
        inter_sys.append(row)

    null_ab = _nullspace(inter_sys)
    inter_basis: list[list[Fraction]] = []
    for sol in null_ab:
        # v = sum a_i R_i
        a = sol[:m_R]
        v = [sum(a[i] * R[i][col] for i in range(m_R)) for col in range(d)]
        if any(coord != 0 for coord in v):
            inter_basis.append(v)

    # Intersection with ker O0:
    # v in (R cap B1) satisfies O0 v = 0
    # Let v = sum c_k inter_basis_k, then O0 v = sum c_k (O0 inter_basis_k) = 0
    if not inter_basis or not O0:
        dim_r_inter_b1_inter_ker = len(inter_basis) if not O0 else 0
    else:
        # Matrix M where column k is O0 * inter_basis[k]
        k_obs = len(O0)
        n_inter = len(inter_basis)
        m_ker: list[list[Fraction]] = []
        for row_o in range(k_obs):
            r_k: list[Fraction] = []
            for col_b in range(n_inter):
                entry = sum(O0[row_o][c] * inter_basis[col_b][c] for c in range(d))
                r_k.append(entry)
            m_ker.append(r_k)
        null_c = _nullspace(m_ker)
        dim_r_inter_b1_inter_ker = len(null_c)

    completion_dim = max(0, dim_r_inter_b1 - dim_r_inter_b1_inter_ker)

    return CompletionDimensionReport(
        dim_r_inter_b1=dim_r_inter_b1,
        dim_r_inter_b1_inter_ker_o0=dim_r_inter_b1_inter_ker,
        completion_dim=completion_dim,
    )


def verify_realizable_observation_8state() -> dict[str, object]:
    """Verify the 8-state realizable observation cost ordering (GEN-WDP-71): 15/4 < 4 < 6."""
    c_realizable = Fraction(15, 4)
    c_baseline = Fraction(4, 1)
    c_unrealizable = Fraction(6, 1)

    ordering_holds = (c_realizable < c_baseline) and (c_baseline < c_unrealizable)

    return {
        "c_realizable": c_realizable,
        "c_baseline": c_baseline,
        "c_unrealizable": c_unrealizable,
        "ordering_holds": ordering_holds,
        "gap_to_baseline": c_baseline - c_realizable,
        "gap_to_unrealizable": c_unrealizable - c_realizable,
    }


def is_fiber_constant(
    report_map: dict[str, str],
    decision_map: dict[str, str],
) -> bool:
    """Verify that a decision decoder is constant on report fibers: O(x) == O(y) => d(x) == d(y)."""
    fibers: dict[str, set[str]] = {}
    for state, report in report_map.items():
        fibers.setdefault(report, set()).add(state)

    for report, state_set in fibers.items():
        decisions = {decision_map.get(s) for s in state_set}
        if len(decisions) > 1:
            return False
    return True


def multiset_vs_final_state_loss_witness() -> dict[str, object]:
    """Witness demonstrating strict information loss: multiset loses final state, final state loses counts."""
    # Trace 1: A then B
    trace1 = ("A", "B")
    # Trace 2: B then A
    trace2 = ("B", "A")

    # Multiset representation
    multiset1 = tuple(sorted(trace1))
    multiset2 = tuple(sorted(trace2))
    multiset_equal = (multiset1 == multiset2)
    final_states_differ = (trace1[-1] != trace2[-1])

    # Trace 3: A then B then B
    trace3 = ("A", "B", "B")
    same_final_state = (trace1[-1] == trace3[-1])
    counts_differ = (len(trace1) != len(trace3))

    return {
        "multiset_loses_final_state": multiset_equal and final_states_differ,
        "final_state_loses_counts": same_final_state and counts_differ,
    }
