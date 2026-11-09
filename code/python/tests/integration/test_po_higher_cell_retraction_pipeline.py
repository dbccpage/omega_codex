"""Integration tests for higher-cell retraction and operator projection pipeline."""

from fractions import Fraction
import pytest

from po.core import RationalMatrix
from po.higher_cell import HigherCellOperatorSpace


def test_higher_cell_retraction_pipeline() -> None:
    # 3-site complex with site dimensions [2, 3, 2]
    # Tangent dim = 2 + 3 + 2 = 7
    # Normal dim = (2*3) + (2*2) + (3*2) = 6 + 4 + 6 = 16
    # Total dim = 7 + 16 = 23
    space = HigherCellOperatorSpace(k=3, site_dims=(2, 3, 2))
    assert space.tangent_dim == 7
    assert space.normal_dim == 16
    assert space.total_dim == 23

    # Tangent projector P_sigma (23x23)
    p_sigma = space.tangent_projector()
    assert p_sigma.rows == 23 and p_sigma.cols == 23

    # Normal projector Q_sigma (23x23)
    q_sigma = space.normal_projector()
    assert q_sigma.rows == 23 and q_sigma.cols == 23

    # Idempotence: P_sigma^2 == P_sigma and Q_sigma^2 == Q_sigma
    p_sq = p_sigma.matmul(p_sigma)
    assert p_sq.data == p_sigma.data
    q_sq = q_sigma.matmul(q_sigma)
    assert q_sq.data == q_sigma.data

    # Tangent annihilation: Q_sigma * P_sigma == 0 and P_sigma * Q_sigma == 0
    qp = q_sigma.matmul(p_sigma)
    assert all(qp[r, c] == 0 for r in range(23) for c in range(23))
    pq = p_sigma.matmul(q_sigma)
    assert all(pq[r, c] == 0 for r in range(23) for c in range(23))

    # Complementarity: P_sigma + Q_sigma == I_23
    ident = RationalMatrix.identity(23)
    p_plus_q = RationalMatrix.from_rows([
        [p_sigma[r, c] + q_sigma[r, c] for c in range(23)]
        for r in range(23)
    ])
    assert p_plus_q.data == ident.data

    # Theorem 4.2: 1-local perturbation at site 1 (dim 3)
    site1_var = [Fraction(1), Fraction(-2), Fraction(3)]
    assert space.is_1_local_annihilated(site=1, site_vec=site1_var) is True
    h1 = space.embed_1_local(1, site1_var)
    assert space.project_tangent(h1) == h1
    assert space.project_normal(h1) == tuple(Fraction(0) for _ in range(23))

    # Theorem 4.1: Marginal preservation tau_1(P_sigma(Z)) == tau_1(Z)
    assert space.partial_trace(1, h1) == tuple(site1_var)
    assert space.partial_trace(0, h1) == (Fraction(0), Fraction(0))

    # Derivation paper tfq_0607 §4.2 Negative Control:
    # 2-local correlation coupling between site 0 and site 1 (dim 6)
    pair01_var = [Fraction(0), Fraction(1), Fraction(0), Fraction(-1), Fraction(2), Fraction(0)]
    assert space.is_2_local_detected(site_i=0, site_j=1, pair_vec=pair01_var) is True
    h2 = space.embed_2_local(0, 1, pair01_var)
    assert space.project_tangent(h2) == tuple(Fraction(0) for _ in range(23))
    assert space.project_normal(h2) == h2

    # Mixed Hamiltonian H = H_1local + H_2local
    h_mixed = [h1[i] + h2[i] for i in range(23)]
    assert space.project_tangent(h_mixed) == h1
    assert space.project_normal(h_mixed) == h2
