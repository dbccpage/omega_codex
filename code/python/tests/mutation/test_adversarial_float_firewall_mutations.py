"""Mutation / adversarial tests asserting fail-closed rejection of float / bool / invalid types."""

from fractions import Fraction
import typing
import numpy as np
import pytest

from gauge_selection.gs000_coord_additivity import check_coord_additivity_axioms, l1_norm
from gauge_selection.gs001_m_compatible import is_m_compatible, order_reversal_check
from po.core import Outcome, RationalMatrix, require_fraction, require_int, require_matrix, require_vector
from po.covering_edge import CurvatureCochain, compute_operator_cocycle_bianchi, evaluate_prime002_budget
from po.dual_certifier import solve_projection_obstruction
from po.relational_spacetime import RelationalSpacetimeComplex
from po.simplicial import SimplicialComplex


def test_adversarial_float_injections() -> None:
    # Inject float in scalar
    with pytest.raises(TypeError, match="Float rejected"):
        require_fraction(1.0)
    with pytest.raises(TypeError, match="Float rejected"):
        require_fraction(1e-7)
    with pytest.raises(TypeError, match="Float rejected"):
        require_fraction(np.float64(1.0))
    with pytest.raises(TypeError, match="Float rejected"):
        require_fraction(np.float32(0.5))

    # Inject float in vector
    with pytest.raises(TypeError, match="Float rejected"):
        require_vector([1, 2, 3.14])

    # Inject float in matrix
    with pytest.raises(TypeError, match="Float rejected"):
        require_matrix([[1, 2], [3.0, 4]])

    # Inject float into solver
    tri = SimplicialComplex.unfilled_triangle()
    d0 = tri.coboundary_matrix(0)
    with pytest.raises(TypeError, match="Float rejected"):
        solve_projection_obstruction(d0, [1, 2, 3.0])


def test_adversarial_bool_injections() -> None:
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_fraction(True)
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_fraction(False)
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_fraction(np.bool_(True))
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_int(True)
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_int(False)
    with pytest.raises(TypeError, match="Boolean rejected"):
        require_int(np.bool_(False))


def test_adversarial_gs001_float_and_bool_rejection() -> None:
    perm = ((Fraction(0), Fraction(1)), (Fraction(1), Fraction(0)))
    
    # Float in weights
    with pytest.raises(TypeError, match="Float rejected"):
        is_m_compatible({perm}, (1.0, 1.0))
    with pytest.raises(TypeError, match="Float rejected"):
        is_m_compatible({perm}, (np.float64(1.0), 1))
    
    # Bool in weights
    with pytest.raises(TypeError, match="Boolean rejected"):
        is_m_compatible({perm}, (True, False))
        
    # Float in generator
    with pytest.raises(TypeError, match="Float rejected"):
        is_m_compatible({((1.0, 0.0), (0.0, 1.0))}, (1, 1))
    with pytest.raises(TypeError, match="Float rejected"):
        is_m_compatible({((np.float64(1.0), 0), (0, 1))}, (1, 1))
        
    # Dimension mismatch in generator
    with pytest.raises(ValueError, match="dimension"):
        is_m_compatible({((Fraction(1),),)}, (1, 1))
        
    # Order reversal float rejection in candidates
    with pytest.raises(TypeError, match="Float rejected"):
        order_reversal_check({perm}, {perm}, {(1.0, 1.0)})
        
    # Order reversal float rejection in m1
    with pytest.raises(TypeError, match="Float rejected"):
        order_reversal_check({((1.0, 0), (0, 1))}, {((1.0, 0), (0, 1))}, {(Fraction(1), Fraction(1))})


def test_adversarial_covering_edge_firewall() -> None:
    # Float in Bianchi defects
    with pytest.raises(TypeError, match="Float rejected"):
        compute_operator_cocycle_bianchi([1.0, 0.0, 0.0, 0.0])
    with pytest.raises(TypeError, match="Float rejected"):
        compute_operator_cocycle_bianchi([Fraction(1), np.float32(0.0), Fraction(0), Fraction(0)])
        
    # Bool in Bianchi defects
    with pytest.raises(TypeError, match="Boolean rejected"):
        compute_operator_cocycle_bianchi([True, False, False, False])
        
    # Invalid length
    with pytest.raises(ValueError, match="exactly 4"):
        compute_operator_cocycle_bianchi([Fraction(1), Fraction(2)])
        
    # Float in evaluate_prime002_budget
    with pytest.raises(TypeError, match="Float rejected"):
        evaluate_prime002_budget(1.5, Fraction(2), "runner", "authorizer")
    with pytest.raises(TypeError, match="Float rejected"):
        evaluate_prime002_budget(Fraction(1), 2.5, "runner", "authorizer")
        
    # Bool in evaluate_prime002_budget
    with pytest.raises(TypeError, match="Boolean rejected"):
        evaluate_prime002_budget(True, Fraction(2), "runner", "authorizer")


def test_adversarial_dimension_bool_rejection() -> None:
    # Bool in check_coord_additivity_axioms
    with pytest.raises(TypeError, match="Boolean rejected"):
        check_coord_additivity_axioms(l1_norm, dim=True)
    with pytest.raises(TypeError, match="Boolean rejected"):
        check_coord_additivity_axioms(l1_norm, dim=False)
        
    # Non-positive dim
    with pytest.raises(ValueError, match="positive"):
        check_coord_additivity_axioms(l1_norm, dim=0)
        
    # Bool in RationalMatrix
    with pytest.raises(TypeError, match="Boolean rejected"):
        RationalMatrix.zeros(True, 2)
    with pytest.raises(TypeError, match="Boolean rejected"):
        RationalMatrix.zeros(2, False)
    with pytest.raises(TypeError, match="Boolean rejected"):
        RationalMatrix.identity(True)
    with pytest.raises(ValueError, match="non-negative"):
        RationalMatrix.identity(-1)


def test_adversarial_relational_spacetime_hygiene() -> None:
    # Verify typing.get_type_hints succeeds without NameError
    hints = typing.get_type_hints(RelationalSpacetimeComplex.projection_friction)
    assert hints["return"] == Outcome[Fraction]
    
    # Verify refusal on dimension mismatch propagates fail-closed
    rst = RelationalSpacetimeComplex(SimplicialComplex.tetrahedron())
    outcome = rst.projection_friction([1, 2, 3, 4])  # tetrahedron d0 has 6 rows
    assert not outcome.is_ok
    assert outcome.code.value == "INVALID_INPUT"
