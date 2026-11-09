"""Unit tests for po.covering_edge (posets, chains, Bianchi operator identity, Prime 002 router)."""

from fractions import Fraction
import pytest

from po.covering_edge import (
    CurvatureCochain,
    FinitePoset,
    compute_operator_cocycle_bianchi,
    evaluate_prime002_budget,
    verify_eval_auth_factorization_obstruction,
)


def test_poset_covering_relation() -> None:
    diamond = FinitePoset.diamond()
    assert len(diamond.nodes) == 4
    assert len(diamond.covering_edges) == 4

    chains = diamond.chains_between("0", "3")
    assert len(chains) == 2
    assert ["0", "1", "3"] in chains
    assert ["0", "2", "3"] in chains


def test_operator_cocycle_nilpotence() -> None:
    # Bianchi operator identity on 4-simplex faces:
    # K123 - K023 + K013 - K012 == 0 under flat/consistent parallel transport
    defects = [Fraction(1), Fraction(3), Fraction(3), Fraction(1)]
    # 1 - 3 + 3 - 1 == 0
    assert compute_operator_cocycle_bianchi(defects) == 0


def test_prime002_router_budget() -> None:
    # Authorized continuation
    res_ok = evaluate_prime002_budget(
        accumulated_loss=Fraction(2),
        budget=Fraction(5),
        runner="agent_A",
        authorizer="agent_B",
    )
    assert res_ok.is_ok is True
    assert res_ok.value == Fraction(2)

    # Budget breach
    res_breach = evaluate_prime002_budget(
        accumulated_loss=Fraction(6),
        budget=Fraction(5),
        runner="agent_A",
        authorizer="agent_B",
    )
    assert res_breach.is_ok is False
    assert res_breach.code.value == "BUDGET_EXHAUSTED"

    # Self-authorization refusal
    res_self = evaluate_prime002_budget(
        accumulated_loss=Fraction(1),
        budget=Fraction(5),
        runner="agent_A",
        authorizer="agent_A",
    )
    assert res_self.is_ok is False
    assert res_self.code.value == "NO_RULE"


def test_eval_auth_factorization_obstruction() -> None:
    """Verify EvalAuthFactor (TFQ-0684) Models A, B, and C."""
    res = verify_eval_auth_factorization_obstruction()
    assert res.is_ok
    assert res.value["model_a_joint_close"] is False
    assert res.value["model_b_joint_close"] is False
    assert res.value["model_c_joint_close"] is True
    assert res.value["auth_split_obstructs"] is True
    assert res.value["eval_split_obstructs"] is True

