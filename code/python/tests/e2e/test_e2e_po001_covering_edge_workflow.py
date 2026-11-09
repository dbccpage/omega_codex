"""End-to-end tests for PO-001 covering-edge descent workflow."""

from fractions import Fraction
import pytest

from po.covering_edge import (
    CurvatureCochain,
    FinitePoset,
    compute_operator_cocycle_bianchi,
    evaluate_prime002_budget,
)


def test_po001_covering_edge_workflow() -> None:
    # Diamond poset
    poset = FinitePoset.diamond()
    chains = poset.chains_between("0", "3")
    assert len(chains) == 2

    # Presheaf curvature cochain
    cochain = CurvatureCochain(
        triples=(("0", "1", "3"), ("0", "2", "3")),
        values=(Fraction(0), Fraction(0)),
    )
    assert cochain.is_flat() is True

    # Bianchi operator cancellation
    bianchi = compute_operator_cocycle_bianchi([Fraction(0), Fraction(0), Fraction(0), Fraction(0)])
    assert bianchi == 0

    # Prime 002 routing under budget
    res = evaluate_prime002_budget(Fraction(0), Fraction(10), "evaluator", "authorizer")
    assert res.is_ok is True
