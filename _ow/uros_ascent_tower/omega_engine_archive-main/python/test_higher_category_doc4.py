"""Narrow test for py_updates_4.md Patch C in omega_higher_category_theory.

Replay gating: ``create_two_cell`` must return a typed ``Refusal`` (not raise)
when the two 1-morphisms do not share source and target, and a ``TwoCell`` on
valid input. The raising ``TwoCell`` constructor is preserved for utility use.
"""

from omega_category_theory.category import Object, Morphism
from omega_higher_category_theory.higher_category_boundary import (
    TwoCell,
    create_two_cell,
)
from omega_types.refusal import Refusal


def _ident(x):
    return x


def test_create_two_cell_refuses_on_boundary_mismatch():
    a, b, c = Object("A"), Object("B"), Object("C")
    f = Morphism(a, b, _ident, name="f")
    g = Morphism(a, c, _ident, name="g")  # different target -> no 2-cell

    # Sanity: the raising constructor is preserved (utility level).
    raised = False
    try:
        TwoCell(f, g, certificate="cert")
    except ValueError:
        raised = True
    assert raised, "TwoCell.__init__ must still raise on mismatch (utility level)"

    result = create_two_cell(f, g, certificate="cert")
    assert isinstance(result, Refusal)
    assert result.reason == "TwoCellBoundaryMismatch"


def test_create_two_cell_returns_two_cell_on_shared_boundary():
    a, b = Object("A"), Object("B")
    f = Morphism(a, b, _ident, name="f")
    g = Morphism(a, b, _ident, name="g")  # same source and target
    result = create_two_cell(f, g, certificate="cert")
    assert isinstance(result, TwoCell)
    assert result.source_morph is f and result.target_morph is g
