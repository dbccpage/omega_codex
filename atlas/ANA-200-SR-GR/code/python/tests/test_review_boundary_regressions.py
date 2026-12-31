"""Diagonal weight of two maximally mixed, causally related events.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.presheaf.basic_matrix import GaussianRational
from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.decoherence import DecoherenceFunctional
from gr_l1.domain.presheaf.density import DensityMatrix
from gr_l1.domain.presheaf.quantum_presheaf import QuantumPresheaf


def test_maximally_mixed_related_events_have_one_sixteenth_diagonal_weight() -> None:
    mixed = DensityMatrix.maximally_mixed(2)
    events = (CausalEvent(0), CausalEvent(1))
    causal_set = CausalSet.from_relations(events, ((0, 1),))
    presheaf = QuantumPresheaf(causal_set, states=((0, mixed), (1, mixed)))
    functional = DecoherenceFunctional(presheaf, mixed)
    result = functional.evaluate(events, events)
    assert result.is_ok()
    assert result.value == GaussianRational(Fraction(1, 16), Fraction(0, 1))
    assert functional.born_probability(events) == Fraction(1, 16)
