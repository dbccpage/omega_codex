"""Exact finite checks for sections 3.1 and 3.2.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import reduced_description_boundaries as m

INTERIOR = [Fraction(1, 5), Fraction(1, 2), Fraction(3, 4)]


def test_inverse_is_allowed_on_attained_codes_and_does_not_extend():
    assert m.respects_adjacency(m.inverse_on_attained())
    assert m.allowed_total_decoders(m.respects_adjacency) == []


def test_without_the_regularity_term_two_decoders_exist():
    assert len(m.allowed_total_decoders(lambda _: True)) == 2


@pytest.mark.parametrize("hidden", INTERIOR)
def test_hidden_leak_kernel_is_the_preparation_and_does_not_compose(hidden):
    paths = m.report_paths(m.hidden_leak, m.preparation(hidden), 2)
    first, second = m.kernel(paths, 0), m.kernel(paths, 1)
    assert first == second == {(0, 0): 1 - hidden, (0, 1): hidden, (1, 0): hidden, (1, 1): 1 - hidden}
    assert m.two_step(paths) == {(0, 0): 1, (0, 1): 0, (1, 0): 0, (1, 1): 1}
    assert m.compose(first, second) != m.two_step(paths)
    assert not m.is_markov(paths)


def test_same_map_and_report_give_different_kernels():
    kernels = [m.kernel(m.report_paths(m.hidden_leak, m.preparation(h), 1), 0) for h in INTERIOR]
    assert len({tuple(sorted(k.items())) for k in kernels}) == len(INTERIOR)


@pytest.mark.parametrize("hidden", [0, 1])
def test_dirac_kernel_does_not_give_the_fiber_law(hidden):
    """The kernel is deterministic although two states of one fiber still separate."""
    paths = m.report_paths(m.hidden_leak, m.preparation(Fraction(hidden)), 2)
    assert set(m.kernel(paths, 0).values()) == {0, 1}
    assert m.is_markov(paths)
    assert m.hidden_leak((0, 0))[0] != m.hidden_leak((0, 1))[0]


@pytest.mark.parametrize("step", [m.hidden_toggle, m.visible_toggle])
@pytest.mark.parametrize("hidden", INTERIOR)
def test_fiber_law_gives_a_dirac_kernel_that_composes(step, hidden):
    paths = m.report_paths(step, m.preparation(hidden), 2)
    first, second = m.kernel(paths, 0), m.kernel(paths, 1)
    assert set(first.values()) == {0, 1}
    assert m.compose(first, second) == m.two_step(paths)
    assert m.is_markov(paths)


def test_bad_preparation_is_refused():
    with pytest.raises(ValueError):
        m.preparation(Fraction(3, 2))
