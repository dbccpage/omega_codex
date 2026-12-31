"""Two cutoffs on one constrained diagonal form. The limiting clock stays open."""

from __future__ import annotations

from fractions import Fraction

from gr_l1.domain.presheaf.null_cone_clock import (
    ENERGY_BOUND,
    LAMBDA,
    PARTNER_A,
    PARTNER_B,
    constrained_coordinate_count,
    markov_lower_bound,
    mode_energy,
    modes_in_cutoff,
    null_cone_clock_report,
    orders_differ,
    projector_rank,
    sublevel_modes,
)


def test_constraint_order_and_confining_sublevel() -> None:
    assert mode_energy(PARTNER_A) == 1
    assert mode_energy(PARTNER_B) == 4
    assert len(sublevel_modes(ENERGY_BOUND)) == 10
    assert orders_differ() is True
    present = set(sublevel_modes(ENERGY_BOUND))
    assert constrained_coordinate_count(present) == 8
    assert projector_rank(set(sublevel_modes(LAMBDA))) == 17
    rayleigh = Fraction(mode_energy(PARTNER_A) + mode_energy(PARTNER_B), 2)
    assert rayleigh == Fraction(5, 2)
    assert rayleigh <= ENERGY_BOUND


def test_independent_cutoffs_meet_the_markov_bound() -> None:
    report = null_cone_clock_report()
    assert report.orders_differ is True
    assert report.confining_count_stabilizes is True
    assert report.flat_count_grows is True
    assert "Roadmap D.1 stays open" in report.limiting_clock_form
    assert report.authority_effect == "None"
    stable = [
        cell
        for cell in report.cells
        if cell.occupation >= ENERGY_BOUND and cell.angular >= 1
    ]
    assert {cell.confining_count for cell in stable} == {10}
    assert all(cell.bound_holds for cell in report.cells)
    small = next(cell for cell in report.cells if cell.occupation == 1 and cell.angular == 0)
    assert small.confining_count < 10
    assert small.flat_count == 1
    large = next(cell for cell in report.cells if cell.occupation == 8 and cell.angular == 4)
    assert large.flat_count == 8 * 5 * 5
    assert large.low_energy_rank >= large.markov_bound
    hand = markov_lower_bound(8, ENERGY_BOUND, LAMBDA)
    assert hand == Fraction(8, 3)
    assert projector_rank(set(modes_in_cutoff(8, 4)) & set(sublevel_modes(LAMBDA))) >= hand
