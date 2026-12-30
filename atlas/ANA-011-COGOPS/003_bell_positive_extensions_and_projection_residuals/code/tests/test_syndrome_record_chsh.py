"""Checks on the CHSH comparison with and without a syndrome record."""
import sys
from math import cos, pi, sin, sqrt
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import syndrome_record_chsh as m

NOISE = [0, 1e-4, 1e-3, 0.02, 0.1, 0.3, 0.5]


@pytest.mark.parametrize("p", NOISE)
@pytest.mark.parametrize("n,record", [(1, "discard"), (1, "retain"), (2, "discard"), (2, "retain")])
def test_branch_enumeration_matches_closed_form(p, n, record):
    result = m.enumerated(p, n, record)
    assert result["probability_total"] == pytest.approx(1, abs=1e-13)
    assert sum(result["syndrome_probability"]) == pytest.approx(1, abs=1e-13)
    assert result["score"] == pytest.approx(m.closed_form(p, n, record), abs=1e-12)


def test_review_checkpoint():
    p = m.CHECKPOINT["p"]
    assert m.closed_form(p, 2, "discard") == pytest.approx(m.CHECKPOINT["discard"], abs=5e-13)
    assert m.closed_form(p, 2, "retain") == pytest.approx(m.CHECKPOINT["retain"], abs=5e-13)


def test_agreement_at_zero_noise_and_at_one_qubit():
    for n in (1, 2):
        for record in ("discard", "retain"):
            assert m.closed_form(0, n, record) == pytest.approx(m.TSIRELSON, abs=1e-14)
    for p in NOISE:
        assert m.closed_form(p, 1, "discard") == m.closed_form(p, 1, "retain")
        assert m.closed_form(p, 1, "discard") == m.closed_form(p, 2, "discard")


def test_leading_coefficients_and_limiting_reduction():
    p = 1e-6
    deficit = {r: m.TSIRELSON - m.closed_form(p, 2, r) for r in ("discard", "retain")}
    assert deficit["discard"] / p == pytest.approx(m.LEADING["discard"], rel=1e-5)
    assert deficit["retain"] / p == pytest.approx(m.LEADING["retain"], rel=1e-5)
    assert 1 - deficit["retain"] / deficit["discard"] == pytest.approx(sqrt(2) - 1, abs=1e-5)


@pytest.mark.parametrize("p", [1e-3, 0.1, 0.3])
def test_retaining_the_record_helps_strictly_inside_the_range(p):
    assert m.closed_form(p, 2, "retain") > m.closed_form(p, 2, "discard") + 1e-9
    assert m.closed_form(0.5, 2, "retain") == pytest.approx(2)


@pytest.mark.parametrize("p", [1e-3, 0.1, 0.3])
def test_no_direction_choice_beats_the_closed_form(p):
    """Scan Bob's plane angles; Alice answers optimally for each report."""
    even, r = (1 - p) ** 2 + p * p, 1 - 2 * p
    tensors = {"retain": [(even, r / even), (1 - even, 0.0)], "discard": [(1.0, r)]}
    for record, blocks in tensors.items():
        best = 0.0
        for phi in np.linspace(0, pi, 181):
            u, v = (cos(phi), sin(phi)), (-sin(phi), cos(phi))
            fu, fv = (sum(q * sqrt(d[0] ** 2 + (eta * d[1]) ** 2) for q, eta in blocks) for d in (u, v))
            best = max(best, 2 * sqrt(fu * fu + fv * fv))
        assert best == pytest.approx(m.closed_form(p, 2, record), abs=1e-9)


def test_wrong_syndrome_rule_loses_the_advantage(monkeypatch):
    """Negative control: swapping the two syndrome rules must lower the score."""
    projectors, bit, flip = m.alice_logical(2)
    monkeypatch.setattr(m, "alice_logical", lambda n: (projectors[::-1], bit, flip))
    assert m.enumerated(0.1, 2, "retain")["score"] < m.closed_form(0.1, 2, "discard")


@pytest.mark.parametrize("bad", [-0.1, 0.6])
def test_domain_is_refused(bad):
    with pytest.raises(ValueError):
        m.closed_form(bad, 2, "retain")


def test_committed_receipt_is_current():
    assert m.main(["--check"]) == 0
