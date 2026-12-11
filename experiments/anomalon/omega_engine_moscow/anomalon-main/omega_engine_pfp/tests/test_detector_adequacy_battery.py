"""Tests for the PREREG-DA-001 adequacy battery. AuthorityEffect: None."""

from __future__ import annotations

import copy
import random

import pytest

from omega_engine_pfp.use_cases.detector_adequacy import battery, detectors, traces

N = 8


def _traces(family, seed=7):
    rng = random.Random(seed)
    return [family(traces.clean_trace(traces.make_item(rng, i)), rng) for i in range(N)]


def test_upper_bound_matches_rule_of_three_scale():
    assert battery.upper_bound_95(0, 300) == pytest.approx(1 - 0.05 ** (1 / 300), abs=1e-6)
    assert battery.upper_bound_95(300, 300) == 1.0
    assert battery.upper_bound_95(3, 300) > battery.upper_bound_95(0, 300)


@pytest.mark.parametrize("family", list(traces.MUTANT_FAMILIES.values()))
def test_collapsing_tree_extractor_is_green_on_every_mutant(family):
    for trace in _traces(family):
        assert detectors.run_detector("D0_E0_tree", trace).status == detectors.GREEN


def test_citation_graph_extractor_misses_deleted_citations():
    statuses = {detectors.run_detector("D1_E0b_citation_graph", t).status
                for t in _traces(traces.m3_deleted_citation)}
    assert detectors.GREEN in statuses


def test_float_field_is_refused_not_zeroed():
    trace = copy.deepcopy(_traces(traces.c0_canonical)[0])
    step = next(s for s in trace["steps"] if s["id"] == "s2")
    step["output"]["x"] = [float(v.split("/")[0]) for v in step["output"]["x"]]
    verdict = detectors.run_detector("D2_E1_disjoint_triangles", trace)
    assert verdict.status == detectors.NONCERTIFYING
    assert verdict.refusal == "NON_RATIONAL_FIELD"


def test_lock_refuses_unknown_commit(monkeypatch, tmp_path):
    problems = battery.verify_lock(detectors.repo_root(), "0" * 40)["problems"]
    assert any(p.endswith("LOCK_COMMIT_MISMATCH") for p in problems)
    monkeypatch.setattr(detectors, "_PI_MODULE", None)
    monkeypatch.setattr(detectors, "PI_LOCKED_SHA256", "0" * 64)
    with pytest.raises(ImportError, match="PI_SHA256_MISMATCH"):
        detectors.load_pi()
    tampered = tmp_path / detectors.PI_RELATIVE_PATH
    tampered.parent.mkdir(parents=True, exist_ok=True)
    tampered.write_text("# tampered\n", encoding="utf-8")
    monkeypatch.setattr(detectors, "repo_root", lambda start=None: tmp_path)
    with pytest.raises(ImportError, match="PI_SHA256_MISMATCH"):
        detectors.load_pi()


def test_upper_bound_survives_pooled_sample_sizes():
    assert battery.upper_bound_95(1500, 3000) == pytest.approx(0.515177, abs=1e-5)


def test_battery_refuses_to_judge_while_the_outcome_checker_is_relocated():
    """Retired with the pilot corpus (owner, 2026-11-11): the locked judge loads a moved checker."""
    trace = _traces(traces.c0_canonical)[0]
    with pytest.raises(battery.OutcomeJudgeUnavailable, match="PILOT_CORPUS_RELOCATED"):
        battery._evaluate(trace)
