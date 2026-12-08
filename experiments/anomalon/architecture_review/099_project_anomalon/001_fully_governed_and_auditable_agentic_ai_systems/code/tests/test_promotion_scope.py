"""Scope of LOCAL_GREEN_FOR_SCOPE promotion (GAP-005..009 review, 2026-09-23).

Composition samples are optional. Without ``required_handoffs`` the promotion verdict is tape-only:
a commit with no composition samples promotes. With ``required_handoffs`` every declared handoff
needs at least one named sample before promotion.
AuthorityEffect: None.
"""

import copy
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent / "adversarial"))

from adv_support import commit, pipeline, text  # noqa: E402
from governed_alpha import LOCAL_GREEN, GovernedAlphaPipeline  # noqa: E402


def test_commit_without_composition_samples_promotes_and_verdict_is_tape_only():
    p = pipeline()
    _, c = commit(p, text())
    assert c is not None
    assert p.receipt()["compositions"] == []
    assert p.promote(LOCAL_GREEN) == (True, "ACCEPTED_LOCAL_GREEN_FOR_SCOPE")
    doc = GovernedAlphaPipeline.promote.__doc__ or ""
    assert "tape-only" in doc and "not a coverage claim" in doc


def test_omitted_required_handoff_refuses_promotion_until_sampled():
    p = pipeline(required_handoffs={"h_ab", "h_bc"})
    commit(p, text())
    assert p.record_composition(True, True, True, handoff="h_ab") == 0
    ok, reason = p.promote(LOCAL_GREEN)
    assert ok is False and "h_bc" in reason and "h_ab" not in reason.split("unsampled")[-1]
    p.record_composition(True, True, True, handoff="h_bc")
    assert p.promote(LOCAL_GREEN) == (True, "ACCEPTED_LOCAL_GREEN_FOR_SCOPE")


def test_unnamed_sample_covers_no_required_handoff():
    p = pipeline(required_handoffs={"h_ab"})
    commit(p, text())
    p.record_composition(True, True, True)
    ok, reason = p.promote(LOCAL_GREEN)
    assert ok is False and "h_ab" in reason


def test_negative_defect_on_a_named_handoff_still_refuses():
    p = pipeline(required_handoffs={"h_ab"})
    commit(p, text())
    assert p.record_composition(True, True, False, handoff="h_ab") == -1
    ok, reason = p.promote(LOCAL_GREEN)
    assert ok is False and "negative gluing defect" in reason


def test_handoff_names_are_validated():
    with pytest.raises(ValueError):
        pipeline(required_handoffs="h_ab")
    with pytest.raises(ValueError):
        pipeline(required_handoffs={"bad name"})
    p = pipeline(required_handoffs={"h_ab"})
    with pytest.raises(ValueError):
        p.record_composition(True, True, True, handoff="h_zz")
    with pytest.raises(ValueError):
        p.record_composition(True, True, True, handoff="bad name")
    with pytest.raises(ValueError):
        pipeline().record_composition(True, True, True, handoff=7)
    assert p.receipt()["compositions"] == []
    free = pipeline()
    free.record_composition(True, True, True, handoff="any_name")
    assert free.receipt()["compositions"] == [[True, True, True, "any_name"]]


def test_required_handoffs_bind_config_and_replay():
    plain_a, plain_b = pipeline(), pipeline()
    assert plain_a.config_digest == plain_b.config_digest
    assert "required_handoffs" not in plain_a.receipt()
    p = pipeline(required_handoffs={"h_ab"})
    assert p.config_digest != plain_a.config_digest
    assert p.required_handoffs == frozenset({"h_ab"})
    commit(p, text())
    p.record_composition(True, True, True, handoff="h_ab")
    receipt = p.receipt()
    assert receipt["required_handoffs"] == ["h_ab"]
    assert p.replay(receipt) is True
    renamed = copy.deepcopy(receipt)
    renamed["compositions"][0][3] = "h_zz"
    assert p.replay(renamed) is False
    malformed = copy.deepcopy(receipt)
    malformed["compositions"][0] = [True, True]
    assert p.replay(malformed) is False
    assert p.promote(LOCAL_GREEN)[0] is True
