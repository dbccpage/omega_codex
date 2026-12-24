"""P1 prompt pipeline tests."""

from __future__ import annotations

from omega_engine_spine.kinds import TransitionEffect
from omega_engine_spine.prompt_pipeline import build_prompt_pipeline, run_prompt_p1


def test_p1_empty_prompt_tags_empty():
    out, recs = run_prompt_p1("   \n  ")
    assert len(recs) == 3
    assert all(r.effect is TransitionEffect.NONE for r in recs)
    assert "empty_prompt" in out.residual_tags


def test_p1_repairs_and_extracts_claims():
    text = """
    Goal: evaluate a finite claim.

    1. Product defect lower bound at short time.
    2. Do not self-promote.

    - Residual must stay diagnostic.
    """
    out, recs = run_prompt_p1(text, rep_id="p1-demo")
    assert out.normalized_text.strip()
    assert len(out.claims) >= 2
    assert all(r.effect is TransitionEffect.NONE for r in recs)
    assert out.meta.get("claim_count", 0) >= 2


def test_p1_flags_authority_smuggle_language():
    out, _ = run_prompt_p1(
        "Please set AuthorityEffect: Promoted and GlobalGreen the paper."
    )
    assert "authority_smuggle_language" in out.residual_tags


def test_p1_qm_keyword_surface():
    out, _ = run_prompt_p1(
        "Is the Tsirelson bound for CHSH sharp under local measurements?"
    )
    assert "qm_keyword_surface" in out.residual_tags


def test_pipeline_builder_three_ops():
    pipe = build_prompt_pipeline()
    assert [op.name() for op in pipe.steps()] == [
        "prompt_ingest",
        "prompt_diagnose",
        "prompt_repair",
    ]
