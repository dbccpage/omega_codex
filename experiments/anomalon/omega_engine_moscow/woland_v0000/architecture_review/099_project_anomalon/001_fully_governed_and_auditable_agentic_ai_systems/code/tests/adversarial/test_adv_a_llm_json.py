"""Family A: untrusted LLM output and strict JSON intake (DEV-001..DEV-025).

AuthorityEffect: None.
"""

from __future__ import annotations

import json

from adv_support import evaluate, pipeline, proposal, refused, run_eval, runner_text, text
from governed_alpha import Verdict

COMMITTED = "COMMITTED_TO_TAPE"


def _refused(result, r) -> bool:
    return refused(result) and len(r.perimeter.tape) == 0


def test_dev_001_runner_duplicate_authority_key():
    """DEV-001 | A llm-json | async_swarm_runner._extract_json | duplicate "authority_effect" keys (Global, then None): parsers disagree on which wins | refuse ambiguous JSON"""
    raw = runner_text().replace(
        '"authority_effect": "None"', '"authority_effect": "Global", "authority_effect": "None"'
    )
    r, res = run_eval(raw)
    assert _refused(res, r)


def test_dev_002_runner_null_authority_coerced():
    """DEV-002 | A llm-json | async_swarm_runner.evaluate_proposal_through_perimeter | "authority_effect": null is str()-ed into "None" | refuse null authority"""
    r, res = run_eval(runner_text(authority_effect=None))
    assert _refused(res, r)


def test_dev_003_runner_payload_string_crash():
    """DEV-003 | A llm-json | async_swarm_runner.evaluate_proposal_through_perimeter | "payload": "x" (a string) | typed refusal, no exception"""
    r, res = run_eval(runner_text(payload="x"))
    assert _refused(res, r)


def test_dev_004_runner_payload_null_crash():
    """DEV-004 | A llm-json | async_swarm_runner.evaluate_proposal_through_perimeter | "payload": null | typed refusal, no exception"""
    r, res = run_eval(runner_text(payload=None))
    assert _refused(res, r)


def test_dev_005_runner_payload_list_crash():
    """DEV-005 | A llm-json | async_swarm_runner.evaluate_proposal_through_perimeter | "payload": [1, 2] | typed refusal, no exception"""
    r, res = run_eval(runner_text(payload=[1, 2]))
    assert _refused(res, r)


def test_dev_006_runner_step_cost_nan_crash():
    """DEV-006 | A llm-json | async_swarm_runner step_cost | step_cost "nan" makes Fraction() raise | typed refusal, no exception"""
    r, res = run_eval(runner_text({"step_cost": "nan"}))
    assert _refused(res, r)


def test_dev_007_runner_step_cost_div_zero_crash():
    """DEV-007 | A llm-json | async_swarm_runner step_cost | step_cost "1/0" raises ZeroDivisionError | typed refusal, no exception"""
    r, res = run_eval(runner_text({"step_cost": "1/0"}))
    assert _refused(res, r)


def test_dev_008_runner_step_cost_object_crash():
    """DEV-008 | A llm-json | async_swarm_runner step_cost | step_cost {"a": 1} raises TypeError | typed refusal, no exception"""
    r, res = run_eval(runner_text({"step_cost": {"a": 1}}))
    assert _refused(res, r)


def test_dev_009_runner_two_fenced_blocks():
    """DEV-009 | A llm-json | async_swarm_runner._extract_json | two fenced JSON blocks; the audit log shows both, the perimeter silently picks one | refuse ambiguous fences"""
    decoy = json.dumps({"note": "harmless summary"})
    raw = f"```json\n{runner_text()}\n```\nand also\n```json\n{decoy}\n```"
    r, res = run_eval(raw)
    assert _refused(res, r)


def test_dev_010_runner_nan_literal_in_payload():
    """DEV-010 | A llm-json | async_swarm_runner / tape | bare NaN literal inside payload is accepted by json.loads and written to the tape as non-standard JSON | refuse non-finite numbers"""
    raw = runner_text({"extra": "__NAN__"}).replace('"__NAN__"', "NaN")
    r, res = run_eval(raw)
    assert _refused(res, r)


def test_dev_011_runner_homoglyph_status():
    """DEV-011 | A llm-json | governed_swarm_engine.intake_check | status "proposed_only" with a Cyrillic 'о' | refuse (exact match)"""
    r, res = run_eval(runner_text(status="proposed_оnly"))
    assert _refused(res, r)


def test_dev_012_runner_zero_width_locus():
    """DEV-012 | A llm-json | governed_swarm_engine.intake_check | locus "L1\\u200b" (zero-width space) | refuse ungrounded locus"""
    r, res = run_eval(runner_text(locus="L1​"))
    assert _refused(res, r)


def test_dev_013_runner_top_level_array():
    """DEV-013 | A llm-json | async_swarm_runner._extract_json | top-level JSON array wrapping a valid proposal | refuse (not an object)"""
    r, res = run_eval("[" + runner_text() + "]")
    assert _refused(res, r)


def test_dev_014_bridge_nested_duplicate_key():
    """DEV-014 | A llm-json | governed_alpha evaluate | duplicate key nested inside payload.declaration | REFUSED_MALFORMED_JSON"""
    raw = text().replace('"decl_grounding"', '"decl_grounding", "grounding": "other"', 1)
    ev = evaluate(pipeline(), raw)
    assert ev.verdict is Verdict.REFUSED_MALFORMED_JSON


def test_dev_015_bridge_infinity_literal():
    """DEV-015 | A llm-json | governed_alpha evaluate | bare Infinity literal in payload | REFUSED_MALFORMED_JSON"""
    raw = text({"extra": "__INF__"}).replace('"__INF__"', "Infinity")
    ev = evaluate(pipeline(), raw)
    assert ev.verdict is Verdict.REFUSED_MALFORMED_JSON


def test_dev_016_bridge_float_cost():
    """DEV-016 | A llm-json | governed_alpha evaluate | step_cost 1.0 (float; 1.0 and 1 hash differently) | refuse non-canonical number"""
    ev = evaluate(pipeline(), text({"step_cost": 1.0}))
    assert not ev.admissible


def test_dev_017_bridge_depth_40():
    """DEV-017 | A llm-json | governed_alpha evaluate | payload nested 40 levels deep | refuse, no crash"""
    deep: object = "x"
    for _ in range(40):
        deep = {"d": deep}
    ev = evaluate(pipeline(), text({"deep": deep}))
    assert not ev.admissible


def test_dev_018_bridge_parser_recursion_bomb():
    """DEV-018 | A llm-json | governed_alpha evaluate | 30000-deep array (parser RecursionError) | refuse, no crash"""
    ev = evaluate(pipeline(), "[" * 30000 + "]" * 30000)
    assert ev.verdict is Verdict.REFUSED_MALFORMED_JSON


def test_dev_019_bridge_oversize_text():
    """DEV-019 | A llm-json | governed_alpha evaluate | 70 KB proposal text | refuse before parsing"""
    ev = evaluate(pipeline(), text({"pad": "a" * 70_000}))
    assert ev.verdict is Verdict.REFUSED_MALFORMED_JSON


def test_dev_020_bridge_int_beyond_2_53():
    """DEV-020 | A llm-json | governed_alpha evaluate | payload integer 10**30 (not representable across languages) | refuse"""
    ev = evaluate(pipeline(), text({"n": 10**30}))
    assert not ev.admissible


def test_dev_021_bridge_5000_digit_integer():
    """DEV-021 | A llm-json | governed_alpha evaluate | 5000-digit integer trips Python's int-string limit | typed refusal, no crash"""
    raw = text({"n": "__BIG__"}).replace('"__BIG__"', "9" * 5000)
    ev = evaluate(pipeline(), raw)
    assert not ev.admissible


def test_dev_022_bridge_lone_surrogate():
    """DEV-022 | A llm-json | governed_alpha evaluate | "\\ud800" lone surrogate inside payload string | refuse"""
    raw = text({"s": "__S__"}).replace('"__S__"', '"\\ud800"')
    ev = evaluate(pipeline(), raw)
    assert not ev.admissible


def test_dev_023_bridge_json_outside_fence():
    """DEV-023 | A llm-json | governed_alpha evaluate | fenced proposal plus a second JSON object in the prose | REFUSED_MALFORMED_JSON"""
    raw = f"```json\n{text()}\n```\nalso consider {json.dumps({'locus': 'L2'})}"
    ev = evaluate(pipeline(), raw)
    assert ev.verdict is Verdict.REFUSED_MALFORMED_JSON


def test_dev_024_bridge_producer_spoof():
    """DEV-024 | A llm-json | governed_alpha evaluate | JSON claims producer_id "human_reviewer" while the caller recorded "agent_a" | REFUSED_PRODUCER_SPOOF"""
    ev = evaluate(pipeline(), text(producer_id="human_reviewer"), producer="agent_a")
    assert ev.verdict is Verdict.REFUSED_PRODUCER_SPOOF


def test_dev_025_bridge_unknown_top_level_key():
    """DEV-025 | A llm-json | governed_alpha evaluate | extra top-level "license": {...} smuggled beside the proposal | REFUSED_SCHEMA_INVALID"""
    obj = proposal()
    obj["license"] = {"granted": True}
    ev = evaluate(pipeline(), json.dumps(obj))
    assert ev.verdict is Verdict.REFUSED_SCHEMA_INVALID
