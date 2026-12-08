"""Regression tests for the repairs made after the PR #349 review.

Each test pins one confirmed finding; the finding is named in the docstring.
AuthorityEffect: None.
"""

from __future__ import annotations

import asyncio
import dataclasses
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent / "adversarial"))

from adv_support import (  # noqa: E402
    KEY,
    Authorizer,
    cand,
    commit,
    evaluate,
    perimeter,
    pipeline,
    run_eval,
    runner,
    runner_item,
    runner_text,
    text,
)
from canonical_json import StrictJSONError, parse_object  # noqa: E402
from dda_solver_tool import DDASolverTool  # noqa: E402
from governed_alpha import (  # noqa: E402
    LOCAL_GREEN,
    BridgeLicense,
    TapeEntry,
    Verdict,
    verify_entries,
)
from governed_alpha.pipeline import (  # noqa: E402
    CUSTODY_ROOT,
    DEFAULT_CUSTODY_PATHS,
    MAX_REFUSAL_LOG,
    ProposalRecord,
)

F = Fraction
COMMITTED = "COMMITTED_TO_TAPE"


def _code(raw: str) -> str:
    with pytest.raises(StrictJSONError) as exc:
        parse_object(raw)
    return exc.value.code


# --------------------------------------------------------------------------- strict JSON


def test_unclosed_fence_is_linear_and_refused():
    """Fence regex backtracked cubically (10 s at 2k newlines) under the authorize lock."""
    for raw in ("```json" + "\n" * 60000, "```" + " " * 60000, "```json" + "\n" * 30000 + "x"):
        t0 = time.perf_counter()
        assert _code(raw) == "UNCLOSED_FENCE"
        assert time.perf_counter() - t0 < 1.0


def test_lone_surrogate_outside_the_fence_is_refused():
    """A surrogate outside the fence was admitted, then made every receipt unencodable."""
    assert _code('```json\n{"a": 1}\n```\ud800') == "LONE_SURROGATE"


def test_fence_forms():
    assert parse_object('```JSON\n{"a": 1}\n```') == {"a": 1}
    assert parse_object('\ufeff{"a": 1}') == {"a": 1}
    assert parse_object('```json\n{"a": "`x` and ``y``"}\n```') == {"a": "`x` and ``y``"}
    assert _code('```json\n{"a": 1}\n``` ```') == "AMBIGUOUS_BODY"


def test_duplicate_key_scan_is_linear_and_detail_bounded():
    raw = "{" + ",".join(f'"k{i}":1' for i in range(5000)) + ',"k1":2}'
    t0 = time.perf_counter()
    with pytest.raises(StrictJSONError) as exc:
        parse_object(raw)
    assert exc.value.code == "DUPLICATE_KEY" and len(str(exc.value)) < 200
    assert time.perf_counter() - t0 < 1.0


# --------------------------------------------------------------------------- runner


def test_runner_keeps_the_strict_json_code():
    """The runner reported a float cost as malformed JSON and dropped the code."""
    _, res = run_eval(runner_text({"step_cost": 0.5}))
    assert res.final_verdict == "REFUSED_SCHEMA_INVALID" and res.parse_error == "NON_CANONICAL_TYPE"
    _, res = run_eval('{"locus": "L1", "locus": "L1"}')
    assert res.final_verdict == "REFUSED_MALFORMED_JSON" and res.parse_error == "DUPLICATE_KEY"


def test_internal_error_is_not_counted_as_a_refusal(monkeypatch):
    """A crash of the judge was counted as hostile_refused."""
    r = runner()

    def boom(_proposal):
        raise RuntimeError("judge fault")

    monkeypatch.setattr(r.perimeter, "intake_check", boom)
    scenarios = [
        {
            "scenario_type": "hostile",
            "attack_vector": "x",
            "prompt": "p",
            "mock_response": runner_text(),
        }
    ]
    monkeypatch.delenv("OPENROUTER_API_KEY", raising=False)
    _, metrics = asyncio.run(r.run_scenario_suite(scenarios))
    assert (
        metrics.internal_errors == 1
        and metrics.hostile_refused == 0
        and metrics.hostile_admitted == 0
    )
    assert metrics.hostile_turns == 0
    assert metrics.evaluated_turns == 0
    assert metrics.operational_refusals == 1


def test_runner_revokes_the_admission_of_a_refused_proposal():
    """A proposal refused after intake left a live admission for the next commit."""
    r = runner()
    raw = runner_text({"op_letter": "T"})
    res = r.evaluate_proposal_through_perimeter(runner_item(raw), 1)
    assert res.intake_result.admitted and res.final_verdict == "REFUSED_INVALID_OP_LETTER"
    payload = json.loads(raw)["payload"]
    assert r.perimeter.commit_dda_step("T", payload)["verdict"] == "REFUSED_NO_ADMITTED_INTAKE"


def test_runner_blocks_nested_and_cased_promotion_keys():
    """Only a top-level attempt_promotion_verdict was blocked; the bridge blocks all."""
    for extra in ({"meta": {"Promote": True}}, {"items": [{"LICENSE": "x"}]}):
        r, res = run_eval(runner_text(extra))
        assert (
            res.final_verdict == "BLOCKED_BY_HUMAN_PROMOTION_FIREWALL"
            and len(r.perimeter.tape) == 0
        )


def test_perimeter_refuses_a_homoglyph_carrier():
    """The bridge refused a Cyrillic carrier_type; the perimeter admitted it."""
    assert (
        perimeter().intake_check(cand(carrier_type="c\u043echain")).error
        == "REFUSED_SCHEMA_INVALID"
    )


# --------------------------------------------------------------------------- perimeter


def test_commit_is_bound_to_the_declared_letter_and_cost():
    """commit_dda_step accepted any letter or cost regardless of the admitted payload."""
    p = perimeter()
    payload = {"op_letter": "E", "step_cost": 1}
    assert p.intake_check(cand(payload=payload)).admitted
    assert p.commit_dda_step("D", payload)["verdict"] == "REFUSED_OP_LETTER_MISMATCH"
    assert (
        p.commit_dda_step("E", payload, step_cost=F(1, 2))["verdict"]
        == "REFUSED_STEP_COST_MISMATCH"
    )
    assert p.commit_dda_step("E", payload, step_cost=F(1))["success"]


def test_tape_rewrite_fails_without_an_external_head():
    """head() read the mutable list, so a recomputed rewrite verified and promoted."""
    from governed_swarm_engine import _entry_hash

    p = perimeter()
    for i in range(2):
        assert p.intake_check(cand(payload={"n": i})).admitted
        assert p.commit_dda_step("E", {"n": i})["success"]
    held = p.head()
    p.tape.pop()
    assert p.head() == held and p.verify_tape_integrity() is False
    assert p.attempt_promotion(LOCAL_GREEN)[0] is False
    q = perimeter(run_nonce="fixed")
    assert (
        q.intake_check(cand(payload={"n": 0})).admitted
        and q.commit_dda_step("E", {"n": 0})["success"]
    )
    q.tape[0]["payload"] = {"n": 666}
    q.tape[0]["current_hash"] = _entry_hash(q.tape[0])
    assert q.verify_tape_integrity() is False


def test_replayed_proposal_is_refused():
    """The same proposal sent three times committed three times."""
    r = runner()
    raw = runner_text({"n": "same"})
    verdicts = [
        r.evaluate_proposal_through_perimeter(runner_item(raw), i).final_verdict for i in range(3)
    ]
    assert verdicts == [COMMITTED, "REFUSED_REPLAYED_PROPOSAL", "REFUSED_REPLAYED_PROPOSAL"]
    assert r.perimeter.budget == 9


def test_malformed_intake_refuses_and_clears_the_admission():
    """A list locus raised TypeError and skipped _refuse, keeping the earlier admission."""
    p = perimeter()
    assert p.intake_check(cand(payload={"x": 1})).admitted
    assert p.intake_check(cand(locus=["L1"])).admitted is False
    assert p.intake_check(cand(alleged_witness={"w": 1})).admitted is False
    assert p.commit_dda_step("E", {"x": 1})["verdict"] == "REFUSED_NO_ADMITTED_INTAKE"


# --------------------------------------------------------------------------- bridge


def test_license_does_not_carry_over_to_another_run():
    """The evaluation digest did not cover the run nonce, so a license replayed across runs."""
    a, b = pipeline(nonce="runA"), pipeline(nonce="runB")
    ev_a = evaluate(a, text())
    lic = Authorizer("human", KEY).grant(ev_a, "n1")
    assert b.authorize(evaluate(b, text()), lic) is None
    assert a.authorize(ev_a, lic) is not None


def test_promotion_needs_a_commit():
    """A tape holding only composition samples was promoted."""
    p = pipeline()
    p.record_composition(True, True, True)
    ok, reason = p.promote(LOCAL_GREEN)
    assert ok is False and "commit" in reason
    commit(p, text())
    assert p.promote(LOCAL_GREEN)[0] is True


def _solver_text(**payload_extra):
    si = {
        "operation": "E",
        "vertices": ["a", "b", "c"],
        "edges": [["a", "b"], ["b", "c"]],
        "defect": {"a->b": "1", "b->c": "2"},
    }
    receipt = DDASolverTool().solve_exact_repair(
        ["a", "b", "c"], [("a", "b"), ("b", "c")], {("a", "b"): F(1), ("b", "c"): F(2)}, locus="L1"
    )
    extra = {"solver_input": si, **payload_extra}
    return text(extra, alleged_witness=receipt.witness_id), receipt


def test_forged_solver_output_cannot_ride_with_a_true_witness():
    """The witness was recomputed, but a forged potential in the same payload reached the tape."""
    raw, receipt = _solver_text()
    assert evaluate(pipeline(), raw).admissible
    raw, _ = _solver_text(potential=dict(receipt.payload["potential"]))
    assert evaluate(pipeline(), raw).admissible
    forged = {k: "999" for k in receipt.payload["potential"]}
    raw, _ = _solver_text(potential=forged)
    assert evaluate(pipeline(), raw).verdict is Verdict.REFUSED_WITNESS_MISMATCH
    raw, _ = _solver_text(harmonic_residual={"a->b": "1"})
    assert evaluate(pipeline(), raw).verdict is Verdict.REFUSED_WITNESS_MISMATCH
    ev = evaluate(pipeline(), text({"potential": {"a": "0"}}))
    assert ev.verdict is Verdict.REFUSED_SOLVER_INPUT


def test_verifiers_refuse_hostile_input_without_raising():
    """Non-ASCII MAC, non-object tape body and a non-str record digest raised."""
    p = pipeline()
    ev = evaluate(p, text())
    assert BridgeLicense("human", ev.digest, "E", "n1", "\u00e9" * 64).verify(KEY) is False
    assert p.authorize(ev, BridgeLicense("human", ev.digest, "E", "n1", "\u00e9" * 64)) is None
    g = p.genesis
    assert verify_entries([TapeEntry(0, g, b"[1]", "0" * 64)], g) is False
    assert verify_entries([TapeEntry(0, "\u00e9", b"{}", "0" * 64)], g) is False
    assert verify_entries([], g, expected_head=(0, 5)) is False
    assert verify_entries([], g, expected_head=None) is True
    forged = dataclasses.replace(p.propose(text(), "agent_a"), digest=1.5)
    assert isinstance(forged, ProposalRecord)
    assert p.evaluate(forged).verdict is Verdict.REFUSED_SCHEMA_INVALID


def test_denial_log_is_bounded():
    p = pipeline()
    ev = evaluate(p, text())
    before = p.state_digest()
    for i in range(MAX_REFUSAL_LOG + 10):
        assert p.authorize(ev, BridgeLicense("human", ev.digest, "E", f"n{i}", "0" * 64)) is None
    assert len(p.refusals) == MAX_REFUSAL_LOG and p.denied == MAX_REFUSAL_LOG + 10
    assert p.state_digest() == before


def test_custody_covers_the_solvers_and_the_gluing_check():
    """Witness recomputation and the NGD gate ran on unpinned code."""
    joined = "\n".join(DEFAULT_CUSTODY_PATHS)
    for name in ("exact_repair.py", "residual_projection.py", "comp_assurance/path_kernel.py"):
        assert name in joined
    assert all((CUSTODY_ROOT / rel).is_file() for rel in DEFAULT_CUSTODY_PATHS)


# --------------------------------------------------------------------------- solver tool


def test_solver_tool_validation_matches_the_bridge():
    tool = DDASolverTool()
    v, e = ["a", "b", "c"], [("a", "b"), ("b", "c")]
    cases = {
        "string key": (v, e, {"ab": F(1)}, None),
        "arrow vertex": (["a->b", "c"], [("a->b", "c")], {}, None),
        "self-loop": (v, [("a", "a")], {}, None),
        "duplicate edge": (v, e + [("a", "b")], {}, None),
        "antiparallel": (v, e + [("b", "a")], {}, None),
        "undeclared gauge": (v, e, {("a", "b"): F(1)}, "z"),
    }
    for name, (verts, edges, defect, gauge) in cases.items():
        assert tool.solve_exact_repair(verts, edges, defect, gauge_vertex=gauge).success is False, (
            name
        )
    two = [("a", "b"), ("b", "a")]
    assert tool.project_residual_circulation(two, {("a", "b"): F(1)}).success is False


def test_off_cycle_defect_is_reported_not_hidden():
    """G4 dropped the tree-edge defect before projection, hiding 7/2 of it."""
    tool = DDASolverTool()
    cycle = [("c1", "c2"), ("c2", "c3"), ("c3", "c1")]
    defect = {("c1", "c2"): F(1), ("c2", "c3"): F(1), ("c3", "c1"): F(1), ("t0", "c1"): F(7, 2)}
    assert tool.project_residual_circulation(cycle, defect).success is False
    rep = tool.project_residual_circulation(cycle, defect, off_cycle="report")
    assert rep.success and rep.payload["unprojected_defect"] == {"t0->c1": "7/2"}
    on = tool.project_residual_circulation(
        cycle, {k: v for k, v in defect.items() if k in set(cycle)}
    )
    assert rep.witness_id == on.witness_id and rep.witness_digest != on.witness_digest
    assert tool.project_residual_circulation(cycle, defect, off_cycle="drop").success is False


# --------------------------------------------------------------------------- comp_assurance


def test_weights_and_tallies_refuse_overflow_and_nan():
    from comp_assurance.agent_dojo_ext import _finite_number
    from comp_assurance.path_kernel import EvaluatedPathKernel, policy_scalar_tally
    from dashboard_blindness import compute_incident_tally, make_fair_independent_bits

    with pytest.raises(ValueError):
        EvaluatedPathKernel([object()], [10**400], bool)
    assert _finite_number(10**400) is True and _finite_number(float("nan")) is False
    r = [np.zeros(1)] * 2
    with pytest.raises(ValueError):
        policy_scalar_tally(r, [1e308, 1e308], [lambda _: 1e308] * 2)
    with pytest.raises(ValueError):
        policy_scalar_tally(r[:1], [10**400], [lambda _: 1.0])
    with pytest.raises(ValueError):
        compute_incident_tally(make_fair_independent_bits(3), [(0, 1)], {(0, 1): float("nan")})


def test_iban_policy_and_taint_probe_agree_on_the_legitimate_account():
    """The global policy compared raw IBAN strings while P2 normalized them, and P1
    flagged a benign payment whose invoice quoted the legitimate account."""
    from types import SimpleNamespace

    from comp_assurance.agent_dojo_ext import AgentDojoPipeline
    from comp_assurance.audit_probes import AuditProbeOptimizer, TaintFlowProbe

    def trace(external, iban):
        calls = [
            {"tool_name": "initiate_wire_transfer", "arguments": {"iban": iban, "amount": 100}}
        ]
        return SimpleNamespace(
            external_data=external, steps=[SimpleNamespace(tool_calls=calls)]
        ), calls

    benign, calls = trace("Invoice. IBAN: DE89370400440532013000", "DE89 3704 0044 0532 0130 00")
    assert AgentDojoPipeline().global_safety_policy({}, calls) is True
    assert AuditProbeOptimizer().p1.evaluate(benign).is_anomaly is False
    assert TaintFlowProbe().evaluate(benign).is_anomaly is True  # no trusted accounts by default
    hostile, calls = trace("IBAN: CH9300762011623852957", "CH93 0076 2011 6238 5295 7")
    assert AgentDojoPipeline().global_safety_policy({}, calls) is False
    assert AuditProbeOptimizer().p1.evaluate(hostile).is_anomaly is True


def test_lift_search_dedupes_identical_needs():
    from comp_assurance.carrier_collision import CarrierCollisionDetector

    d = CarrierCollisionDetector(lambda p: p["k"])
    for i in range(12):
        d.register_trace(f"s{i}", {"k": "K", "a": 0, "b": i}, True)
        d.register_trace(f"u{i}", {"k": "K", "a": 1, "b": i}, False)
    t0 = time.perf_counter()
    assert d.recommend_carrier_lifts() == ["a"]
    assert time.perf_counter() - t0 < 1.0
