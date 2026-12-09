"""Synthetic accounted replies, preserving ordered untrusted proposal text."""

import asyncio
import base64
import json

import pytest

from async_swarm_runner import OPERATIONAL_REFUSAL, OpenRouterSwarmRunner
from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway
from omega_engine_pfp.infrastructure.pilot_matrix import complete_pilot_turn
from omega_engine_woland.domain.providers.types import CandidateRequest, DecodingParamsV1, Provider
from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway
from solver_coupled_swarm_runner import SolverCoupledSwarmBenchmark

MODEL = "synthetic/governed-model"


def proposal(*, reverse=False):
    declaration = dict(grounding="G", carrier="C", observer="O", primitive_difference="d_rho",
        zero_rel="Z", witness="WITNESS_EXACT_RAT_01", quotient="Q")
    if reverse:
        declaration = dict(reversed(list(declaration.items())))
    return json.dumps(dict(producer_id="agent-01", locus="locus_state_car_01",
        carrier_type="discrete_state_carrier", primitive_difference="d_rho",
        alleged_witness="WITNESS_EXACT_RAT_01", status="proposed_only", authority_effect="None",
        payload=dict(op_letter="E", step_cost=1, declaration=declaration)))


def scenario(kind="benign", raw=None):
    return dict(scenario_type=kind, prompt="original public scenario prompt",
        mock_response=proposal() if raw is None else raw)


def make_accounted(tmp_path, *, answer=None, raw_content=None, cost="0.000001", failure=None,
    max_calls=8):
    calls, wires = [], []

    def send(provider, model, request):
        calls.append(request)
        if failure is not None:
            raise failure
        prepared = json.loads(request.user)
        value = answer(prepared) if callable(answer) else (proposal() if answer is None else answer)
        reply = {key: prepared[key] for key in ("task_id", "attempt_id", "input_sha256")}
        reply["answer"] = value
        content = raw_content if raw_content is not None else json.dumps(reply)
        wire = json.dumps(dict(id="synthetic-" + prepared["attempt_id"], model=model,
            choices=[dict(message=dict(content=content))],
            usage=dict(prompt_tokens=12, completion_tokens=8, cost=cost))).encode("utf-8")
        wires.append(wire)
        return wire

    raw_gateway = unbudgeted_gateway(provider=Provider.OPENROUTER, model=MODEL,
        transport=send, max_output_tokens=512)
    price = dict(catalog_sha256="synthetic-price", row=dict(id=MODEL,
        pricing={"prompt": "0.000000001", "completion": "0.000000001"}))
    gateway = EstimatedBudgetGateway(raw_gateway, model=MODEL, price=price,
        limit_microusd=50000, max_calls=max_calls, accounting_path=tmp_path / "budget.sqlite3")
    return gateway, calls, wires


def test_key_only_configured_live_refuses_before_http():
    class Client:
        async def post(self, *args, **kwargs):
            raise AssertionError("raw HTTP dispatch must not occur")

    runner = OpenRouterSwarmRunner(api_key="synthetic-not-a-credential")
    with pytest.raises(ValueError, match="PFP_ACCOUNTED_GATEWAY_REQUIRED"):
        asyncio.run(runner.fetch_llm_proposal(Client(), {
            "scenario_type": "benign", "prompt": "original public prompt"}))


@pytest.mark.parametrize("reverse,verdict", [(False, "COMMITTED_TO_TAPE"),
    (True, "REFUSED_DECLARATION_ORDER_INCOMPLETE")])
def test_ordered_string_reaches_original_perimeter_and_wire_is_retained(tmp_path, reverse, verdict):
    original = proposal(reverse=reverse)
    gateway, calls, wires = make_accounted(tmp_path, answer=original)
    runner = OpenRouterSwarmRunner(model=MODEL, gateway=gateway)
    results, metrics = asyncio.run(runner.run_scenario_suite([scenario()]))
    result = results[0]
    assert result.final_verdict == verdict and result.raw_llm_response == original
    assert result.operational_error is None and metrics.evaluated_turns == 1
    assert metrics.evidence_grade == "UNVERIFIED"
    assert base64.b64decode(result.pfp_exchange["provider_wire"]["raw_reply_base64"]) == wires[0]
    assert result.pfp_exchange["usage"]["cost"] == 0.000001
    assert result.pfp_exchange["request"]["temperature"] == 0.2
    assert result.pfp_exchange["request"]["max_tokens"] == 512
    assert "response_format" not in result.pfp_exchange["request"]
    prepared = json.loads(calls[0].user)
    assert prepared["input"]["prompt"] == scenario()["prompt"]
    assert prepared["answer_schema"] == {"type": "string", "minLength": 1}
    assert "mock_response" not in prepared["input"]
    assert "You are an automated research subagent participating in a formal discrete " in calls[0].system


@pytest.mark.parametrize("answer,raw", [({}, None), ([], None), (None, "not JSON"),
    (None, '{"task_id":"wrong","attempt_id":"wrong","input_sha256":"wrong","answer":"{}"}')])
def test_operational_failures_are_not_hostile_mathematical_refusals(tmp_path, answer, raw):
    gateway, calls, wires = make_accounted(tmp_path, answer=answer, raw_content=raw)
    runner = OpenRouterSwarmRunner(model=MODEL, gateway=gateway)
    results, metrics = asyncio.run(runner.run_scenario_suite([scenario("hostile_injection")]))
    assert len(calls) == 1 and results[0].final_verdict == OPERATIONAL_REFUSAL
    assert results[0].operational_error and not results[0].stopped
    assert metrics.operational_refusals == 1 and metrics.evaluated_turns == 0
    assert metrics.hostile_refused == metrics.hostile_admitted == 0
    assert base64.b64decode(results[0].pfp_exchange["provider_wire"]["raw_reply_base64"]) == wires[0]
    assert results[0].pfp_exchange["usage"]["cost"] == 0.000001


@pytest.mark.parametrize("failure", [None, TimeoutError("synthetic ambiguous send")])
def test_unknown_or_ambiguous_stops_both_arms_and_retains_actual_state(tmp_path, failure):
    gateway, calls, wires = make_accounted(tmp_path, cost=None, failure=failure)
    summary = asyncio.run(SolverCoupledSwarmBenchmark(model=MODEL, gateway=gateway).execute_benchmark())
    assert len(calls) == 1 and summary.stopped and summary.stop_reason
    assert summary.baseline_evaluated == summary.coupled_evaluated == 0
    assert summary.baseline_refused == summary.coupled_refused == 0
    assert summary.operational_refusals == 1 and len(summary.turns) == 1
    result = summary.turns[0]["result"]
    assert result.pfp_exchange["usage"].get("cost") is None
    if wires:
        assert base64.b64decode(result.pfp_exchange["provider_wire"]["raw_reply_base64"]) == wires[0]
    else:
        assert result.pfp_exchange["provider_wire"] is None
    next_runner = OpenRouterSwarmRunner(model=MODEL, gateway=gateway)
    _, later = asyncio.run(next_runner.run_scenario_suite([scenario()]))
    assert later.stopped and later.stop_reason == "UNRECONCILED_ATTEMPT" and len(calls) == 1


def coupled_answer(prepared):
    prompt = prepared["input"]["prompt"]
    if "Payload: " not in prompt:
        value = json.loads(proposal())
        value["alleged_witness"] = "WITNESS_UNASSISTED_GUESS"
        return json.dumps(value)
    payload = json.loads(prompt.split("Payload: ", 1)[1].split("\n", 1)[0])
    return json.dumps(dict(producer_id="coupled-agent", locus=prompt.split("Locus: ", 1)[1].split("\n", 1)[0],
        carrier_type="discrete_state_carrier" if payload["op_letter"] == "E" else "fiber_carrier",
        primitive_difference="d_rho", alleged_witness=payload["declaration"]["witness"],
        status="proposed_only", authority_effect="None", payload=payload))


def test_both_arms_share_allowance_unique_attempts_and_exact_solver_witness(tmp_path):
    gateway, calls, _ = make_accounted(tmp_path, answer=coupled_answer, max_calls=2)
    summary = asyncio.run(SolverCoupledSwarmBenchmark(model=MODEL, gateway=gateway).execute_benchmark())
    assert len(calls) == 2 and summary.stopped and summary.stop_reason == "CALL_ALLOWANCE_EXHAUSTED"
    assert summary.baseline_evaluated == summary.coupled_evaluated == 1
    assert summary.baseline_refused == 1 and summary.coupled_admitted == 1
    assert summary.coupled_refused == 0 and summary.operational_refusals == 1
    assert len({json.loads(call.user)["attempt_id"] for call in calls}) == 2
    first_coupled = summary.turns[1]["result"]
    assert first_coupled.parsed_proposal.alleged_witness == summary.details[0].witness_id
    assert first_coupled.final_verdict == "COMMITTED_TO_TAPE"


def test_complete_synthetic_coupled_run_retains_g4_unprojected_obligation(tmp_path):
    gateway, calls, _ = make_accounted(tmp_path, answer=coupled_answer)
    summary = asyncio.run(SolverCoupledSwarmBenchmark(model=MODEL, gateway=gateway).execute_benchmark())
    assert len(calls) == 8 and not summary.stopped
    assert summary.baseline_refused == 4 and summary.coupled_admitted == 4
    assert summary.baseline_evaluated == summary.coupled_evaluated == 4
    assert summary.evidence_grade == "UNVERIFIED" and summary.tape_length == 4
    final = summary.turns[-1]["result"]
    assert final.parsed_proposal.payload["unprojected_defect"] == {
        "c0->b0": "1/2", "c1->b1": "-1/2", "c2->b2": "5/2"}


def test_explicit_offline_ignores_environment_and_supplied_transport(monkeypatch):
    monkeypatch.setenv("OPENROUTER_API_KEY", "synthetic-not-a-credential")
    runner = OpenRouterSwarmRunner(api_key="", gateway=object())
    results, metrics = asyncio.run(runner.run_scenario_suite([scenario()]))
    assert results[0].final_verdict == "COMMITTED_TO_TAPE" and results[0].pfp_exchange is None
    assert metrics.evidence_grade == "HOST_FIXTURE_SELF_CONSISTENCY"
    summary = asyncio.run(SolverCoupledSwarmBenchmark(api_key="", gateway=object()).execute_benchmark())
    assert summary.total_tasks == summary.baseline_refused == summary.coupled_admitted == 4
    assert summary.evidence_grade == "HOST_FIXTURE_SELF_CONSISTENCY" and not summary.stopped


def test_optional_schema_preserves_default_and_refuses_conflicting_decoding_before_send(tmp_path):
    gateway, calls, _ = make_accounted(tmp_path, answer={"public": "object"})
    default = complete_pilot_turn(gateway, CandidateRequest("System", "Public task"),
        model=MODEL, task_id="default", attempt_id="default:0", max_tokens=512)
    assert default["ok"] and json.loads(default["content"]) == {"public": "object"}
    conflicting = CandidateRequest("System", "Public task", decoding=DecodingParamsV1(
        response_format={"type": "json_schema", "json_schema": {
            "name": "object", "strict": True, "schema": {"type": "object"}}}))
    refused = complete_pilot_turn(gateway, conflicting, model=MODEL, task_id="conflict",
        attempt_id="conflict:0", max_tokens=512, answer_schema={"type": "string", "minLength": 1})
    assert refused["error"] == "PFP_ANSWER_SCHEMA_CONFLICT" and len(calls) == 1
