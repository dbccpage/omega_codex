"""Public graph sends consume fresh admitted instructions through accounted PFP."""

import json
from dataclasses import replace
from types import SimpleNamespace

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.estate_ports import AntiSkillDecisionV1
from omega_engine_woland.domain.graph_task import read_json
from omega_engine_woland.domain.instruction_ingress import instruction_request_digest
from omega_engine_woland.infrastructure.graph_adapter import GraphCandidateChecker, NativeGraphEvaluator
from omega_engine_woland.infrastructure.providers.adapters import graph_task_adapter as adapter_module
from omega_engine_woland.runtime import build_graph_service
from omega_engine_woland.tests.test_graph_pfp_boundary import configured, task
from omega_engine_woland.tests.test_ingress_ordering import bound_instruction_receipt


class Gate:
    def __init__(self, disposition="CLEAR"):
        self.disposition, self.calls = disposition, []

    def evaluate(self, stage, subject):
        self.calls.append(subject)
        return Ok(AntiSkillDecisionV1(stage=stage, subject_id=subject["subject_id"],
            disposition=self.disposition, registry_id="sha256:" + "1" * 64,
            activation_profile_digest="sha256:" + "2" * 64, hit_ids=(),
            receipt_id="sha256:" + "3" * 64))


def admitted(tmp_path, *, mode="repair", ingress=None, gate=None, fault=None):
    _, gateway, calls, wires = configured(tmp_path, fault=fault)
    request = adapter_module.graph_instruction_request(task(), mode, "openrouter", "vendor/model")
    receipt = bound_instruction_receipt(request)
    ingress = ingress or SimpleNamespace(pre_dispatch=lambda _: Ok(receipt))
    gate = gate or Gate()
    adapter = adapter_module.GraphProviderAdapter(
        NativeGraphEvaluator(), gateway=gateway, provider="openrouter", model="vendor/model",
        instruction_request=request, instruction_ingress=ingress, anti_skill_gate=gate)
    return adapter, gateway, calls, wires, request, ingress, gate


def test_public_factory_admits_bound_task_and_consumes_instruction_bodies(tmp_path):
    adapter, gateway, calls, _, request, ingress, gate = admitted(tmp_path)
    service = build_graph_service(tmp_path / "runs", task=task(), mode="repair", gateway=gateway,
        provider="openrouter", model="vendor/model", instruction_ingress=ingress,
        anti_skill_gate=gate)
    result = service.run_graph(task(), "repair")
    assert result.is_ok, result
    turn = read_json(result.unwrap().result.model_turns[0])
    instruction = turn["metadata"]["instruction_ingress"]
    assert instruction["request_digest"] == instruction_request_digest(request)
    body = instruction["plan"]["ordered_operand_bodies"][0]
    assert body in calls[0].system
    assert gate.calls
    assert turn["validation_outcome"] == "VALID"
    count = len(calls)
    repeated = service.run_graph(task(), "repair")
    assert repeated.is_err and repeated.unwrap_err().code == "GRAPH_OUTPUT_EXISTS"
    assert len(calls) == count


@pytest.mark.parametrize("changed", ["task", "mode"])
def test_public_factory_rejects_different_execution_before_send(tmp_path, changed):
    _, gateway, calls, _, _, ingress, gate = admitted(tmp_path)
    service = build_graph_service(tmp_path / "runs", task=task(), mode="repair", gateway=gateway,
        provider="openrouter", model="vendor/model", instruction_ingress=ingress,
        anti_skill_gate=gate)
    declared = replace(task(), task_id="different graph") if changed == "task" else task()
    result = service.run_graph(declared, "diagnose" if changed == "mode" else "repair")
    assert result.is_err
    assert result.unwrap_err().code == "GRAPH_INSTRUCTION_REQUEST_MISMATCH"
    assert calls == [] and gate.calls == []


@pytest.mark.parametrize("fault", ["malformed", "hash_only", "wrong_request", "wrong_body", "wrong_count"])
def test_invalid_instruction_admission_never_reaches_provider(tmp_path, fault):
    request = adapter_module.graph_instruction_request(task(), "repair", "openrouter", "vendor/model")
    receipt = bound_instruction_receipt(request)
    if fault == "malformed":
        receipt = {"accepted": True}
    elif fault == "hash_only":
        receipt = replace(receipt, plan_payload=None)
    elif fault == "wrong_request":
        receipt = replace(receipt, request_digest="sha256:" + "0" * 64)
    else:
        plan = receipt.native_instruction_plan()
        if fault == "wrong_body":
            plan["ordered_operand_bodies"][0] += " Mutated."
        else:
            plan["instruction_bytes"] = True
        receipt = replace(receipt, plan_payload=json.dumps(plan, sort_keys=True,
            separators=(",", ":"), ensure_ascii=True).encode("ascii"))
    ingress = SimpleNamespace(pre_dispatch=lambda _: Ok(receipt))
    adapter, _, calls, _, _, _, gate = admitted(tmp_path, ingress=ingress)
    result = adapter.propose(task())
    assert result.is_err
    assert calls == [] and gate.calls == []


@pytest.mark.parametrize("changed", ["task", "mode", "model", "provider"])
def test_bound_adapter_rejects_changed_dispatch_identity(tmp_path, changed):
    adapter, _, calls, _, _, _, gate = admitted(tmp_path)
    declared = task()
    if changed == "task":
        declared = replace(declared, task_id="other graph name")
    elif changed == "mode":
        adapter._instruction_mode = "diagnose"
    else:
        setattr(adapter, changed, "other")
    assert adapter.propose(declared).is_err
    assert calls == [] and gate.calls == []


def test_anti_skill_hold_prevents_provider_dispatch(tmp_path):
    gate = Gate("HOLD")
    adapter, _, calls, _, _, _, _ = admitted(tmp_path, gate=gate)
    result = adapter.propose(task())
    assert result.is_err and result.unwrap_err().code == "ANTI_SKILL_PRE_DISPATCH_UNCLEARED"
    assert calls == [] and len(gate.calls) == 1


def test_each_turn_rechecks_admission_without_resetting_shared_allowance(tmp_path):
    _, gateway, calls, _ = configured(tmp_path, max_calls=1)
    request = adapter_module.graph_instruction_request(task(), "repair", "openrouter", "vendor/model")
    admission_calls = []

    def pre_dispatch(actual):
        admission_calls.append(actual)
        return Ok(bound_instruction_receipt(actual))

    gate = Gate()
    adapter = adapter_module.GraphProviderAdapter(NativeGraphEvaluator(), gateway=gateway,
        provider="openrouter", model="vendor/model", instruction_request=request,
        instruction_ingress=SimpleNamespace(pre_dispatch=pre_dispatch), anti_skill_gate=gate)
    assert read_json(adapter.propose(task()).unwrap())["validation_outcome"] == "VALID"
    stopped = read_json(adapter.propose(task()).unwrap())
    assert stopped["validation_outcome"] == "NOT_MEASURED"
    assert stopped["metadata"]["pfp_turn"]["stop"]
    assert len(calls) == 1 and len(admission_calls) == len(gate.calls) == 2
    assert adapter.propose(task()).is_err
    assert len(admission_calls) == 2


def test_actual_signed_sources_are_rechecked_before_critique(tmp_path):
    import hashlib
    import os
    from pathlib import Path

    from omega_engine_woland.infrastructure.estates.oewas_native_anti_skill import (
        load_native_anti_skill_gate,
    )
    from omega_engine_woland.tests.test_oewas_signed_ingress import _signed_fixture, _source

    request = adapter_module.graph_instruction_request(task(), "repair", "openrouter", "vendor/model")
    ingress, _, source, plan = _signed_fixture(tmp_path, request=request)
    binary = Path(os.environ["OMEGA_SYMBOL_GAME_HOST"])
    native_gate = load_native_anti_skill_gate(
        binary, hashlib.sha256(binary.read_bytes()).hexdigest()).unwrap()
    gate_calls = []

    def evaluate(stage, subject):
        decision = native_gate.evaluate(stage, subject)
        gate_calls.append(decision)
        return decision

    gate = SimpleNamespace(evaluate=evaluate, calls=gate_calls)
    adapter, _, calls, _, _, _, gate = admitted(tmp_path, ingress=ingress, gate=gate)
    proposal = read_json(adapter.propose(task()).unwrap())
    assert proposal["validation_outcome"] == "VALID"
    assert plan.ordered_operand_bodies[0] in calls[0].system
    assert proposal["metadata"]["instruction_ingress"]["plan"]["plan_digest"] == plan.plan_digest
    assert gate_calls[0].unwrap().disposition == "CLEAR"
    raw = task().candidate_bytes(task().repair_catalog[0])
    evaluation = NativeGraphEvaluator().evaluate(task(), raw,
        GraphCandidateChecker().check(task(), raw)).unwrap()
    critique = read_json(adapter.critique(task(), evaluation, 0).unwrap())
    # The fixture returns a proposal to both roles: transport is admitted, but
    # the independent critique language still rejects that wrong answer shape.
    assert critique["validation_outcome"] == "INVALID"
    assert plan.ordered_operand_bodies[0] in calls[1].system
    first_binding = proposal["metadata"]["pfp_turn"]["pfp"]["binding"]
    second_binding = critique["metadata"]["pfp_turn"]["pfp"]["binding"]
    assert first_binding["attempt_id"] != second_binding["attempt_id"]
    source.write_bytes(_source("Changed independently admitted instruction."))
    refused = adapter.critique(task(), evaluation, 1)
    assert refused.is_err and refused.unwrap_err().code == "OEWAS_PLAN_OR_SCOPE_MISMATCH"
    assert len(calls) == len(gate.calls) == 2


def test_public_binding_does_not_restrict_original_graph_display_names():
    declared = replace(task(), task_id="a graph with spaces / and Unicode Ω", max_candidates=0)
    request = adapter_module.graph_instruction_request(declared, "diagnose", "openrouter", "vendor/model")
    assert request.task_key == "graph:" + declared.task_ref.removeprefix("sha256:")
    assert request.carrier_context["graph_task_ref"] == declared.task_ref
    assert request.compute_budget == 1


def test_public_admission_configuration_cannot_silently_select_offline(tmp_path):
    with pytest.raises(ValueError, match="requires a configured gateway"):
        build_graph_service(tmp_path, task=task(), mode="repair", anti_skill_gate=Gate())


@pytest.mark.parametrize("missing", ["instruction_ingress", "anti_skill_gate"])
def test_public_gateway_requires_both_admission_ports_before_dispatch(tmp_path, missing):
    _, gateway, calls, _, _, ingress, gate = admitted(tmp_path)
    ports = dict(instruction_ingress=ingress, anti_skill_gate=gate)
    ports[missing] = None
    with pytest.raises(ValueError, match="GRAPH_INSTRUCTION_INGRESS_UNBOUND"):
        build_graph_service(tmp_path / "runs", task=task(), mode="repair", gateway=gateway,
            provider="openrouter", model="vendor/model", **ports)
    assert calls == [] and gate.calls == []


def test_output_file_parent_refuses_before_any_send(tmp_path):
    _, gateway, calls, _, _, ingress, gate = admitted(tmp_path)
    output = tmp_path / "existing.txt"
    output.write_text("preserve these original bytes", encoding="utf-8")
    service = build_graph_service(output, task=task(), mode="repair", gateway=gateway,
        provider="openrouter", model="vendor/model", instruction_ingress=ingress,
        anti_skill_gate=gate)
    result = service.run_graph(task(), "repair")
    assert result.is_err and result.unwrap_err().code == "GRAPH_OUTPUT_UNAVAILABLE"
    assert calls == [] and gate.calls == []
    assert output.read_text(encoding="utf-8") == "preserve these original bytes"
