"""Real native custody for bounded diagnostics, never native authorization."""
import copy
import hashlib
import json
import math
from pathlib import Path
from types import MappingProxyType

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.intergates.evaluator import IntergateEvaluator
from omega_engine_woland.domain.intergates.intergate_loader import find_intergates_dir
from omega_engine_woland.domain.models import SymbolGameRequestV1
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.infrastructure.symbol_game_checker import SymbolGameCandidateChecker
from omega_engine_woland.use_cases.intergate_transition import persist_intergate_transition


def test_real_native_writer_retains_diagnostic_pass_as_open_residual(tmp_path: Path, native_trace):
    payload = {"prompt_complexity_delta": 1, "agent_capacity_score": 1}
    result = persist_intergate_transition(
        tmp_path, task_key="transition-positive", intergate_id="PFP-IG-01-FLOW-BAND",
        payload=payload,
        native_support=DefaultNativeOperationPort(),
    )
    assert isinstance(result, Ok)
    folder = result.value
    assert {p.name for p in folder.iterdir() if p.is_file()} == {
        "receipt.json", "summary.json", "uns.md", "ddc.jsonl", "uts.jsonl",
    }
    summary = json.loads((folder / "summary.json").read_bytes())
    assert summary["terminal_verdict"] == "OPEN_RESIDUAL"
    assert summary["authority_effect"] == "None"
    assert summary["intergate_diagnostic"]["status"] == "PASS"
    binding = summary["intergate_input"]
    assert binding["payload"] == payload
    assert binding["history_edges"] == []
    independent = json.dumps(binding, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode()
    assert summary["intergate_input_sha256"] == hashlib.sha256(independent).hexdigest()
    assert summary["can_authorize"] is False
    assert summary["provider_calls"] == 0
    receipt = json.loads((folder / "receipt.json").read_bytes())
    for filename in ("uns.md", "summary.json", "ddc.jsonl", "uts.jsonl"):
        assert receipt[filename.split(".")[0] + "_sha256"] == hashlib.sha256((folder / filename).read_bytes()).hexdigest()
    _retained(result, native_trace)


FLOW = "PFP-IG-01-FLOW-BAND"
EDGE = "PFP-01-HELLA->PFP-02-KOROVIEV"
METRICS = {"prompt_complexity_delta": 1, "agent_capacity_score": 1}
BUNDLE_FILES = {"receipt.json", "summary.json", "uns.md", "ddc.jsonl", "uts.jsonl"}


def _profile_bytes(value):
    return json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False,
    ).encode("utf-8")


@pytest.fixture(autouse=True)
def native_trace(monkeypatch):
    """Observe and delegate the native evaluator and writer; refuse any bout dispatch."""
    trace = {"operations": [], "transport_actions": []}
    original_file = RustSymbolGameHost.invoke_runtime_with_file
    original_runtime = RustSymbolGameHost.invoke_runtime

    def observed_file(self, action, payload, *, file_action):
        assert action == "woland_support"
        assert file_action == "woland_support_file"
        assert payload["operation"] in {"gate_evaluate", "skill_persist"}
        trace["operations"].append(copy.deepcopy(payload))
        return original_file(self, action, payload, file_action=file_action)

    def observed_runtime(self, action, payload):
        assert action in {"woland_support", "woland_support_file"}
        trace["transport_actions"].append(action)
        return original_runtime(self, action, payload)

    monkeypatch.setattr(RustSymbolGameHost, "invoke_runtime_with_file", observed_file)
    monkeypatch.setattr(RustSymbolGameHost, "invoke_runtime", observed_runtime)
    return trace


def _retained(result, trace, *, operations=("gate_evaluate", "skill_persist")):
    assert isinstance(result, Ok), result
    folder = result.value
    assert {path.name for path in folder.iterdir() if path.is_file()} == BUNDLE_FILES
    summary = json.loads((folder / "summary.json").read_bytes())
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert summary["terminal_verdict"] == receipt["terminal_verdict"] == "OPEN_RESIDUAL"
    assert summary["authority_effect"] == receipt["authority_effect"] == "None"
    assert summary["intergate_diagnostic"]["authority_effect"] == "None"
    assert summary["can_authorize"] is False
    assert summary["automatic_native_composition"] is False
    assert summary["provider_calls"] == 0
    assert summary["canonicalization_profile"] == "python-sorted-json-utf8-v1"
    binding = summary["intergate_input"]
    assert summary["intergate_input_sha256"] == hashlib.sha256(_profile_bytes(binding)).hexdigest()
    spec_dir = find_intergates_dir()
    assert binding["specification_sha256"] == {
        path.name: hashlib.sha256(path.read_bytes()).hexdigest()
        for path in spec_dir.glob("*.yaml")
    }
    assert len(binding["specification_sha256"]) == 10
    for filename in BUNDLE_FILES - {"receipt.json"}:
        assert receipt[filename.split(".")[0] + "_sha256"] == hashlib.sha256(
            (folder / filename).read_bytes(),
        ).hexdigest()
    assert [call["operation"] for call in trace["operations"]] == list(operations)
    assert len(trace["transport_actions"]) == len(operations)
    return summary


@pytest.mark.parametrize("payload", [{}, {"prompt_complexity_delta": 1}, {**METRICS, "agent_capacity_score": True}])
def test_real_writer_retains_missing_or_wrong_metrics_as_blocked(tmp_path, native_trace, payload):
    result = persist_intergate_transition(tmp_path, task_key="missing-metrics", intergate_id=FLOW, payload=payload, native_support=DefaultNativeOperationPort())
    summary = _retained(result, native_trace)
    assert summary["intergate_diagnostic"]["status"] == "BLOCKED"
    assert summary["intergate_diagnostic"]["refusal_code"] == "INTERGATE_PAYLOAD_INVALID"
    assert summary["intergate_input"]["payload"] == payload


def test_real_writer_retains_unknown_spec_as_blocked(tmp_path, native_trace):
    result = persist_intergate_transition(tmp_path, task_key="unknown-spec", intergate_id="PFP-IG-99-UNKNOWN", payload=METRICS, native_support=DefaultNativeOperationPort())
    summary = _retained(result, native_trace, operations=("skill_persist",))
    assert summary["intergate_diagnostic"]["status"] == "BLOCKED"
    assert summary["intergate_diagnostic"]["refusal_code"] == "INTERGATE_SPEC_NOT_FOUND"


@pytest.mark.parametrize("descent,status,code", [
    (None, "BLOCKED", "INTERGATE_DESCENT_UNMEASURED"),
    (False, "DIVERTED", "CURVATURE_OBSTRUCTION_DETECTED"),
    (True, "PASS", None),
    ("false", "BLOCKED", "INTERGATE_PAYLOAD_INVALID"),
])
def test_real_writer_retains_repeated_edge_and_explicit_descent(tmp_path, native_trace, descent, status, code):
    payload = dict(METRICS)
    if descent is not None:
        payload["residual_descent_observed"] = descent
    result = persist_intergate_transition(
        tmp_path, task_key="repeated-edge", intergate_id=FLOW, payload=payload, history_edges=(EDGE, EDGE),
        native_support=DefaultNativeOperationPort(),
    )
    # A non-boolean descent flag is refused before the native evaluator runs.
    evaluated = () if descent == "false" else ("gate_evaluate",)
    summary = _retained(result, native_trace, operations=(*evaluated, "skill_persist"))
    diagnostic = summary["intergate_diagnostic"]
    assert diagnostic["status"] == status
    assert diagnostic["refusal_code"] == code
    assert summary["intergate_input"]["history_edges"] == [EDGE, EDGE]
    if descent is False:
        assert diagnostic["curvature_obstruction"]["detected"] is True
        assert diagnostic["transition_to"] == "PFP-11-STRAVINSKY"


def test_caller_mutation_cannot_rebind_captured_payload_or_history(tmp_path, monkeypatch, native_trace):
    payload = {**METRICS, "notes": {"observations": ["before"]}}
    history = ["prior-edge"]
    expected = copy.deepcopy(payload)
    original = IntergateEvaluator.evaluate_transition

    def mutate_after_capture(self, intergate_id, captured_payload, history_edges=()):
        payload["agent_capacity_score"] = 100
        payload["notes"]["observations"].append("after")
        history.extend([EDGE, EDGE])
        return original(self, intergate_id, captured_payload, history_edges)

    monkeypatch.setattr(IntergateEvaluator, "evaluate_transition", mutate_after_capture)
    result = persist_intergate_transition(
        tmp_path, task_key="snapshot-custody", intergate_id=FLOW, payload=payload, history_edges=history,
        native_support=DefaultNativeOperationPort(),
    )
    summary = _retained(result, native_trace)
    assert payload != expected and history == ["prior-edge", EDGE, EDGE]
    assert summary["intergate_input"]["payload"] == expected
    assert summary["intergate_input"]["history_edges"] == ["prior-edge"]
    assert summary["intergate_diagnostic"]["status"] == "PASS"


def _actual_finite_checker_payload():
    """Real Python finite C011 checker receipt, then the existing native parser.

    This is not a trusted native-checker admission claim.
    """
    case = {"challenge": "c011", "nodes": ["a", "b"], "edges": [["a", "b"]], "claims": {"a->b": "1/10"}}
    candidate = _profile_bytes({"status": "SOLVED", "phi1": "0", "potential": {"a": "0", "b": "1/10"}, "repair": {}, "dual": {}})
    check = SymbolGameCandidateChecker(SymbolGameRequestV1(json.dumps(case))).check_candidate(
        run_key="terminal-custody", objective="Finite C011 checker control", candidate_id="finite-candidate",
        candidate_bytes=candidate, carrier_context=None,
    ).unwrap()
    assert check.verdict.value == "ACCEPTED"
    return {
        "candidate_summary_text": "What it supports: this finite check. What it does not support: a general theorem. Narrowest defensible claim: this case. Next test needed: independent replay.",
        "checker_receipt_verdict": "ACCEPTED", "candidate_content": candidate.decode("utf-8"),
        "checker_receipt_hex": check.checker_receipt_bytes.hex(),
    }


@pytest.mark.parametrize("transplant", [False, True])
def test_real_checker_receipt_is_candidate_bound_before_native_custody(tmp_path, native_trace, transplant):
    payload = _actual_finite_checker_payload()
    if transplant:
        payload["candidate_content"] += " "
    result = persist_intergate_transition(
        tmp_path, task_key="terminal-binding", intergate_id="PFP-IG-10-TERMINAL-REALITY-TETHER", payload=payload,
        native_support=DefaultNativeOperationPort(),
    )
    summary = _retained(result, native_trace)
    assert summary["intergate_input"]["payload"] == payload
    assert summary["intergate_diagnostic"]["status"] == ("BLOCKED" if transplant else "PASS")
    assert summary["intergate_diagnostic"]["refusal_code"] == ("CHECKER_RECEIPT_CANDIDATE_MISMATCH" if transplant else None)


@pytest.mark.parametrize("payload", [None, [], MappingProxyType(METRICS), {"nested": (1,)}, {1: "non-string key"}, {"nested": {False: "boolean key"}}, {"metric": math.nan}, {"metric": math.inf}, {"metric": -math.inf}, {"surrogate": "\ud800"}])
def test_non_json_or_nonfinite_payload_refuses_before_native(tmp_path, native_trace, payload):
    result = persist_intergate_transition(tmp_path, task_key="invalid-payload", intergate_id=FLOW, payload=payload, native_support=DefaultNativeOperationPort())
    assert isinstance(result, Err)
    assert result.error.code == "INTERGATE_DIAGNOSTIC_INVALID"
    assert native_trace == {"operations": [], "transport_actions": []}
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize("history", [None, "edge", 1, {"edge": 1}, [None], [True]])
def test_malformed_history_refuses_before_native(tmp_path, native_trace, history):
    result = persist_intergate_transition(tmp_path, task_key="invalid-history", intergate_id=FLOW, payload=METRICS, history_edges=history, native_support=DefaultNativeOperationPort())
    assert isinstance(result, Err)
    assert result.error.code == "INTERGATE_DIAGNOSTIC_INVALID"
    assert native_trace == {"operations": [], "transport_actions": []}
    assert list(tmp_path.iterdir()) == []


def test_cycles_and_excessive_nesting_refuse_before_native(tmp_path, native_trace):
    cyclic = {}
    cyclic["cycle"] = cyclic
    nested = "leaf"
    for _ in range(66):
        nested = {"next": nested}
    for payload in (cyclic, {"nested": nested}):
        result = persist_intergate_transition(tmp_path, task_key="invalid-depth", intergate_id=FLOW, payload=payload, native_support=DefaultNativeOperationPort())
        assert isinstance(result, Err)
        assert result.error.code == "INTERGATE_DIAGNOSTIC_INVALID"
    assert native_trace == {"operations": [], "transport_actions": []}
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize("extra,allowed", [(0, True), (1, False)])
def test_exact_utf8_input_size_boundary(tmp_path, native_trace, extra, allowed):
    payload = {**METRICS, "padding": ""}
    base = {"intergate_id": FLOW, "payload": payload, "history_edges": []}
    payload["padding"] = "x" * (65536 - len(_profile_bytes(base)) + extra)
    assert len(_profile_bytes(base)) == 65536 + extra
    result = persist_intergate_transition(tmp_path, task_key="input-size-bound", intergate_id=FLOW, payload=payload, native_support=DefaultNativeOperationPort())
    if allowed:
        summary = _retained(result, native_trace)
        assert summary["intergate_diagnostic"]["status"] == "PASS"
        assert native_trace["transport_actions"] == ["woland_support_file", "woland_support_file"]
    else:
        assert isinstance(result, Err)
        assert result.error.code == "INTERGATE_DIAGNOSTIC_INVALID"
        assert native_trace == {"operations": [], "transport_actions": []}
        assert list(tmp_path.iterdir()) == []


def test_actual_native_io_refusal_is_not_reported_as_success(tmp_path, native_trace):
    destination = tmp_path / "file-not-directory"
    destination.write_bytes(b"preserve existing bytes")
    result = persist_intergate_transition(destination, task_key="native-io-refusal", intergate_id=FLOW, payload=METRICS, native_support=DefaultNativeOperationPort())
    assert isinstance(result, Err)
    assert result.error.code == "RUN_FOLDER_PERSIST_FAILED"
    assert [call["operation"] for call in native_trace["operations"]] == ["gate_evaluate", "skill_persist"]
    assert native_trace["transport_actions"] == ["woland_support", "woland_support"]
    assert destination.read_bytes() == b"preserve existing bytes"
    assert {path.name for path in tmp_path.iterdir()} == {"file-not-directory"}


def test_actual_writer_refuses_replay_overwrite_and_preserves_first_bundle(tmp_path, native_trace):
    first = persist_intergate_transition(tmp_path, task_key="same-run", intergate_id=FLOW, payload=METRICS, native_support=DefaultNativeOperationPort())
    _retained(first, native_trace)
    before = {path.name: path.read_bytes() for path in first.value.iterdir() if path.is_file()}
    second = persist_intergate_transition(tmp_path, task_key="same-run", intergate_id=FLOW, payload={}, native_support=DefaultNativeOperationPort())
    assert isinstance(second, Err)
    assert second.error.code == "RUN_FOLDER_EXISTS"
    assert [call["operation"] for call in native_trace["operations"]] == [
        "gate_evaluate", "skill_persist", "gate_evaluate", "skill_persist"]
    assert before == {path.name: path.read_bytes() for path in first.value.iterdir() if path.is_file()}
