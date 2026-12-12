"""Malformed/unknown-cost replies cannot reach the code oracle or another round."""
import base64
import json
from types import SimpleNamespace

import pytest

from omega_engine_woland.domain.evidence import sha256_ref
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.multi_round_critique_service import MultiRoundCritiqueService


def test_unmeasured_oracle_stops_with_real_candidate_and_no_invented_receipt(tmp_path):
    source, tests = tmp_path / "source.py", tmp_path / "test_source.py"
    source.write_text("x = 1\n")
    tests.write_text("def test_true(): assert True\n")
    calls = []

    def complete(system, user):
        public = json.loads(user)
        calls.append(public)
        binding = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
        return SimpleNamespace(content=json.dumps({**binding, "answer": "x = 2\n"}),
            input_tokens=1, output_tokens=2, cost_usd=0)

    result = MultiRoundCritiqueService(model_port=SimpleNamespace(complete=complete), native_support=DefaultNativeOperationPort()).execute_critique_loop(
        run_key="oracle-unavailable", objective="Update x", base_file_path=source,
        test_file_path=tests, workspace_dir=tmp_path, output_dir=tmp_path / "_ic")
    assert result.is_err
    assert result.unwrap_err().code == "ORACLE_NOT_MEASURED"
    assert len(calls) == 1
    round_dir = next((tmp_path / "_ic").rglob("round_1"))
    assert (round_dir / "candidate_edit.py").read_bytes() == b"x = 2\n"
    assert not (round_dir / "oracle_receipt.json").exists()
    assert not (round_dir / "headstone.json").exists()
    retained = json.loads((round_dir / "raw_reply.json").read_bytes())
    assert retained["oracle_check"]["verdict"] == "NOT_MEASURED"
    assert retained["oracle_check"]["checker_receipt_hex"] == ""
    assert retained["oracle_check"]["reason"] == "No challenge checker is bound to this bout."


@pytest.mark.parametrize("fault,code", [("wrong-task", "PFP_TASK_ENVELOPE"), ("unknown-cost", "UNRECONCILED_COST")])
def test_critique_stops_with_exact_raw_reply(tmp_path, fault, code):
    source = tmp_path / "source.py"
    source.write_text("x = 1\n", encoding="utf-8")
    tests = tmp_path / "test_source.py"
    tests.write_text("def test_true(): assert True\n", encoding="utf-8")
    calls = []

    def complete(system, user):
        public = json.loads(user)
        calls.append(public)
        reply = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
        if fault == "wrong-task":
            reply["task_id"] = "wrong-task"
        return SimpleNamespace(content=json.dumps({**reply, "answer": "x = 2\n"}),
            input_tokens=10, output_tokens=20, cost_usd=None if fault == "unknown-cost" else 0.0001)

    class NeverOracle:
        def check_candidate(self, **kwargs):
            pytest.fail("Invalid or unreconciled reply reached oracle")

    result = MultiRoundCritiqueService(model_port=SimpleNamespace(complete=complete),
        oracle=NeverOracle(), native_support=DefaultNativeOperationPort()).execute_critique_loop(run_key="bound-critique", objective="Update x",
        base_file_path=source, test_file_path=tests, workspace_dir=tmp_path,
        output_dir=tmp_path / "_ic")
    assert result.is_err
    assert result.unwrap_err().code == code
    assert len(calls) == 1
    raw_files = list((tmp_path / "_ic").rglob("raw_reply.json"))
    assert len(raw_files) == 1
    raw = json.loads(raw_files[0].read_text(encoding="utf-8"))
    assert json.loads(raw["reply_text"])["answer"] == "x = 2\n"
    assert raw["cost_usd"] == (None if fault == "unknown-cost" else 0.0001)


@pytest.mark.parametrize("fault", ["bare", "wrong-task", "unknown-cost", "missing-usage", "lone-surrogate", "escaped-surrogate"])
def test_accounted_live_adapter_preserves_actual_completion_and_stops_oracle(tmp_path, fault):
    from hashlib import sha256

    from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway
    from omega_engine_woland.domain.providers.types import Provider
    from omega_engine_woland.infrastructure.live_openrouter_transport import default_pfp_model_port
    from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway
    from omega_engine_woland.runtime import build_multi_round_critique_service

    wires, calls = [], []
    def wire(provider, model, request):
        calls.append(request)
        public = json.loads(request.user)
        text = "  unwrapped actual answer \n" if fault == "bare" else json.dumps({
            **{key: public[key] for key in ("task_id", "attempt_id", "input_sha256")},
            "task_id": "foreign" if fault == "wrong-task" else public["task_id"],
            "answer": 'x = "\ud800"\n' if fault == "escaped-surrogate" else "x = 2\n"})
        if fault == "lone-surrogate":
            text = "\ud800"
        usage = dict(prompt_tokens=20, completion_tokens=10, cost="0.000001")
        if fault == "unknown-cost":
            usage.pop("cost")
        if fault == "missing-usage":
            usage.pop("prompt_tokens")
        raw = json.dumps(dict(id="actual-synthetic-generation", model=model,
            choices=[dict(message=dict(content=text))], usage=usage)).encode()
        wires.append((raw, text))
        return raw
    provider = unbudgeted_gateway(provider=Provider.OPENROUTER, model="vendor/text", transport=wire,
        max_output_tokens=128)
    bound = EstimatedBudgetGateway(provider, model="vendor/text", price=dict(catalog_sha256="test-price",
        row=dict(id="vendor/text", pricing=dict(prompt="0.0000001", completion="0.0000002"))),
        limit_microusd=50000, max_calls=5, accounting_path=tmp_path / "billing.sqlite3",
        run_id="critique", objective_sha256=sha256(b"Update x").hexdigest())
    class NeverOracle:
        def check_candidate(self, **kwargs): pytest.fail("Unusable actual reply reached oracle")
    source, tests = tmp_path / "source.py", tmp_path / "test_source.py"
    source.write_text("x = 1\n")
    tests.write_text("def test_true(): assert True\n")
    service = build_multi_round_critique_service(model_gateway=bound, oracle=NeverOracle())
    result = service.execute_critique_loop(run_key="actual-bound", objective="Update x",
        base_file_path=source, test_file_path=tests, workspace_dir=tmp_path,
        output_dir=tmp_path / "_ic")
    assert result.is_err and len(calls) == 1
    retained = json.loads(next((tmp_path / "_ic").rglob("raw_reply.json")).read_text())
    assert retained["reply_text"] == wires[0][1]
    assert base64.b64decode(retained["provider_wire"]["raw_reply_base64"]) == wires[0][0]
    assert retained["provider_wire"]["raw_reply_sha256"] == sha256_ref(wires[0][0])
    assert retained["accounting_state"].startswith("Completed")
    if fault == "lone-surrogate":
        assert retained["raw_reply_encoding"] == "utf-8-surrogatepass"
        assert result.unwrap_err().code == "PFP_TASK_ENVELOPE"
        assert retained["pfp"]["failure_class"] == "TASK_ENVELOPE"
        assert base64.b64decode(retained["pfp"]["raw_reply_base64"]) == wires[0][1].encode("utf-8", errors="surrogatepass")
    if fault == "escaped-surrogate":
        assert result.unwrap_err().code == "CANDIDATE_INVALID_UNICODE"
        assert retained["raw_reply_encoding"] == "utf-8"
        assert retained["pfp"]["schema_valid"] is True
        assert base64.b64decode(retained["pfp"]["raw_reply_base64"]) == wires[0][1].encode("utf-8")
        assert not list((tmp_path / "_ic").rglob("candidate_edit.py"))
    assert next(bound.reply_root.glob("*.wire")).read_bytes() == wires[0][0]
    assert default_pfp_model_port(gateway=bound).gateway is bound


def test_critique_existing_output_refuses_before_model_and_preserves_tree(tmp_path):
    from omega_engine_woland.use_cases.persistence import run_directory_name

    source, tests = tmp_path / "source.py", tmp_path / "test_source.py"
    source.write_text("x = 1\n")
    tests.write_text("def test_true(): assert True\n")
    output = tmp_path / "_ic"
    run = output / "runs" / run_directory_name("retained-run", native_support=DefaultNativeOperationPort())
    run.mkdir(parents=True)
    (run / "raw_reply.json").write_bytes(b"original historical bytes\n")
    before = {path.relative_to(output): path.read_bytes() if path.is_file() else None
        for path in output.rglob("*")}
    model = SimpleNamespace(complete=lambda *args: pytest.fail("retained output dispatched a model"))
    result = MultiRoundCritiqueService(model_port=model, native_support=DefaultNativeOperationPort()).execute_critique_loop(
        run_key="retained-run", objective="Update x", base_file_path=source,
        test_file_path=tests, workspace_dir=tmp_path, output_dir=output)
    assert result.is_err and result.unwrap_err().code == "RUN_OUTPUT_EXISTS"
    after = {path.relative_to(output): path.read_bytes() if path.is_file() else None
        for path in output.rglob("*")}
    assert before == after


def test_empty_provider_wire_is_retained(tmp_path):
    source, tests = tmp_path / "source.py", tmp_path / "test_source.py"
    source.write_text("x = 1\n")
    tests.write_text("def test_true(): assert True\n")
    reply = SimpleNamespace(
        content="not-json", raw_reply_bytes=b"", model="fixture",
        input_tokens=1, output_tokens=1, cost_usd=0, accounting_state="CompletedSettled",
        reported_cost_usd=0)
    result = MultiRoundCritiqueService(
        model_port=SimpleNamespace(complete=lambda *_args: reply), native_support=DefaultNativeOperationPort()).execute_critique_loop(
        run_key="empty-wire", objective="Update x", base_file_path=source,
        test_file_path=tests, workspace_dir=tmp_path, output_dir=tmp_path / "_ic")
    assert result.is_err
    retained = json.loads(next((tmp_path / "_ic").rglob("raw_reply.json")).read_text(encoding="utf-8"))
    assert retained["provider_wire"] == {
        "raw_reply_base64": "",
        "raw_reply_bytes": 0,
        "raw_reply_sha256": sha256_ref(b""),
    }


def test_default_live_model_refuses_without_accounting_before_credentials(monkeypatch):
    from omega_engine_woland.infrastructure import live_openrouter_transport
    from omega_engine_woland.runtime import build_multi_round_critique_service
    # The adapter has no credential or raw transport constructor to call.
    assert not hasattr(live_openrouter_transport, "resolve_openrouter_api_key")
    assert not hasattr(live_openrouter_transport, "OpenAiCompatTransport")
    with pytest.raises(ValueError, match="ACCOUNTED_PFP_GATEWAY_REQUIRED"):
        build_multi_round_critique_service()
    with pytest.raises(ValueError, match="LEGACY_SEAT_TRANSPORT_RETIRED"):
        live_openrouter_transport.default_pfp_seat_transport()



def test_live_adapter_rejects_forged_public_input_before_any_send(tmp_path):
    from omega_engine_pfp.tests.test_estimated_gateway import actual_gateway
    from omega_engine_woland.infrastructure.live_openrouter_transport import default_pfp_model_port
    gateway, calls = actual_gateway(tmp_path)
    public = dict(task_id="task", attempt_id="attempt", input_sha256="0" * 64,
        objective="Do the task", input={"prompt": "real input"}, answer_schema={"type": "string"})
    with pytest.raises(ValueError, match="PFP_TASK_INPUT_BINDING_MISMATCH"):
        default_pfp_model_port(gateway=gateway).complete("System", json.dumps(public))
    assert calls == []
