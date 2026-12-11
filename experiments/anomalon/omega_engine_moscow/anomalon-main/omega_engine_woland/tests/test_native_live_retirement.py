"""Native fixtures remain available; live turns use the shared PFP backend."""

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.infrastructure import native_bout


def _untouched(*args, **kwargs):
    raise AssertionError("retired native live execution touched a downstream boundary")


def test_native_live_refuses_before_host_credentials_custody_or_writes(tmp_path, monkeypatch):
    monkeypatch.setattr(native_bout, "RustSymbolGameHost", _untouched)
    monkeypatch.setattr(native_bout, "_provider_environ", _untouched)
    monkeypatch.setattr(native_bout, "intelligence_path", _untouched)
    root = tmp_path / "uncreated"

    result = native_bout.run_native_bout(
        "retired_live", "Check the task", repo_root=root,
        ledger_path=root / "calls.jsonl", bout_id="retired", live=True,
        config_path=root / "missing.yaml", env_file=root / "missing.env", environ={},
    )

    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "NATIVE_INSTRUCTION_PLAN_UNBOUND"
    assert "signed instruction plan" in refusal.message
    assert not root.exists()


def test_native_fixture_still_delegates_to_existing_host(tmp_path, monkeypatch):
    calls = []
    expected = Err(Refusal("FIXTURE_SENTINEL", "fixture host was called"))

    class FixtureHost:
        def __init__(self, *, process_environ):
            assert process_environ is None

        def invoke_runtime(self, command, payload):
            calls.append((command, payload))
            return expected

    monkeypatch.setattr(native_bout, "RustSymbolGameHost", FixtureHost)
    result = native_bout.run_native_bout(
        "fixture", "Check the task", repo_root=tmp_path,
        ledger_path=tmp_path / "calls.jsonl", bout_id="fixture",
    )

    assert result is expected
    assert len(calls) == 1
    assert calls[0][0] == "woland_bout"
    assert calls[0][1]["live"] is False
    assert calls[0][1]["objective"] == "Check the task"
    assert not (tmp_path / "calls.jsonl").exists()


def test_native_adapter_live_requires_existing_signed_ingress(tmp_path, monkeypatch):
    monkeypatch.setattr(native_bout, "run_native_bout", _untouched)
    monkeypatch.setattr(native_bout, "intelligence_path", _untouched)
    adapter = native_bout.NativeBoutExecutionAdapter(provider="openrouter")
    result = adapter.execute_bout(
        WolandBoutRequestV1("Check the task", "live_adapter", fixture_mode=False),
        repo_root=tmp_path, learning_guidance="",
    )
    assert result.unwrap_err().code == "NATIVE_INSTRUCTION_ADMISSION_UNBOUND"


def test_native_adapter_admitted_live_delegates_to_pfp_native_host(tmp_path, monkeypatch):
    calls = []
    class Ingress:
        def native_admission(self, request):
            calls.append(("admission", request.task_key))
            return Ok({"signed": "material"})
    expected = Err(Refusal("HOST_SENTINEL", "native host called"))
    def native(*args, **kwargs):
        calls.append((args, kwargs))
        return expected
    monkeypatch.setattr(native_bout, "run_native_bout", native)
    adapter = native_bout.NativeBoutExecutionAdapter(provider="openrouter", instruction_ingress=Ingress(), max_cost_microusd=1000)
    result = adapter.execute_bout(WolandBoutRequestV1("Check", "live", fixture_mode=False), repo_root=tmp_path, learning_guidance="", instruction_plan={"plan": "signed"})
    assert result is expected
    assert calls[0] == ("admission", "live")
    assert calls[1][1]["live"] is True
    assert calls[1][1]["instruction_admission"] == {"signed": "material"}
    assert calls[1][1]["max_cost_microusd"] == 1000


def test_native_adapter_fixture_still_delegates(tmp_path, monkeypatch):
    calls = []
    expected = Err(Refusal("FIXTURE_SENTINEL", "fixture function was called"))

    def fixture(*args, **kwargs):
        calls.append((args, kwargs))
        return expected

    monkeypatch.setattr(native_bout, "run_native_bout", fixture)
    adapter = native_bout.NativeBoutExecutionAdapter()
    result = adapter.execute_bout(
        WolandBoutRequestV1("Check the task", "fixture_adapter"),
        repo_root=tmp_path, learning_guidance="fixture guidance",
    )

    assert result is expected
    assert calls[0][1]["live"] is False
    assert calls[0][1]["learning_guidance"] == "fixture guidance"
