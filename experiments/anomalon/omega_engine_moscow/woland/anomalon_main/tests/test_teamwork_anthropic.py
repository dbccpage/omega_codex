"""Anthropic provider template on the shared remote teamwork base, without network calls."""

import hashlib
import json
import tempfile

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.providers.attempt import AdmittedRequest, CompletionOutcome
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    CandidateResponse,
    DecodingParamsV1,
    Provider,
    ProviderConfigError,
)
from omega_engine_woland.infrastructure import teamwork_anthropic, teamwork_openrouter
from omega_engine_woland.infrastructure.providers.anthropic_messages import build_anthropic_body
from omega_engine_woland.infrastructure.providers.openai_compat import build_openai_compat_body
from omega_engine_woland.infrastructure.teamwork_remote import remote_factory
from omega_engine_woland.tests.test_teamwork_openrouter import (
    Gateway,
    OfflineFixtureOpenRouterTeamworkExecutor,
    action,
)
from omega_engine_woland.use_cases.providers.completion import request_digest
from omega_engine_woland.use_cases.teamwork import next_action

MODEL = "claude-haiku-5-5"


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


class AnthropicGateway:
    """Synthetic Messages reply bound to the prepared PFP envelope; no transport."""

    def __init__(self, answer, *, provider="anthropic", rated="0.000052"):
        self.answer, self.provider, self.rated, self.calls = answer, provider, rated, []

    def for_action(self, action_id):
        self.bound = action_id
        return self

    def action(self, action_id):
        if action_id != self.bound:
            raise KeyError(action_id)
        return {"rated_cost_usd": self.rated}

    def complete_result(self, request, **kwargs):
        self.calls.append((request, kwargs))
        public, _end = json.JSONDecoder().raw_decode(request.user)
        content = json.dumps({key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
            | {"answer": self.answer})
        admitted = AdmittedRequest("attempt-1", "", "sha256:request", Provider.ANTHROPIC, MODEL,
            request, 512, None, None)
        candidate = CandidateResponse(content, MODEL, self.provider, input_tokens=20, output_tokens=10,
            generation_id="msg-1", transport="synthetic-unit")
        wire = json.dumps({"type": "message", "id": "msg-1", "model": MODEL,
            "content": [{"type": "text", "text": content}],
            "usage": {"input_tokens": 20, "output_tokens": 10}}).encode()
        return Ok(CompletionOutcome(candidate, admitted, reply_bytes=wire, state="CompletedRatedEstimate"))


class OfflineAnthropicExecutor(teamwork_anthropic.AnthropicTeamworkExecutor):
    """Test-only PFP seam; the public dispatch guard is tested separately."""

    def __call__(self, pending):
        return self._execute_action(pending)


def test_anthropic_template_sends_no_sampling_or_disabled_thinking_and_records_rating():
    gateway = AnthropicGateway("def answer(): return 42")
    observed = OfflineAnthropicExecutor(gateway, MODEL, effort="low")(action())
    assert not observed.blocked and observed.content == "def answer(): return 42"
    assert observed.worker == "anthropic:" + MODEL
    request, kwargs = gateway.calls[0]
    assert kwargs == {"provider": Provider.ANTHROPIC, "model": MODEL}
    assert request.decoding.temperature is None and request.decoding.thinking is None
    assert request.decoding.effort == "low" and request.decoding.allow_fallbacks is False
    assert observed.metadata["rated_cost_usd"] == "0.000052"
    assert observed.metadata["cost_usd"] is None
    assert observed.metadata["effort"] == "low"


def test_anthropic_template_refuses_a_reply_labelled_with_another_provider():
    observed = OfflineAnthropicExecutor(AnthropicGateway("x", provider="openrouter"), MODEL)(action())
    assert observed.blocked and observed.metadata["failure_code"] == "PROVIDER_MODE_MISMATCH"


def test_anthropic_template_refuses_an_unknown_effort_before_dispatch():
    gateway = AnthropicGateway("x")
    with pytest.raises(ValueError, match="INVALID_EFFORT"):
        OfflineAnthropicExecutor(gateway, MODEL, effort="extreme")(action())
    assert gateway.calls == []


def test_openrouter_template_keeps_its_decoding_and_refuses_effort():
    gateway = Gateway("def answer(): return 42")
    with pytest.raises(ValueError, match="EFFORT_UNSUPPORTED"):
        OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model", effort="low")(action())
    assert gateway.calls == []
    assert teamwork_openrouter.OpenRouterTeamworkExecutor.template.name == "openrouter"
    assert teamwork_anthropic.AnthropicTeamworkExecutor.template.name == "anthropic"


def test_public_dispatch_refuses_a_gateway_bound_to_another_run(tmp_path):
    from omega_engine_pfp.tests.test_anthropic_accounted_turn import make_gateway

    gateway, calls, _raw = make_gateway(tmp_path, model=MODEL)
    with pytest.raises(ValueError, match=r"DURABLE_RUN_SCOPE_MISMATCH: .*\$4\.00"):
        teamwork_anthropic.AnthropicTeamworkExecutor(gateway, MODEL)(action())
    with pytest.raises(ValueError, match=r"DURABLE_RUN_SCOPE_MISMATCH: .*\$0\.05"):
        teamwork_openrouter.OpenRouterTeamworkExecutor(gateway, MODEL)(action())
    assert calls == []


@pytest.mark.parametrize("options", [
    {"max_cost_microusd": 1000},
    {"max_estimated_cost_microusd": 4_000_001},
    {"max_estimated_cost_microusd": 0},
    {"max_estimated_cost_microusd": 1000, "allow_unbounded_cost": True},
    {"max_estimated_cost_microusd": 1000, "pricing_snapshot": None},
])
def test_anthropic_factory_refuses_before_any_gateway_or_credential(monkeypatch, tmp_path, options):
    monkeypatch.setattr(teamwork_anthropic, "create_accounted_anthropic_gateway",
        lambda *a, **kw: pytest.fail("gateway constructed before admission"))
    options = {"pricing_snapshot": {"rows": []}, **options}
    with pytest.raises(ValueError):
        teamwork_anthropic.create_anthropic_executor(MODEL, 512, accounting_path=tmp_path / "run.sqlite3",
            run_id="one-run", objective_sha256="a" * 64, **options)


def test_anthropic_factory_binds_the_snapshot_and_effort(monkeypatch, tmp_path):
    calls = []
    sentinel = object()
    monkeypatch.setattr(teamwork_anthropic, "create_accounted_anthropic_gateway",
        lambda *a, **kw: calls.append((a, kw)) or sentinel)
    snapshot = {"rows": ["pinned"]}
    executor = teamwork_anthropic.create_anthropic_executor(MODEL, 512, max_estimated_cost_microusd=2_000_000,
        accounting_path=tmp_path / "run.sqlite3", run_id="one-run", objective_sha256="a" * 64,
        pricing_snapshot=snapshot, effort="medium")
    assert executor.gateway is sentinel and executor.effort == "medium"
    assert executor.execution_mode == "anthropic"
    (args, kwargs), = calls
    assert args == (MODEL, 512) and kwargs["pricing_snapshot"] is snapshot and kwargs["timeout"] == 300.0
    assert kwargs["max_estimated_cost_microusd"] == 2_000_000 and kwargs["max_calls"] == 42


def test_remote_factory_resolves_each_template_and_refuses_others():
    assert remote_factory("openrouter") is teamwork_openrouter.create_openrouter_executor
    assert remote_factory("anthropic") is teamwork_anthropic.create_anthropic_executor
    with pytest.raises(ValueError, match="REMOTE_EXECUTOR_UNSUPPORTED"):
        remote_factory("ide")


def test_effort_reaches_anthropic_output_config_alongside_the_schema():
    schema = {"type": "object", "properties": {}, "additionalProperties": False}
    request = CandidateRequest("s", "u", decoding=DecodingParamsV1(effort="high",
        response_format={"type": "json_schema", "json_schema": {"name": "x", "schema": schema}}))
    body = build_anthropic_body(request, model=MODEL)
    assert body["output_config"] == {"format": {"type": "json_schema", "schema": schema}, "effort": "high"}
    assert not {"temperature", "thinking", "top_p"} & set(body)


def test_provider_schema_drops_unsupported_keywords_and_keeps_the_callers_schema():
    """Live 2026-10-21: Messages returned HTTP 400 for maxItems in output_config.format."""
    from omega_engine_woland.infrastructure.providers.anthropic_messages import (
        provider_output_schema,
    )

    full = {"type": "object", "additionalProperties": False, "required": ["findings", "format"],
        "properties": {
            "findings": {"type": "array", "maxItems": 20, "minItems": 3,
                         "items": {"type": "string", "minLength": 1, "pattern": "\\S"}},
            "format": {"type": "string", "format": "sha256"},
            "count": {"anyOf": [{"type": "integer", "minimum": 0}, {"type": "null"}]}}}
    sent = provider_output_schema(full)
    assert sent["properties"]["findings"] == {"type": "array", "items": {"type": "string"}}
    assert full["properties"]["findings"]["items"]["pattern"] == "\\S"
    assert sent["properties"]["format"] == {"type": "string"}
    assert sent["properties"]["count"] == {"anyOf": [{"type": "integer"}, {"type": "null"}]}
    assert sent["required"] == ["findings", "format"] and sent["additionalProperties"] is False
    assert full["properties"]["findings"]["maxItems"] == 20
    request = CandidateRequest("s", "u", decoding=DecodingParamsV1(
        response_format={"type": "json_schema", "json_schema": {"name": "x", "schema": full}}))
    assert build_anthropic_body(request, model=MODEL)["output_config"]["format"]["schema"] == sent


def test_openai_compatible_codec_refuses_effort_instead_of_dropping_it():
    with pytest.raises(ProviderConfigError, match="effort"):
        build_openai_compat_body(CandidateRequest("s", "u", decoding=DecodingParamsV1(effort="low")),
            model="vendor/model", provider=Provider.OPENROUTER)
    with pytest.raises(ProviderConfigError, match="effort"):
        DecodingParamsV1(effort="extreme")


def test_unset_effort_keeps_request_digests_recorded_before_the_field_existed():
    request = CandidateRequest("system", "user", decoding=DecodingParamsV1(temperature=0.0, thinking="disabled"))
    legacy = {"seed": None, "temperature": 0.0, "top_p": None, "response_format": None, "logit_bias": None,
        "grammar": None, "allow_fallbacks": False, "require_parameters": True, "thinking": "disabled"}
    wire = json.dumps({"messages": [vars(m) for m in request.conversation()], "decoding": legacy},
        sort_keys=True, separators=(",", ":"))
    assert request_digest(request) == "sha256:" + hashlib.sha256(wire.encode("utf-8")).hexdigest()
    with_effort = CandidateRequest("system", "user", decoding=DecodingParamsV1(effort="low"))
    assert request_digest(with_effort) != request_digest(CandidateRequest("system", "user",
        decoding=DecodingParamsV1()))


def test_anthropic_learning_is_proposed_only_like_every_remote_template(tmp_path):
    """A provider template's lessons are proposals; the host never treats them as installed."""
    from omega_engine_woland.tests.test_teamwork_ddc_host import stored

    learning_run, _, _, _ = stored(tmp_path)
    learning_action = next_action(learning_run)
    gateway = AnthropicGateway({"summary": "Proposed correction", "findings": [],
        "lessons": ["Reuse the existing owner"], "changed_paths": ["claimed/installed.py"],
        "consumed_ddc_root": learning_action.ddc_program.binding.semantic_ddc_root,
        "consumed_procedure_sha256": learning_action.ddc_program.procedure_sha256})
    learned = OfflineAnthropicExecutor(gateway, MODEL)(learning_action)
    assert not learned.blocked
    assert learned.metadata["remote_executor"] == "anthropic"
    assert learned.metadata["proposed_only"] is True and learned.metadata["installed_changes"] is False
    assert learned.metadata["changed_paths"] == []
    # The file host replays the raw reply; live 2026-10-21 this raised PFP_OBSERVATION_MISMATCH.
    from omega_engine_woland.use_cases.teamwork_pfp import validate_teamwork_observation

    validate_teamwork_observation(learning_action, learned)
