"""Anthropic full-context liability and frozen-tariff refusal checks."""
from datetime import datetime, timezone
from dataclasses import replace
import json
import pytest
from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import BudgetController, GatewayPolicy
from omega_engine_woland.domain.providers.types import CandidateRequest, DecodingParamsV1, Provider, ProviderError
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers import anthropic_bounded as bounded

SNAPSHOT = {"id":bounded.MODEL,"lifecycle":"active","max_input_tokens":200000,"max_tokens":64000}
NOW = datetime.fromisoformat(bounded.TARIFF["verified_at_utc"])


def setup(monkeypatch, *, snapshot=SNAPSHOT, budget=24839232, output=4096, now=NOW, usage=None):
    sends=[]
    def post(url, headers, body, timeout):
        sends.append(body)
        return json.dumps({"id":"msg-test", "model":bounded.MODEL, "type":"message", "role":"assistant",
            "content":[{"type":"text","text":"{}"}], "stop_reason":"end_turn",
            "usage":usage or {"input_tokens":50,"output_tokens":10}}).encode()
    monkeypatch.setattr(bounded,"post_json",post)
    transport=bounded.BoundedAnthropicTransport(api_key="test",fetch=lambda h:dict(snapshot),clock=lambda:now)
    gateway=OearsLlmGateway(ModelAllowlist.builtin(),GatewayPolicy(bounded.prices(),BudgetController(budget),output,
        pricing_clock=lambda:"2026-10-23T15:08:11.000000Z"),transport)
    request=CandidateRequest(system="inspect",user="text",decoding=DecodingParamsV1(temperature=0,allow_fallbacks=False))
    return gateway,request,sends


def test_full_context_reservation_wire_constraints_and_cost_observation(monkeypatch):
    gateway,request,sends=setup(monkeypatch)
    result=gateway.complete_result(request,provider=Provider.ANTHROPIC,model=bounded.MODEL)
    assert isinstance(result,Ok)
    assert result.value.admitted.receipt.cost_microusd==220480
    body=sends[0]
    assert body["max_tokens"]==4096 and body["thinking"]=={"type":"disabled"}
    assert body["service_tier"]=="standard_only" and "tools" not in body and "cache_control" not in body
    observation=gateway.transport.evidence[result.value.admitted.attempt_id]["usage_cost_observation"]
    assert observation["cost_microusd"]==100 and observation["status"]=="USAGE_PRICED_NOT_INVOICE_SETTLED"
    assert gateway.policy.budget.spent_microusd==220480
    with pytest.raises(ProviderError,match="ADMISSION"):
        gateway.transport.dispatch(result.value.admitted)
    assert len(sends)==1


@pytest.mark.parametrize("change",["context","output","identity","retired"])
def test_model_drift_cannot_dispatch(monkeypatch,change):
    snapshot=dict(SNAPSHOT)
    snapshot.update({"context":{"max_input_tokens":1000000},"output":{"max_tokens":128000},
        "identity":{"id":"alias"},"retired":{"lifecycle":"retired"}}[change])
    gateway,request,sends=setup(monkeypatch,snapshot=snapshot)
    assert isinstance(gateway.complete_result(request,provider=Provider.ANTHROPIC,model=bounded.MODEL),Err)
    assert not sends and gateway.policy.budget.spent_microusd==0


@pytest.mark.parametrize("options",[{"budget":220479},{"output":4097},{"now":datetime(2026,10,24,tzinfo=timezone.utc)}])
def test_money_output_and_stale_tariff_refuse_before_send(monkeypatch,options):
    gateway,request,sends=setup(monkeypatch,**options)
    assert isinstance(gateway.complete_result(request,provider=Provider.ANTHROPIC,model=bounded.MODEL),Err)
    assert not sends


def test_altered_admission_refused(monkeypatch):
    gateway,request,sends=setup(monkeypatch)
    admitted=gateway._service().admit(Provider.ANTHROPIC,bounded.MODEL,request)
    with pytest.raises(ProviderError,match="ADMISSION"):
        gateway.transport.dispatch(replace(admitted,max_output_tokens=100000))
    assert not sends


def test_unexpected_cache_charges_retain_raw_and_reservation(monkeypatch):
    gateway,request,sends=setup(monkeypatch,usage={"input_tokens":50,"output_tokens":10,"cache_creation_input_tokens":1})
    result=gateway.complete_result(request,provider=Provider.ANTHROPIC,model=bounded.MODEL)
    assert isinstance(result,Err) and result.error.response_metadata()["raw_reply_base64"]
    assert len(sends)==1 and gateway.policy.budget.spent_microusd==220480
