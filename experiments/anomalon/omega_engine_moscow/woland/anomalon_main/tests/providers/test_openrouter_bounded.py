"""Adversarial checks on enforced wire ceilings and reservation custody."""
from copy import deepcopy
from dataclasses import replace
import json
import pytest
from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import BudgetController, GatewayPolicy, PriceTable
from omega_engine_woland.domain.providers.types import CandidateRequest, DecodingParamsV1, Provider, ProviderError
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers import openrouter_bounded as bounded

SNAPSHOT = {"data": {"id": bounded.MODEL, "endpoints": [{"tag": "openai", "context_length": 128000,
    "max_completion_tokens": 16384, "supported_parameters": ["max_tokens", "response_format"],
    "pricing": {"prompt": "0.00000015", "completion": "0.0000006", "input_cache_read": "0.000000075", "discount": 0}}]}}


def setup(monkeypatch, snapshot=None, budget=25000000, output=16384):
    sends = []
    def post(url, headers, body, timeout):
        sends.append(body)
        return json.dumps({"id": "gen-test", "model": bounded.MODEL,
            "choices": [{"message": {"content": "{}"}}],
            "usage": {"prompt_tokens": 10, "completion_tokens": 2, "cost": 0.000003}}).encode()
    monkeypatch.setattr(bounded, "post_json", post)
    transport = bounded.BoundedOpenRouterTransport(api_key="test", max_tokens=output,
        fetch=lambda url: deepcopy(snapshot if snapshot is not None else SNAPSHOT))
    gateway = OearsLlmGateway(ModelAllowlist.builtin(), GatewayPolicy(PriceTable.builtin(), BudgetController(budget), output), transport)
    request = CandidateRequest(system="inspect", user="text", decoding=DecodingParamsV1(temperature=0, allow_fallbacks=False))
    return gateway, request, sends


def test_reservation_uses_full_context_not_heuristic_and_enforces_wire_caps(monkeypatch):
    gateway, request, sends = setup(monkeypatch)
    result = gateway.complete_result(request, provider=Provider.OPENROUTER, model=bounded.MODEL)
    assert isinstance(result, Ok)
    assert result.value.admitted.receipt.cost_microusd == 160768
    body = sends[0]
    assert body["max_tokens"] == 16384
    assert body["provider"] == dict(allow_fallbacks=False, require_parameters=True, only=["openai"],
                                    order=["openai"], max_price=bounded.PRICE_CAP)
    assert body["plugins"] == body["transforms"] == []
    assert gateway.policy.budget.spent_microusd == 160768
    with pytest.raises(ProviderError, match="ADMISSION"):
        gateway.transport.dispatch(result.value.admitted)
    assert len(sends) == 1


@pytest.mark.parametrize("change", ["context", "output", "price", "fee", "provider", "parameters"])
def test_changed_vendor_contract_refuses_before_send(monkeypatch, change):
    snapshot = deepcopy(SNAPSHOT)
    endpoint = snapshot["data"]["endpoints"][0]
    if change == "context": endpoint["context_length"] = 128001
    if change == "output": endpoint["max_completion_tokens"] = 16383
    if change == "price": endpoint["pricing"]["prompt"] = "0.001"
    if change == "fee": endpoint["pricing"]["web_search"] = "0.01"
    if change == "provider": endpoint["tag"] = "azure"
    if change == "parameters": endpoint["supported_parameters"] = []
    gateway, request, sends = setup(monkeypatch, snapshot=snapshot)
    assert isinstance(gateway.complete_result(request, provider=Provider.OPENROUTER, model=bounded.MODEL), Err)
    assert not sends and gateway.policy.budget.spent_microusd == 0


def test_insufficient_money_and_excess_output_refuse_before_send(monkeypatch):
    for budget, output in ((160767, 16384), (25000000, 100000)):
        gateway, request, sends = setup(monkeypatch, budget=budget, output=output)
        assert isinstance(gateway.complete_result(request, provider=Provider.OPENROUTER, model=bounded.MODEL), Err)
        assert not sends and gateway.policy.budget.spent_microusd == 0


def test_altered_admission_cannot_send(monkeypatch):
    gateway, request, sends = setup(monkeypatch)
    admitted = gateway._service().admit(Provider.OPENROUTER, bounded.MODEL, request)
    with pytest.raises(ProviderError, match="ADMISSION"):
        gateway.transport.dispatch(replace(admitted, max_output_tokens=100000))
    assert not sends
    with pytest.raises(ProviderError, match="ADMISSION"):
        gateway.transport(Provider.OPENROUTER, bounded.MODEL, request)


def test_unknown_outcome_keeps_full_reservation_without_retry(monkeypatch):
    from omega_engine_woland.domain.providers.attempt import TransportFailure
    gateway, request, sends = setup(monkeypatch)
    def fail(*args):
        sends.append("dispatched")
        raise TransportFailure("PROVIDER_TRANSPORT_OUTCOME_UNKNOWN")
    monkeypatch.setattr(bounded, "post_json", fail)
    result = gateway.complete_result(request, provider=Provider.OPENROUTER, model=bounded.MODEL)
    assert isinstance(result, Err) and len(sends) == 1
    assert gateway.policy.budget.spent_microusd == 160768
    assert len(gateway.policy.budget.pending_attempts()) == 1
