"""Offline URL ownership controls; preserve deployed endpoint and query bytes."""

from __future__ import annotations

import importlib.util
import socket
import sys
import urllib.request
from copy import deepcopy
from pathlib import Path

import pytest

from omega_engine_woland.domain.providers.types import CandidateRequest, DecodingParamsV1, Provider
from omega_engine_woland.infrastructure.providers import openai_compat, openrouter_bounded


@pytest.fixture(autouse=True)
def no_network(monkeypatch):
    def refuse(*args, **kwargs):
        raise AssertionError("network forbidden in URL ownership test")

    monkeypatch.setattr(urllib.request, "urlopen", refuse)
    monkeypatch.setattr(socket.socket, "connect", refuse)


@pytest.mark.parametrize(
    "override", [False, True], ids=["deployed-bytes", "canonical-owner-change"]
)
def test_bounded_urls_follow_owner_without_changing_wire_contract(monkeypatch, override):
    expected_base = "https://open" + "router.ai/api/v1"
    if override:
        expected_base = "https://unit.invalid/v1"
        monkeypatch.setattr(openai_compat, "OPENROUTER_BASE_URL", expected_base)
    name = "omega_engine_woland.infrastructure.providers._bounded_url_owner_probe"
    spec = importlib.util.spec_from_file_location(name, Path(openrouter_bounded.__file__))
    module = importlib.util.module_from_spec(spec)
    missing_module = object()
    previous_module = sys.modules.get(name, missing_module)
    sys.modules[name] = module
    try:
        spec.loader.exec_module(module)
        captured = []
        snapshot = {
            "data": {
                "id": module.MODEL,
                "endpoints": [
                    {
                        "tag": "openai",
                        "context_length": 128000,
                        "max_completion_tokens": 16384,
                        "supported_parameters": ["max_tokens", "response_format"],
                        "pricing": {"prompt": "0.00000015", "completion": "0.0000006"},
                    }
                ],
            }
        }

        def fetch(url, headers=None):
            captured.append((url, headers))
            return deepcopy(snapshot)

        transport = module.BoundedOpenRouterTransport(
            api_key="synthetic-test-key", max_tokens=17, fetch=fetch
        )
        request = CandidateRequest(
            system="inspect",
            user="text",
            decoding=DecodingParamsV1(temperature=0, allow_fallbacks=False),
        )
        assert (
            transport.maximum_liability(Provider.OPENROUTER, module.MODEL, request, 17, None) == 128034
        )
        assert captured == [(expected_base + "/models/openai/gpt-4o-mini/endpoints", None)]
        assert module.ENDPOINT_URL == captured[0][0]
        assert transport.generation_receipt("gen a/+?") == snapshot
        assert captured[1][0] == expected_base + "/generation?id=gen+a%2F%2B%3F"
        assert captured[1][1]["Authorization"] == "Bearer synthetic-test-key"
    finally:
        if previous_module is missing_module:
            if name in sys.modules:
                del sys.modules[name]
        else:
            sys.modules[name] = previous_module
