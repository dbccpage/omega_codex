"""Tests for NVIDIA provider integration in OEARS host.

AuthorityEffect: None.
"""

import pytest

from omega_engine_woland.domain.providers.allowlist import (
    ModelAllowlist,
)
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    ModelNotAllowed,
    Provider,
    ProviderConfigError,
)
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.infrastructure.providers.openai_compat import (
    DEFAULT_NVIDIA_MODEL,
    NVIDIA_API_KEY_ENV,
    NVIDIA_BASE_URL,
    default_base_url,
    default_model,
    resolve_openai_compat_api_key,
)


def test_nvidia_provider_defaults():
    assert default_base_url(Provider.NVIDIA) == NVIDIA_BASE_URL
    assert default_base_url(Provider.NVIDIA) == "https://integrate.api.nvidia.com/v1"
    assert default_model(Provider.NVIDIA) == DEFAULT_NVIDIA_MODEL
    assert default_model(Provider.NVIDIA) == "meta/llama-3.3-70b-instruct"


def test_nvidia_allowlist():
    al = ModelAllowlist.builtin()
    al.check(Provider.NVIDIA, "meta/llama-3.3-70b-instruct")
    al.check(Provider.NVIDIA, "nvidia/llama-3.1-nemotron-70b-instruct")
    al.check(Provider.NVIDIA, "deepseek-ai/deepseek-r1")
    with pytest.raises(ModelNotAllowed):
        al.check(Provider.NVIDIA, "unauthorized-nvidia-model")


def test_nvidia_key_resolution(monkeypatch):
    monkeypatch.setenv(NVIDIA_API_KEY_ENV, "nvapi-test-key-12345")
    key = resolve_openai_compat_api_key(Provider.NVIDIA)
    assert key == "nvapi-test-key-12345"

    monkeypatch.delenv(NVIDIA_API_KEY_ENV, raising=False)
    with pytest.raises(ProviderConfigError) as exc_info:
        resolve_openai_compat_api_key(Provider.NVIDIA)
    assert "NVIDIA_API_KEY required" in str(exc_info.value)


def test_nvidia_gateway_fixture_completion():
    gw = OearsLlmGateway.builtin()
    req = CandidateRequest(system="You are an AI research assistant.", user="Ping")
    cand, receipt = gw.complete(req, provider=Provider.NVIDIA)
    assert cand.provider == Provider.NVIDIA.value
    assert cand.model == DEFAULT_NVIDIA_MODEL
    assert receipt.cost_microusd == 0  # free API tier
