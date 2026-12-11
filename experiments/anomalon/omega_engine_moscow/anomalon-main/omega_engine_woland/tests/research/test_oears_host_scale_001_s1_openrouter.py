"""EPIC-ORT-OEARS-SCALE-001 / sprint_ort_oears_scale_001_s1 — OpenRouter + Flash.

AuthorityEffect: None. No live network. No real API keys in assertions.
"""

from __future__ import annotations

import pytest

from omega_engine_woland.domain.providers.allowlist import (
    ModelAllowlist,
)
from omega_engine_woland.domain.providers.budget import (
    PriceTable,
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
    DEFAULT_OPENROUTER_MODEL,
    OPENROUTER_API_KEY_ENV,
    OPENROUTER_BASE_URL,
    build_openai_compat_headers,
    default_base_url,
    default_model,
    resolve_openai_compat_api_key,
)

FLASH = "deepseek/deepseek-v4-flash"


def _req() -> CandidateRequest:
    return CandidateRequest(system="sys", user="propose residual")


def test_openrouter_base_url_and_default_model():
    assert default_base_url(Provider.OPENROUTER) == OPENROUTER_BASE_URL
    assert default_base_url(Provider.OPENROUTER) == "https://openrouter.ai/api/v1"
    assert default_model(Provider.OPENROUTER) == DEFAULT_OPENROUTER_MODEL
    assert default_model(Provider.OPENROUTER) == FLASH


def test_openrouter_flash_allowlisted_and_priced():
    al = ModelAllowlist.builtin()
    al.check(Provider.OPENROUTER, FLASH)
    with pytest.raises(ModelNotAllowed, match="openrouter:"):
        al.check(Provider.OPENROUTER, "not-a-model")
    table = PriceTable.builtin()
    # 1M input tokens @ 140_000 micro/MTok
    assert table.cost_microusd(FLASH, 1_000_000, 0) == 140_000
    assert table.cost_microusd(FLASH, 0, 1_000_000) == 280_000


def test_openrouter_unpriced_slash_variant_only_if_listed():
    table = PriceTable.builtin()
    with pytest.raises(ModelNotAllowed, match="PRICE_OBSERVATION_MISSING"):
        table.cost_microusd("deepseek/deepseek-v4-pro-not-listed", 10, 10)


def test_gateway_fixture_complete_openrouter_flash():
    gw = OearsLlmGateway.builtin()
    cand, receipt = gw.complete(
        _req(),
        provider=Provider.OPENROUTER,
        model=FLASH,
    )
    assert cand.authority_effect == "None"
    assert cand.claims_global_green is False
    assert cand.provider == "openrouter"
    assert cand.model == FLASH
    assert "FIXTURE" in cand.content or "openrouter" in cand.content.lower()
    assert receipt.cost_microusd > 0
    assert receipt.authority_effect == "None"


def test_gateway_admit_refuses_unallowlisted_openrouter():
    gw = OearsLlmGateway.builtin()
    with pytest.raises(ModelNotAllowed):
        gw.admit(Provider.OPENROUTER, "gpt-4o", _req())


def test_resolve_openrouter_key_empty_refuses(monkeypatch: pytest.MonkeyPatch):
    monkeypatch.delenv(OPENROUTER_API_KEY_ENV, raising=False)
    with pytest.raises(ProviderConfigError, match=OPENROUTER_API_KEY_ENV):
        resolve_openai_compat_api_key(Provider.OPENROUTER)


def test_resolve_openrouter_key_from_env(monkeypatch: pytest.MonkeyPatch):
    monkeypatch.setenv(OPENROUTER_API_KEY_ENV, "sk-or-test-not-real")
    key = resolve_openai_compat_api_key(Provider.OPENROUTER)
    assert key == "sk-or-test-not-real"
    # never assert full key in logs — value only in env for this unit


def test_openrouter_headers_refuse_empty_key():
    with pytest.raises(ProviderConfigError, match="api_key required"):
        build_openai_compat_headers(api_key="", provider=Provider.OPENROUTER)


def test_openrouter_headers_shape():
    h = build_openai_compat_headers(
        api_key="sk-or-test-not-real", provider=Provider.OPENROUTER
    )
    assert h["Authorization"] == "Bearer sk-or-test-not-real"
    assert h["Content-Type"] == "application/json"
    assert "HTTP-Referer" in h
    assert h["X-Title"] == "Omega-Engine-OEARS"


def test_deepseek_optional_allowlist_and_url():
    assert default_base_url(Provider.DEEPSEEK) == "https://api.deepseek.com/v1"
    ModelAllowlist.builtin().check(Provider.DEEPSEEK, "deepseek-v4-flash")
    PriceTable.builtin().cost_microusd("deepseek-v4-flash", 100, 100)


def test_no_secret_constants_in_module_source():
    """Sanity: openai_compat must not embed a live sk-or-v1 key."""
    from pathlib import Path

    src = (
        Path(__file__).resolve().parents[3]
        / "omega_engine_woland"
        / "infrastructure"
        / "providers"
        / "openai_compat.py"
    )
    text = src.read_text(encoding="utf-8")
    assert "sk-or-v1-" not in text
    assert OPENROUTER_API_KEY_ENV in text
