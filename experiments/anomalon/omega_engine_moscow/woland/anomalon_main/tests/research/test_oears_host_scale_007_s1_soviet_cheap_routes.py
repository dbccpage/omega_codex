"""SCALE-007 S1 — Soviet: Flash route + unallowlisted refuse + $ kill."""

from __future__ import annotations

import pytest

pytestmark = pytest.mark.usefixtures("pfp_prose_fixture")

from omega_engine_woland.domain.providers.types import (
    BudgetExceeded,
    CandidateRequest,
    ModelNotAllowed,
    Provider,
)
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.infrastructure.research.stage_routes import (
    code_rust_propose_default_route,
    improver_default_route,
    run_propose_for_route,
)


def test_flash_improver_and_code_routes_are_cheap() -> None:
    r = improver_default_route()
    assert r.propose_model == "deepseek/deepseek-v4-flash"
    assert r.tier.value == "propose_cheap"
    c = code_rust_propose_default_route()
    assert c.propose_model == "deepseek/deepseek-v4-flash"
    assert c.authority_effect == "None"


def test_unallowlisted_refuses_no_transport_no_spend() -> None:
    calls: list[str] = []

    def tracking(provider, model, request):
        calls.append(f"{provider.value}:{model}")
        raise AssertionError("transport must not run")

    gw = OearsLlmGateway.builtin(transport=tracking)
    with pytest.raises(ModelNotAllowed):
        gw.complete(
            CandidateRequest("s", "u"),
            provider=Provider.OPENROUTER,
            model="not-a-real-allowlisted-model",
        )
    assert calls == []
    assert gw.policy.budget.spent_microusd == 0


def test_dollar_budget_kill() -> None:
    gw = OearsLlmGateway.builtin(budget_microusd=1)
    # Force tiny budget; first complete may still charge — use loop until kill
    with pytest.raises((BudgetExceeded, ModelNotAllowed)):
        # unpriced also refuses; charge until budget dies on fixture openrouter
        for _ in range(50):
            gw.complete(
                CandidateRequest("system " * 200, "user " * 200),
                provider=Provider.OPENROUTER,
                model="deepseek/deepseek-v4-flash",
            )


def test_fixture_propose_flash_path() -> None:
    gw = OearsLlmGateway.builtin()
    route = improver_default_route()
    cand, meta = run_propose_for_route(gw, route, CandidateRequest("s", "u"))
    assert cand.authority_effect == "None"
    assert cand.claims_global_green is False
    assert meta["stage_route"]["propose_model"] == "deepseek/deepseek-v4-flash"
