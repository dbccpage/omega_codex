"""Closed, effective-dated provider pricing contracts. AuthorityEffect: None."""

from __future__ import annotations

import pytest

from omega_engine_woland.domain.providers.budget import (
    BudgetController,
    GatewayPolicy,
    ModelPricingObservationV1,
    PriceTable,
    PricingObservationUnavailable,
    pricing_observation,
)
from omega_engine_woland.domain.providers.types import CandidateRequest

EFFECTIVE = "2026-01-01T00:00:00.000000Z"
OBSERVED = "2026-01-02T00:00:00.000000Z"
STALE = "2026-02-01T00:00:00.000000Z"
pytestmark = pytest.mark.usefixtures("native_budget_runtime")


def _observation(*, input_price: int = 1_000_000) -> ModelPricingObservationV1:
    return pricing_observation(
        "deployment-a",
        input_price,
        2_000_000,
        source="signed-price-sheet:v1",
        effective_from_utc=EFFECTIVE,
        observed_at_utc=OBSERVED,
        stale_after_utc=STALE,
    )


def test_observation_is_closed_dated_and_digest_stable() -> None:
    first = _observation()
    second = _observation()
    assert first == second
    assert first.observation_digest == second.observation_digest
    assert first.to_canonical()["authority_effect"] == "None"
    with pytest.raises(ValueError, match="effective <= observed < stale"):
        pricing_observation(
            "deployment-a",
            1,
            1,
            effective_from_utc=STALE,
            observed_at_utc=OBSERVED,
            stale_after_utc=STALE,
        )


@pytest.mark.parametrize(
    ("at_utc", "code"),
    [
        ("2025-12-31T23:59:59.999999Z", "PRICE_OBSERVATION_NOT_EFFECTIVE"),
        ("2026-01-01T12:00:00.000000Z", "PRICE_OBSERVATION_NOT_OBSERVED"),
        (STALE, "PRICE_OBSERVATION_STALE"),
    ],
)
def test_unusable_observation_is_unknown_not_zero(at_utc: str, code: str) -> None:
    table = PriceTable.empty().with_observation(_observation())
    with pytest.raises(PricingObservationUnavailable) as exc_info:
        table.cost_microusd("deployment-a", 0, 0, at_utc=at_utc)
    assert exc_info.value.code == code


def test_gateway_receipt_binds_exact_observation() -> None:
    observation = _observation()
    policy = GatewayPolicy(
        PriceTable.empty().with_observation(observation),
        BudgetController(10_000_000),
        max_output_tokens=2,
        pricing_clock=lambda: OBSERVED,
    )
    receipt = policy.charge_request("deployment-a", CandidateRequest("a", "b"))
    assert receipt.pricing_observation_digest == observation.observation_digest
    assert receipt.pricing_effective_from_utc == EFFECTIVE
    assert receipt.pricing_observed_at_utc == OBSERVED
    assert receipt.pricing_stale_after_utc == STALE


def test_latest_effective_observation_wins_without_future_leakage() -> None:
    first = _observation(input_price=1_000_000)
    second = pricing_observation(
        "deployment-a",
        3_000_000,
        2_000_000,
        source="signed-price-sheet:v2",
        effective_from_utc="2026-01-05T00:00:00.000000Z",
        observed_at_utc="2026-01-16T00:00:00.000000Z",
        stale_after_utc="2026-03-01T00:00:00.000000Z",
    )
    table = PriceTable.empty().with_observation(second).with_observation(first)
    assert (
        table.observation_at("deployment-a", at_utc="2026-01-10T00:00:00.000000Z")
        == first
    )
    assert (
        table.observation_at("deployment-a", at_utc="2026-01-20T00:00:00.000000Z")
        == second
    )
