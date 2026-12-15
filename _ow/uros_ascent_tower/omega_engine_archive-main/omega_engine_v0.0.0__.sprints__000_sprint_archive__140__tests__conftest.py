"""Shared fixtures for invariant kernel tests."""
from __future__ import annotations

from typing import Any, Dict

import pytest

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.kleisli_router import (
    RouterMonad,
    RouterState,
)


@pytest.fixture()
def ledger() -> GenesisLedger:
    """A fully populated, sealed genesis ledger."""
    return bootstrap_genesis()


@pytest.fixture()
def empty_ledger() -> GenesisLedger:
    """An empty, unsealed ledger for mutation tests."""
    return GenesisLedger(epoch="test-epoch")


@pytest.fixture()
def default_state() -> RouterState:
    """A default RouterState with reasonable defaults."""
    return RouterState(
        context=RouterState.freeze_context({}),
        fuel=10,
        log_budget=1000,
    )


# -- Arrow fixtures --------------------------------------------------------

def _monkey_arrow_ok(req: Any) -> RouterMonad[Dict[str, Any]]:
    """A Monkey arrow producing 3 local patches with valid lambda_ids."""
    patches = [
        {"type": "edit", "scope": "local", "lambda_id": n}
        for n in (10, 11, 12)
    ]
    st = RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )
    return RouterMonad.pure({"patches": patches}, st)


def _jester_arrow_ok(req: Any) -> RouterMonad[Dict[str, Any]]:
    """A Jester arrow producing a valid pruned output."""
    obj = {"report": {"summary": "ok"}, "tags": ["branch", "attack"]}
    st = RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )
    return RouterMonad.pure(obj, st)


def _sentinel_arrow_ok(req: Any) -> RouterMonad[Dict[str, Any]]:
    """A Sentinel arrow producing clean code."""
    code = "PI = 3.14\nMAX_N = 100\n"
    st = RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )
    return RouterMonad.pure({"code": code}, st)


def _are_arrow_ok(req: Any) -> RouterMonad[Dict[str, Any]]:
    """An ARE arrow producing valid proposals."""
    proposal = {"specimen_count": 3, "evidence": ["obs_1", "obs_2"]}
    st = RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )
    return RouterMonad.pure(proposal, st)


@pytest.fixture()
def monkey_arrow():
    return _monkey_arrow_ok


@pytest.fixture()
def jester_arrow():
    return _jester_arrow_ok


@pytest.fixture()
def sentinel_arrow():
    return _sentinel_arrow_ok


@pytest.fixture()
def are_arrow():
    return _are_arrow_ok
