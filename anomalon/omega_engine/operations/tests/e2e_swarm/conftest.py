"""Compose the real native provider budget port for swarm integration tests."""

import pytest

from anomalon.omega_engine.pfp.ffi import get_default_host
from omega_engine_woland.domain.providers import ports
from omega_engine_woland.infrastructure.providers.rust_budget import RustBudgetRuntime


@pytest.fixture(autouse=True)
def native_provider_budget(monkeypatch):
    monkeypatch.setattr(ports, "_runtime", RustBudgetRuntime(get_default_host()))
