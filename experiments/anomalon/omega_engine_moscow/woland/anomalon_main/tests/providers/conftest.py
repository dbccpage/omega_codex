"""Explicit native dependencies for independently selected provider test files."""

import pytest

from omega_engine_pfp.ffi import get_default_host
from omega_engine_woland.domain.providers import ports
from omega_engine_woland.infrastructure.providers.rust_budget import RustBudgetRuntime


@pytest.fixture
def native_budget_runtime(monkeypatch):
    monkeypatch.setattr(ports, "_runtime", RustBudgetRuntime(get_default_host()))
