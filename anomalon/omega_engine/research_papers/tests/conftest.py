"""Pytest fixtures with Windows basetemp isolation."""

from __future__ import annotations

import tempfile
from pathlib import Path

import pytest

# Composition root for the tests: importing it registers the native paper-rules adapter.
import anomalon.omega_engine.research_papers.infrastructure.rules  # noqa: F401


@pytest.fixture
def isolated_temp_dir() -> Path:
    """Provides a safe isolated temporary directory for test artifacts."""
    with tempfile.TemporaryDirectory(prefix="oe_papers_test_") as tmp:
        yield Path(tmp)

