"""Shared fixtures for the enc_query test suite."""

import pytest


@pytest.fixture
def tmp_sweep_env(tmp_path, monkeypatch):
    """Redirect the sweep-index dir to an empty temp dir.

    Forces select() to normalize on the fly (no committed sweep.json) and keeps
    update() writes out of the real encyclopedia tree.
    """
    sweep = tmp_path / "sweep"
    sweep.mkdir()
    monkeypatch.setenv("ANOMALON_SWEEP_DIR", str(sweep))
    return sweep
