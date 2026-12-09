"""Focused compatibility replay of the OEOS HTTP red-team cases."""

from __future__ import annotations

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.verification.system_red_team.probes import (
    denied_network,
    duplicate_json,
    http_bounds,
    sbe_allocation,
    unauthenticated_live_mode,
)


@pytest.mark.parametrize(
    "probe",
    [sbe_allocation, unauthenticated_live_mode, http_bounds, duplicate_json],
)
def test_oeos_http_probe_remains_secure_positive_and_recoverable(
    probe, tmp_path: Path
) -> None:
    with denied_network():
        receipt = probe(Path.cwd(), tmp_path)
    assert receipt["execution_status"] == "EXECUTED"
    assert receipt["security_status"] == "PASS"
    assert receipt["positive_control"] == "PASS"
    assert receipt["recovery_status"] == "PASS"
