"""Explicit adversarial acceptance tests, intentionally not a default unit suite.

Invoke this exact file to obtain real red tests for still-open findings.
There are no xfail markers and no assertions that treat a vulnerability as good.
"""

from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.verification.system_red_team.probes import (
    CASES,
    denied_network,
    persistence_recovery,
)


@pytest.mark.parametrize("case", CASES, ids=lambda case: case.identity)
def test_adversarial_obligation(case, tmp_path):
    root = Path(__file__).resolve().parents[4]
    with denied_network():
        if case.run is persistence_recovery:
            from anomalon.omega_engine.operations.infrastructure.cross_package_adapters import (
                default_native_operation_port,
            )
            observed = case.run(root, tmp_path, native_support=default_native_operation_port())
        else:
            observed = case.run(root, tmp_path)
    if observed["execution_status"] != "EXECUTED":
        raise AssertionError(f"Execution status mismatch: {observed}")
    if observed["positive_control"] != "PASS":
        raise AssertionError(f"Positive control mismatch: {observed}")
    if observed["security_status"] != "PASS":
        raise AssertionError(f"Security status mismatch: {observed}")
    if observed["recovery_status"] != "PASS":
        raise AssertionError(f"Recovery status mismatch: {observed}")
