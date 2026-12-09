"""Shared assertion for OEOS entry points retired with the Python higher-operad kernel.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from anomalon.omega_engine.operations.domain.rop.result import Err, Refusal

OEWAS_LOCUS = "anomalon.omega_engine.os.adapters.oeop."


def assert_runtime_retired(result: object, module: str, *, mentions: str) -> Refusal:
    """The result is Err(Refusal("RUNTIME_RETIRED")) located in `module`."""
    assert isinstance(result, Err), result
    assert result.is_err and not result.is_ok
    refusal = result.unwrap_err()
    assert type(refusal) is Refusal
    assert refusal.code == "RUNTIME_RETIRED"
    assert refusal.locus == OEWAS_LOCUS + module
    assert mentions in refusal.message
    with pytest.raises(ValueError):
        result.unwrap()
    return refusal


KERNEL_SUCCESSOR = "omega_engine/crates_rs/omega_operad_theory"
SOLVER_SUCCESSOR = "omega_engine/crates_rs/omega_solvers"
