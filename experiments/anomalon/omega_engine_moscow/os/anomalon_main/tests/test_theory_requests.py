"""Exact-wire builders and input binding for the theory runtime actions.

The live round trip skips when the native host is not built, like the rest of
the seam suite; everything else runs without it.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_operating_system.adapters.rust_host.ffi import (
    RUNTIME_OUTCOME_SCHEMA,
    RustSymbolGameHost,
    functional_input_digest,
    locate_host_binary,
)
from omega_engine_operating_system.adapters.rust_host.theory_requests import (
    exact_wire,
    functional_evaluate_payload,
    functional_verify_payload,
)

# K0: four vertices, edges (0,1) (1,2) (2,3) (3,0) (0,2), one face 0-1-2.
K0_D0 = [[-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1], [1, 0, 0, -1], [-1, 0, 1, 0]]
K0_D1 = [[1, 1, 0, 0, -1]]
SURVIVOR = [0, 0, 1, 1, 0]
# Pinned on both sides of the boundary: omega_symbol_game/tests/invoke_contract.rs
# recomputes the same vector from the same framing.
SURVIVOR_DIGEST = "41e19d465ffca9dd0195682314ffba74f7abf11ad9c832c358fad96b8b4fa8b4"


def _survivor_payload() -> dict[str, Any]:
    built = functional_evaluate_payload(K0_D0, K0_D1, SURVIVOR)
    assert isinstance(built, Ok)
    return built.value


def test_exact_wire_is_the_hosts_canonical_spelling() -> None:
    assert exact_wire(3) == "3"
    assert exact_wire(Fraction(6, 4)) == "3/2"
    assert exact_wire(Fraction(-4, 2)) == "-2"
    assert exact_wire("-3/2") == "-3/2"


@pytest.mark.parametrize("value", [0.5, True, "1/1", "2/4", "0.5", "1/0", "", "+1", None])
def test_exact_wire_refuses_everything_else(value: Any) -> None:
    with pytest.raises((TypeError, ValueError)):
        exact_wire(value)


def test_a_float_anywhere_refuses_the_request_before_it_exists() -> None:
    for d0, residual in ((K0_D0, [0, 0, 1, 1, 0.0]), ([[0.5]], [0])):
        built = functional_evaluate_payload(d0, K0_D1, residual)
        assert isinstance(built, Err)
        assert built.error.code == "THEORY_REQUEST_NOT_EXACT"


def test_the_input_digest_is_the_pinned_cross_language_vector() -> None:
    assert functional_input_digest(_survivor_payload()) == SURVIVOR_DIGEST


class _ScriptedHost(RustSymbolGameHost):
    """The seam's own checks, fed a scripted native answer instead of a process."""

    def __init__(self, result: Any, *, success: bool = True) -> None:
        super().__init__(binary=Path("unused"))
        self._outcome = {
            "schema_version": RUNTIME_OUTCOME_SCHEMA,
            "action": "functional_evaluate",
            "success": success,
            "result": result if success else None,
            "error": None if success else "CHAIN_LAW_VIOLATED: scripted",
            "authority_effect": "None",
        }

    def _run(self, args, stdin_bytes):  # noqa: ANN001, ANN202 - test double
        return Ok(dict(self._outcome))


def test_an_answer_bound_to_another_request_is_refused() -> None:
    host = _ScriptedHost({"input_digest": "0" * 64, "phi1": "2"})
    outcome = host.invoke_runtime("functional_evaluate", _survivor_payload())
    assert isinstance(outcome, Err)
    assert outcome.error.code == "HOST_INPUT_BINDING_MISMATCH"


def test_an_answer_bound_to_this_request_passes_the_seam() -> None:
    host = _ScriptedHost({"input_digest": SURVIVOR_DIGEST, "phi1": "2"})
    assert isinstance(host.invoke_runtime("functional_evaluate", _survivor_payload()), Ok)


def test_a_native_refusal_is_kept_as_a_verdict_not_a_binding_failure() -> None:
    host = _ScriptedHost(None, success=False)
    outcome = host.invoke_runtime("functional_evaluate", _survivor_payload())
    assert isinstance(outcome, Ok)
    assert outcome.value["success"] is False


def _binary_or_skip() -> Path:
    located = locate_host_binary()
    if located.is_err:
        pytest.skip(f"native host not built: {located.error.code}")
    return located.value.binary


def test_live_round_trip_evaluates_and_verifies_through_the_seam() -> None:
    host = RustSymbolGameHost(binary=_binary_or_skip())
    payload = _survivor_payload()
    evaluated = host.invoke_runtime("functional_evaluate", payload)
    assert isinstance(evaluated, Ok), evaluated
    receipt = evaluated.value["result"]
    assert (receipt["phi1"], receipt["gamma2"]) == ("2", "0")
    assert receipt["diagnostic_class"] == "ClosedResidual"
    assert receipt["input_digest"] == SURVIVOR_DIGEST

    verify = functional_verify_payload(payload, receipt)
    assert isinstance(verify, Ok)
    verdict = host.invoke_runtime("functional_verify", verify.value)
    assert isinstance(verdict, Ok), verdict
    assert verdict.value["result"]["accepted"] is True
