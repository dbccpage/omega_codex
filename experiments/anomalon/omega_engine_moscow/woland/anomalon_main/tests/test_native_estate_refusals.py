"""Malformed transport remains a typed refusal; injected references keep old calls."""
from dataclasses import replace
from fractions import Fraction

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.infrastructure.coda_adapter import CodaEvaluationAdapter
from omega_engine_woland.infrastructure.estates.coda_lggr import CodaPortAdapter, LggrPortAdapter
from omega_engine_woland.tests.test_native_required_estates import binding, carrier


def _reference_adapter():
    from omega_engine_woland.tests.test_coda_native_subprocess import (
        _MockedL1Host,
        _solve_ok,
        _verify_ok,
    )
    return CodaEvaluationAdapter(mode="reference",
        l1_host=_MockedL1Host(_solve_ok(["0"], ["0"], "0"), _verify_ok("0")))


@pytest.mark.parametrize("envelope", [None, [], {"success": True, "result": None},
    {"success": True, "result": []}, {"success": True, "result": {"outcome": None}},
    {"success": True, "result": {"outcome": []}}])
def test_malformed_runtime_shape_is_a_typed_refusal(envelope):
    class Host:
        def invoke_runtime_with_file(self, *args, **kwargs):
            return Ok(envelope)
    result = CodaPortAdapter(host=Host()).evaluate("one", [Fraction(1)], [[Fraction(1)]], [], binding=binding())
    assert result.is_err


def test_integer_flags_are_not_native_boolean_witnesses():
    class Host:
        def invoke_runtime_with_file(self, action, payload, **kwargs):
            return Ok({"success": True, "result": {"refusal": None, "outcome": {
                "schema_version": "woland.lggr_finite_evaluate.v1", "request": payload["request"],
                "local_green": [1, 1], "global_green": True,
                "product": [["1", "0"], ["0", "1"]], "authority_effect": "None"}}})
    assert LggrPortAdapter(host=Host()).evaluate({}, 0, carrier=carrier(), binding=binding()).is_err


def test_injected_historical_reference_port_keeps_positional_contract(tmp_path):
    from omega_engine_woland.infrastructure.lggr_adapter import LggrGluingAdapter
    from omega_engine_woland.runtime import build_woland_swarm
    from omega_engine_woland.use_cases.base_swarm.specializations import RESEARCH_PROFILE_V01
    from omega_engine_woland.use_cases.base_swarm.woland_swarm import OmegaEngineWolandSwarm

    class LegacyCoda:
        def evaluate(self, task, x, d0=None, d1=None, name=None):
            return Ok(_reference_adapter().evaluate(task, x, d0, d1, name))
    class LegacyLggr:
        def evaluate(self, local, global_value, samples=None):
            return Ok(LggrGluingAdapter().evaluate_boundary(local, global_value, samples))
    swarm = build_woland_swarm(OmegaEngineWolandSwarm, specialization=RESEARCH_PROFILE_V01, repo_root=tmp_path)
    swarm.spine = replace(swarm.spine, coda=LegacyCoda(), lggr=LegacyLggr())
    assert swarm.evaluate_coda("reference", [Fraction(0)]).unwrap().phi1 == 0
    assert swarm.evaluate_lggr({"local": 1}, 0).unwrap().gluing_defect_delta == -1


def test_probe_does_not_promote_a_fixture_without_process_capture(tmp_path):
    class UnobservedAdapter:
        mode = "native_required"
        def evaluate(self, *args, **kwargs):
            return _reference_adapter().evaluate("fixture", [Fraction(0)])
    probe = CodaPortAdapter(adapter=UnobservedAdapter()).probe(str(tmp_path))
    assert not probe.connected and probe.effect_digest is None


def test_reference_has_no_retired_python_phi1_heuristic(monkeypatch):
    from omega_engine_woland.domain.coda_refusal import (
        NATIVE_L1_HOST_UNAVAILABLE,
        PYTHON_PHI1_PATH_RETIRED,
        CodaResidualRefusal,
    )
    adapter = CodaEvaluationAdapter(mode="reference")
    monkeypatch.setattr(adapter, "_resolve_host", lambda: (_ for _ in ()).throw(FileNotFoundError("missing oracle")))
    assert not hasattr(adapter, "_solve_l1_dual")
    unavailable = adapter.evaluate("no-oracle", [Fraction(1)], [[Fraction(1)]], [])
    assert isinstance(unavailable, CodaResidualRefusal) and unavailable.reason_code == NATIVE_L1_HOST_UNAVAILABLE
    retired = adapter.evaluate("no-python", [Fraction(1)], force_python=True)
    assert isinstance(retired, CodaResidualRefusal) and retired.reason_code == PYTHON_PHI1_PATH_RETIRED
    port = CodaPortAdapter(adapter=adapter).evaluate("no-oracle", [Fraction(1)], [[Fraction(1)]], [])
    assert port.is_err and port.error.code == unavailable.code
