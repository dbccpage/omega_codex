"""Native immune turn loop preserves host refusal codes."""
import pytest
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.domain.bounded_contexts.governance.immune.ports import ImmuneKernelRefusal
from omega_engine_pfp.infrastructure.adapters.rust_immune_turn_loop import RustImmuneTurnLoop


class Host:
    def __init__(self, outcome):
        self.outcome = outcome

    def invoke_runtime(self, action, payload):
        return Ok({"schema_version": "v2", "action": action, "authority_effect": None, **self.outcome})


def test_turn_loop_v2_refusal_keeps_the_host_code():
    refusal = {"code": "IMMUNE_TURN_INPUT_INVALID", "message": "bad request", "locus": "pfp_immune_turn_loop", "details": {}}
    with pytest.raises(ImmuneKernelRefusal) as error:
        RustImmuneTurnLoop(Host({"success": False, "result": None, "refusal": refusal})).decide({})
    assert error.value.code == "IMMUNE_TURN_INPUT_INVALID"
    assert str(error.value) == "bad request"


@pytest.mark.parametrize("outcome", [{"success": False}, {"success": False, "refusal": {"code": None, "message": None}}])
def test_turn_loop_failure_without_valid_refusal_is_unavailable(outcome):
    with pytest.raises(ImmuneKernelRefusal) as error:
        RustImmuneTurnLoop(Host(outcome)).decide({})
    assert error.value.code == "IMMUNE_KERNEL_UNAVAILABLE"
    assert "None" not in str(error.value)
