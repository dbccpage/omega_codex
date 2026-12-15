import os
import json
import pytest
from omega_pipelines.symbol_game_solve_pipeline import solve
from omega_pipelines.symbol_game_orchestrator import SymbolGameOrchestrator


class MockGateway:
    def __init__(self, responses):
        self.responses = responses
        self.calls = []
        self.provider = "mock_gateway"

    def ask(self, system_prompt, user_prompt):
        self.calls.append((system_prompt, user_prompt))
        idx = min(len(self.calls) - 1, len(self.responses) - 1)
        content = self.responses[idx]

        class MockResponse:
            def __init__(self, content):
                self.content = content
                self.model = "mock-model"
                self.reasoning = "mock reasoning"
                self.input_tokens = 10
                self.output_tokens = 15

        return MockResponse(content)


def test_solve_proofer_creates_run_log_and_density_matrices():
    gw = MockGateway(["Normal proof response that does not require a lift."])

    res = solve(
        prompt="Group G has identity element e. Prove that e is unique.",
        problem="Group identity uniqueness.",
        gateway=gw,
        max_iterations=2,
    )

    run_id = res.certificate["run_id"]
    here = os.path.dirname(os.path.abspath(__file__))
    log_path = os.path.abspath(
        os.path.join(
            here, "..", ".intelligence", "solve_engine_dags", f"run_{run_id}.jsonl"
        )
    )
    assert os.path.exists(log_path), f"Log path {log_path} does not exist"

    with open(log_path, "r", encoding="utf-8") as f:
        lines = [json.loads(line) for line in f if line.strip()]

    assert len(lines) > 0

    density_28_found = False
    density_364_found = False

    for entry in lines:
        if "quantum_density_28" in entry:
            density_28_found = True
            dm = entry["quantum_density_28"]
            assert dm["dim"] == 28
            for e in dm["before"]["eigenvalues"]:
                assert e > 1e-9
            for e in dm["after_dephasing"]["eigenvalues"]:
                assert e > 1e-9

        if "quantum_density_364" in entry:
            density_364_found = True
            dm = entry["quantum_density_364"]
            assert dm["dim"] == 364
            for e in dm["before"]["eigenvalues"]:
                assert e > 1e-9
            for e in dm["after_dephasing"]["eigenvalues"]:
                assert e > 1e-9

    assert density_28_found
    assert density_364_found


def test_solve_proofer_reprompt_lift_loop():
    gw = MockGateway(
        [
            "Obstructed: LIFT_REQUIRED in representation. But it is not unique, however it is unique on the other hand.",
            "Representation lift completed successfully. Identity is unique.",
        ]
    )

    res = solve(
        prompt="Prove group identity is unique.",
        problem="Group identity uniqueness with obstruction.",
        gateway=gw,
        max_iterations=3,
    )

    assert res.iterations == 2
    assert len(gw.calls) == 2
    first_system_prompt, first_user_prompt = gw.calls[0]
    second_system_prompt, second_user_prompt = gw.calls[1]

    assert "Representation Lift" in second_user_prompt
    assert (
        "Please raise your reasoning to a higher algebraic representation"
        in second_user_prompt
    )
    assert res.solved is True


@pytest.mark.parametrize("mode", ["candidate_ideas", "operator"])
def test_staged_orchestrator_modes_log_density_and_filter_zeros(mode):
    orch = SymbolGameOrchestrator(
        mode=mode, seed="Prove uniqueness of identity in a group.", provider="mock"
    )
    res = orch.execute()

    assert res["status"] == "success"
    assert os.path.exists(orch.jsonl_path)

    with open(orch.jsonl_path, "r", encoding="utf-8") as f:
        lines = [json.loads(line) for line in f if line.strip()]

    assert len(lines) >= 8

    density_28_found = False
    density_364_found = False

    for entry in lines:
        if "quantum_density_28" in entry:
            density_28_found = True
            dm = entry["quantum_density_28"]
            assert dm["dim"] == 28
            for e in dm["before"]["eigenvalues"]:
                assert e > 1e-9
            for e in dm["after_dephasing"]["eigenvalues"]:
                assert e > 1e-9

        if "quantum_density_364" in entry:
            density_364_found = True
            dm = entry["quantum_density_364"]
            assert dm["dim"] == 364
            for e in dm["before"]["eigenvalues"]:
                assert e > 1e-9
            for e in dm["after_dephasing"]["eigenvalues"]:
                assert e > 1e-9

    assert density_28_found
    assert density_364_found
