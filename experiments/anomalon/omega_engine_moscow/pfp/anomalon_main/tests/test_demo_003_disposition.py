"""The retired aggregate cannot borrow success from current finite scenarios."""



from omega_engine_pfp.controllers.pfp_controller import PfpController
from omega_engine_pfp.infrastructure.demos.execution import run, verify


def test_public_demo_003_retains_original_unexecuted_obligations():
    receipt = PfpController().run_demo("demo_003").unwrap()
    assert not receipt.all_passed
    assert receipt.terminal_status == "Refused"
    assert receipt.runner_id == "runner_003_master"
    assert receipt.authority_effect == "None"
    assert [check.name for check in receipt.checks] == [
        "sub_demo_census",
        "mub6_regge_triangulation",
        "cohomology_battery",
    ]
    assert all(not check.passed and check.error_message for check in receipt.checks)
    assert all(check.observed is None for check in receipt.checks)
    assert "DEMO_003_AGGREGATE_RETIRED" in receipt.checks[0].error_message
    assert "ILLUSTRATION_ONLY" in receipt.checks[1].error_message
    assert "SCENARIO_RETIRED" in receipt.checks[2].error_message


def test_explicit_current_finite_scenario_executes_and_replays_without_promoting_aggregate(tmp_path):
    output = tmp_path / "frontier"
    receipt = run("demo_token_frontier", output)
    scenarios = receipt["result"]["result"]["scenarios"]
    assert receipt["result"]["status"] == "CHECKED"
    assert receipt["transport"] == "fixture"
    assert scenarios["scenario_1_digits_mask"]["retained_mass"] == "1/2"
    assert scenarios["scenario_3_zero_retained_mass_refusal"]["status"] == "REFUSED_EXPECTED"
    assert scenarios["scenario_4_packet_trajectory"]["status"] == "ILLUSTRATION_ONLY"
    assert verify(output / "receipt.json")["status"] == "VERIFIED_FIXTURE"
    assert not PfpController().run_demo("demo_003").unwrap().all_passed
