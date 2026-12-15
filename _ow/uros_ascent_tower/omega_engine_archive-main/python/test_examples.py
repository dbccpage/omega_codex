from omega_epk.examples.activation_density import (
    run_activation_reversal,
)
from omega_epk.examples.hwe_cross_artifact import (
    run_hwe_simulation,
)
from omega_epk.examples.poe_vs_moe import (
    run_poe_moe,
)
from omega_epk.examples.swe_patch import (
    run_swe_simulation,
)
from omega_epk.examples.tau_policy import (
    run_tau_simulation,
)


def test_example_wrappers_call_valid_simulation_apis():
    swe_paths = run_swe_simulation(n=3, seed=7)
    hwe_paths = run_hwe_simulation(n=3, seed=7)
    tau_paths = run_tau_simulation(n=3, seed=7)
    activation_rows = run_activation_reversal(seed=7)
    poe_moe = run_poe_moe(n=10, seed=7)

    assert len(swe_paths) == 3
    assert len(hwe_paths) == 3
    assert len(tau_paths) == 3
    assert len(activation_rows) == 5
    assert poe_moe["source"] == "reference_parameter_simulation"
