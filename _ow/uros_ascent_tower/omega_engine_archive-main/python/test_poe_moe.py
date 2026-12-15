from omega_epk.simulation import (
    simulate_poe_moe_paths,
)


def test_poe_moe_tradeoffs():
    results = simulate_poe_moe_paths(n=1000, seed=7)

    assert results["source"] == "reference_parameter_simulation"
    assert results["evidence_class"] == "SyntheticSimulation"

    moe = results["moe"]
    poe = results["poe"]

    # Required Prediction Test from spec:
    # FalseSuccessRate_PoE < FalseSuccessRate_MoE (hallucination_rate)
    # and
    # FalseRefusalRate_PoE > FalseRefusalRate_MoE (refusal_rate)
    assert poe["hallucination_rate"] < moe["hallucination_rate"]
    assert poe["refusal_rate"] > moe["refusal_rate"]
