import math

import pytest

from omega_epk.simulation import (
    LCG,
    UINT32_MOD,
    base_capability,
    coupling_defect,
    generate_synthetic_paths,
    simulate_poe_moe_paths,
    simulate_swe_paths,
)


def _path_signature(paths):
    return [
        (
            path.first.eval_pass,
            path.second.eval_pass,
            path.global_eval_pass,
            path.first.cost,
            path.second.cost,
        )
        for path in paths
    ]


def test_lcg_rejects_bool_seed():
    with pytest.raises(ValueError, match="seed must be an integer"):
        LCG(True)  # type: ignore[arg-type]


def test_lcg_normalizes_negative_seed_deterministically():
    left = LCG(-1)
    right = LCG(UINT32_MOD - 1)
    assert left.next_float() == right.next_float()
    assert left.next_float() == right.next_float()


@pytest.mark.parametrize(
    "a,b,error",
    [
        (math.nan, 1.0, "finite"),
        (1.0, math.inf, "finite"),
        (True, 1.0, "boolean"),
        (2.0, 1.0, "upper bound"),
    ],
)
def test_lcg_uniform_rejects_invalid_bounds(a, b, error):
    lcg = LCG(7)
    with pytest.raises(ValueError, match=error):
        lcg.uniform(a, b)  # type: ignore[arg-type]


def test_generate_synthetic_paths_rejects_bool_n_and_seed():
    kwargs = {
        "n": 10,
        "p_first": 0.9,
        "p_second": 0.9,
        "p_conflict": 0.1,
        "p_rescue": 0.0,
        "seed": 7,
        "example_type": "swe",
    }

    with pytest.raises(ValueError, match="n must be an integer"):
        generate_synthetic_paths(**{**kwargs, "n": True})  # type: ignore[arg-type]

    with pytest.raises(ValueError, match="seed must be an integer"):
        generate_synthetic_paths(**{**kwargs, "seed": True})  # type: ignore[arg-type]


def test_generate_synthetic_paths_rejects_bad_n_and_type():
    kwargs = {
        "n": 1,
        "p_first": 0.9,
        "p_second": 0.9,
        "p_conflict": 0.1,
        "p_rescue": 0.0,
        "seed": 7,
        "example_type": "swe",
    }

    with pytest.raises(ValueError, match="n must be positive"):
        generate_synthetic_paths(**{**kwargs, "n": 0})

    with pytest.raises(ValueError, match="unknown example_type"):
        generate_synthetic_paths(**{**kwargs, "example_type": "bench"})


@pytest.mark.parametrize("value", [math.nan, math.inf, True, -0.1, 1.1])
def test_generate_synthetic_paths_rejects_invalid_probability(value):
    with pytest.raises(ValueError):
        generate_synthetic_paths(
            n=1,
            p_first=value,
            p_second=0.9,
            p_conflict=0.1,
            p_rescue=0.0,
            seed=7,
            example_type="swe",
        )


def test_simulate_swe_paths_determinism():
    assert _path_signature(simulate_swe_paths(20, 7)) == _path_signature(
        simulate_swe_paths(20, 7)
    )
    assert _path_signature(simulate_swe_paths(20, 7)) != _path_signature(
        simulate_swe_paths(20, 8)
    )


def test_generated_paths_include_synthetic_evidence_metadata():
    paths = simulate_swe_paths(3, 7)
    for path in paths:
        assert path.metadata["evidence_class"] == "SyntheticSimulation"
        assert path.metadata["source"] == "synthetic_parameter_simulation"
        assert path.metadata["example_type"] == "swe"
        assert path.first.metadata["evidence_class"] == "SyntheticSimulation"
        assert path.second.metadata["evidence_class"] == "SyntheticSimulation"


def test_segment_and_composed_metadata_are_not_shared_dict_objects():
    path = simulate_swe_paths(1, 7)[0]
    assert path.first.metadata is not path.second.metadata
    assert path.first.metadata is not path.metadata
    assert path.second.metadata is not path.metadata


@pytest.mark.parametrize("alpha", [-0.1, 1.1, math.nan, math.inf, True])
def test_activation_models_reject_invalid_alpha(alpha):
    with pytest.raises(ValueError, match="alpha"):
        base_capability(alpha)  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="alpha"):
        coupling_defect(alpha)  # type: ignore[arg-type]


def test_simulate_poe_moe_rejects_bool_n_and_bad_n():
    with pytest.raises(ValueError, match="n must be an integer"):
        simulate_poe_moe_paths(True, 7)  # type: ignore[arg-type]

    with pytest.raises(ValueError, match="seed must be an integer"):
        simulate_poe_moe_paths(10, True)  # type: ignore[arg-type]

    with pytest.raises(ValueError, match="n must be positive"):
        simulate_poe_moe_paths(0, 7)


def test_simulate_poe_moe_deterministic_and_labeled():
    assert simulate_poe_moe_paths(100, 7) == simulate_poe_moe_paths(100, 7)
    result = simulate_poe_moe_paths(100, 7)

    assert result["n"] == 100
    assert result["source"] == "reference_parameter_simulation"
    assert result["evidence_class"] == "SyntheticSimulation"
    assert "moe_counts" in result
    assert "poe_counts" in result


def test_poe_moe_rates_sum_to_one_with_rounding_tolerance():
    result = simulate_poe_moe_paths(1000, 7)

    for key in ("moe", "poe"):
        total = (
            result[key]["success_rate"]
            + result[key]["hallucination_rate"]
            + result[key]["refusal_rate"]
        )
        assert total == pytest.approx(1.0, abs=0.001)


def test_poe_moe_counts_partition_exactly():
    result = simulate_poe_moe_paths(1000, 7)
    n = result["n"]

    moe_total = (
        result["moe_counts"]["success"]
        + result["moe_counts"]["hallucination"]
        + result["moe_counts"]["refusal"]
    )
    poe_total = (
        result["poe_counts"]["success"]
        + result["poe_counts"]["hallucination"]
        + result["poe_counts"]["refusal"]
    )
    assert moe_total == n
    assert poe_total == n


def test_poe_moe_rates_correspond_to_counts_after_rounding():
    result = simulate_poe_moe_paths(1000, 7)
    n = result["n"]
    for arch in ("moe", "poe"):
        counts = result[f"{arch}_counts"]
        rates = result[arch]
        assert rates["success_rate"] == round(counts["success"] / n, 4)
        assert rates["hallucination_rate"] == round(counts["hallucination"] / n, 4)
        assert rates["refusal_rate"] == round(counts["refusal"] / n, 4)
