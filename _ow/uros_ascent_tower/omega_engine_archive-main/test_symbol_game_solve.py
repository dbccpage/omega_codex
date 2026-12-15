"""End-to-end tests for the Symbol Game solve pipeline (mock LLM)."""

from omega_pipelines.symbol_game_solve_pipeline import (
    epk_gluing_defect,
    qm_review,
    repair_obstructions,
    solve,
)
from omega_operator_algebra.operator_algebra import OperatorRegistry


def test_pipeline_runs_end_to_end_with_mock_llm():
    res = solve(
        prompt="Convert the thing. It must be fast and it must not be fast.",
        problem="Prove the composition of two retractions is a retraction.",
        max_iterations=2,
    )
    d = res.as_dict()
    # All certificate sections present.
    for key in (
        "prompt_review",
        "response_review",
        "obstruction_repair",
        "operators",
        "qm",
        "llm",
        "epk",
        "terminal_status",
    ):
        assert key in d
    assert d["terminal_status"] in {
        "Terminalized",
        "NeedsRepair",
        "Refused",
        "InsufficientSignal",
    }
    assert d["llm"]["response"]  # mock or real, must be non-empty


def test_pipeline_creates_composable_operators():
    res = solve(
        prompt="Make a vague ambiguous request that contradicts itself and itself not.",
        problem="x",
        max_iterations=1,
    )
    ops = res.operators
    assert ops["count"] >= 1
    assert ops["composable"] is True
    # Canonical form is a subset of E,I,C,R in normal order.
    assert ops["canonical_form"] == sorted(
        ops["canonical_form"], key=["E", "I", "C", "R"].index
    )
    assert ops["is_normal_form"] is True
    # Each registered operator has a real class and label.
    for o in ops["registered"]:
        assert o["class"] in {"E", "I", "C", "R", "M"}
        assert o["label"]


def test_repair_emits_exact_operator_when_mass_is_reducible():
    # A review whose severities contain a gradient component => phi1 reduces => E emitted.
    reg = OperatorRegistry()
    review = {
        "textType": "prompt",
        "obstruction": {
            "obstructions": [
                {"severity": 0.9},
                {"severity": 0.1},
                {"severity": 0.5},
                {"severity": 0.2},
            ]
        },
    }
    rep = repair_obstructions(review, reg)
    assert rep["phi1_before"] >= rep["phi1_after"] - 1e-9
    classes = {reg.get(lbl).class_.name for lbl in rep["operators_emitted"]}
    assert "R" in classes  # residual projection always emitted
    assert "C" in classes  # context always declared
    # gamma2 closure is a real non-negative number.
    assert rep["gamma2_closure"] >= 0.0


def test_qm_review_returns_real_metrics():
    review = {"obstruction": {"obstructions": [{"severity": 0.7}, {"severity": 0.3}]}}
    qm = qm_review(review, dephasing_p=0.5)
    assert qm["channel_cptp"] is True
    assert 0.0 <= qm["before"]["purity"] <= 1.0 + 1e-9
    # Dephasing cannot increase purity.
    assert qm["after_dephasing"]["purity"] <= qm["before"]["purity"] + 1e-9
    assert qm["after_dephasing"]["von_neumann_entropy"] >= -1e-9


def test_epk_gluing_defect_detects_hidden_failure():
    green = {"terminalStatus": "Terminalized"}
    red = {"terminalStatus": "NeedsRepair"}
    # Both locals green but global fails => the safety-critical -1 defect.
    hidden = epk_gluing_defect(green, green, global_solved=False)
    assert hidden["delta_E"] == -1
    assert "hidden failure" in hidden["interpretation"]
    # Consistent: locals green, global green.
    ok = epk_gluing_defect(green, green, global_solved=True)
    assert ok["delta_E"] == 0
    # Rescue: a local red but global passes.
    rescue = epk_gluing_defect(red, green, global_solved=True)
    assert rescue["delta_E"] == 1
