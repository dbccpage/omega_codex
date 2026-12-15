"""Firewall tests for the solve pipeline (audit F1, F2).

F1: SolveResult must carry an explicit non-authoritative stamp, so /api/solve
    can never be read as a proof.
F2: the residual (R) operator must be earned by a derived, recorded TieR
    certificate, not a hardcoded ``tie_policy_present=True`` literal.
"""

from omega_operator_algebra.operator_algebra import OperatorRegistry
from omega_pipelines.symbol_game_solve_pipeline import (
    SolveResult,
    repair_obstructions,
)


def _blank_solveresult() -> SolveResult:
    return SolveResult(
        input_prompt="p",
        problem="q",
        improved_prompt="p'",
        prompt_review={},
        response_review={},
        obstruction_repair={},
        operators={},
        qm={},
        llm={},
        epk={},
        terminal_status="Terminalized",
        solved=True,
        iterations=1,
    )


def test_solveresult_is_never_authoritative():
    # F1: the dict shipped by /api/solve carries is_auth=False, always.
    d = _blank_solveresult().as_dict()
    assert "authority" in d
    assert d["authority"]["is_auth"] is False
    assert "NoAuthorityTerminal" in d["authority"]["reason"]


def test_residual_R_is_backed_by_recorded_tier_certificate():
    # F2: a review with obstructions yields a residual R whose label records the
    # replay-stable TieR certificate result (not a bare hardcoded flag).
    review = {
        "textType": "prompt",
        "obstruction": {
            "obstructions": [
                {"severity": 0.7},
                {"severity": 0.4},
                {"severity": 0.2},
            ]
        },
    }
    registry = OperatorRegistry()
    repair_obstructions(review, registry, seq_start=0)
    actions = registry.all_actions()
    r_actions = [a for a in actions if a.class_.name == "R"]
    assert r_actions, "expected a residual-projection R operator"
    label = r_actions[0].operator_label
    assert "tieR=ok" in label, label
    # the phi1 certificate verification result is recorded (verified|unverified)
    assert "phi1_cert=" in label, label
