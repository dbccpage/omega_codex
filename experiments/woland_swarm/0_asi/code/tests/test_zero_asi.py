"""Unified pytest suite covering witness_tower, conflict_chromatic, open_terms_bisim, quantum_finite, solver, and CLI."""

from __future__ import annotations

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

CODE_ROOT = Path(__file__).resolve().parents[1]
if str(CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(CODE_ROOT))

from zero_asi import (  # noqa: E402
    AUTHORITY_EFFECT,
    ProblemEnvelope,
    Refusal,
    StepRequest,
    apply,
    authority_envelope,
    chromatic_number,
    class_size_from_flat_state,
    conflict_edges,
    demand_account,
    dot,
    edge_swap,
    extra_strict_step_refused,
    fiber_descent,
    graph_component_report,
    make_destructive_two_bit_system,
    make_lamp_system,
    make_open_terms_witness_system,
    make_probe_system,
    maxent_qubit,
    minimum_report_width_check,
    one_step,
    path_laplacian,
    report_grounded_steps,
    ridge_weights,
    run_demo,
    run_integrated_suite,
    smul,
    solve_problem,
    squared_uniform_overlap,
    swap_spectrum,
    triangle_boundary,
    triangle_obstruction,
    tripotent_identity_holds,
    two_point_obstruction,
    check_pair,
    check_symmetry,
)


def test_myasi_witness_tower_refusals_and_demand_laws() -> None:
    reasons = run_demo()
    assert reasons == [
        "identity_keeps_obstruction",
        "split_fiber",
        "self_authorization",
        "zero_k",
        "xrx",
    ]
    acct = demand_account({"a", "b", "c"}, {"a"}, {"d"})
    assert acct.s_next == 3
    with pytest.raises(Refusal, match="discharged_not_subset"):
        demand_account({"a"}, {"b"}, set())
    with pytest.raises(Refusal, match="birth_meets_remaining"):
        demand_account({"a", "b"}, {"a"}, {"b"})

    assert two_point_obstruction()["admits_retraction"] is False
    tri = triangle_obstruction()
    assert tri["cycle_boundary"] == (0, 0, 0)
    assert tri["admits_retraction"] is False
    assert triangle_boundary((1, 1, 1)) == (0, 0, 0)
    comp = graph_component_report()
    assert comp["loop_preserves_count"] is True
    assert comp["edge_lowers_count"] is True
    assert report_grounded_steps(4) == 3
    assert extra_strict_step_refused(4, 3) is True


def test_myasi_positive_moves_never_self_authorize() -> None:
    enlarged = one_step(
        StepRequest(
            move="enlarge",
            stage_n=1,
            glyphs=frozenset({"0", "1"}),
            fresh=frozenset({"-"}),
            k=1,
            working_spelling=True,
            cheaper_all_fail=True,
            external_judge=True,
            execute=True,
        )
    )
    assert enlarged["accepted"] is True
    assert enlarged["stage_n"] == 2
    assert enlarged["authorized"] is False
    assert enlarged["authority_effect"] == AUTHORITY_EFFECT
    assert enlarged["actually_ran"] is True

    # Bool rejected strictly by numeric validators
    with pytest.raises(TypeError):
        report_grounded_steps(True)  # type: ignore[arg-type]


def test_conflict_chromatic_c5_and_feasibility() -> None:
    c5_tasks = [[(i, 0), ((i + 1) % 5, 1)] for i in range(5)]
    edges = conflict_edges(c5_tasks)
    assert len(edges) == 5
    assert chromatic_number(5, edges) == 3
    bad = minimum_report_width_check(5, c5_tasks, [0, 1, 0, 1, 1])
    assert bad["feasible"] is False
    good = minimum_report_width_check(5, c5_tasks, [0, 1, 0, 1, 2])
    assert good["feasible"] is True
    assert good["meets_chromatic_lower_bound"] is True


def test_open_terms_witness_lamp_and_destructive_bisim() -> None:
    ot = make_open_terms_witness_system(max_addr=3)
    assert check_pair(ot, (None, False, 0), (None, True, 0))["status"] == "INVARIANT"
    assert check_pair(ot, (None, True, 0), (1, True, 0))["status"] == "SEPARATED"

    lamp = make_lamp_system()
    assert check_pair(lamp, (True, False), (False, False))["status"] == "SEPARATED"
    assert check_pair(lamp, (True, False), (True, True))["status"] == "INVARIANT"

    probe_base = make_probe_system(include_coupled=False)
    probe_coupled = make_probe_system(include_coupled=True)
    flip_b = lambda s: (not s[0], s[1], s[2])
    assert check_pair(probe_base, (False, False, False), (True, False, False))["status"] == "INVARIANT"
    assert check_pair(probe_coupled, (False, False, False), (True, False, False))["status"] == "SEPARATED"
    assert check_symmetry(probe_base, flip_b)["is_symmetry"] is True
    assert check_symmetry(probe_coupled, flip_b)["is_symmetry"] is False

    destr = make_destructive_two_bit_system()
    sep = check_pair(destr, (True, False), (False, True))
    assert sep["status"] == "SEPARATED"


def test_qm_reasoner_finite_exact_checks() -> None:
    rule = edge_swap(4, 0, 1)
    assert tripotent_identity_holds(rule) is True
    assert tripotent_identity_holds(smul(Fraction(2), rule)) is False
    plus, minus, r1, r2 = swap_spectrum()
    assert plus == [Fraction(0)] * 4
    assert minus == [Fraction(2), Fraction(-2), Fraction(0), Fraction(0)]
    assert r1 == [Fraction(0)] * 4
    assert r2 == [Fraction(0)] * 4

    with pytest.raises(ValueError):
        edge_swap(4, 1, 1)
    with pytest.raises(TypeError):
        edge_swap(4, False, 1)  # type: ignore[arg-type]

    lap = path_laplacian()
    assert apply(lap, [Fraction(1), Fraction(1), Fraction(1)]) == [Fraction(0)] * 3
    spike = [Fraction(1), Fraction(0), Fraction(0)]
    assert dot(spike, apply(lap, spike)) > 0

    assert squared_uniform_overlap({0, 1}, {0, 1}) == Fraction(1)
    assert squared_uniform_overlap({0, 1}, {2}) == Fraction(0)
    assert class_size_from_flat_state(3, {0, 1}) == Fraction(2)

    g, ex = maxent_qubit(Fraction(1, 2))
    assert g + ex == Fraction(1)
    assert g - ex == Fraction(1, 2)
    with pytest.raises(ValueError):
        maxent_qubit(Fraction(3, 2))
    assert ridge_weights() == (Fraction(3, 4), Fraction(3, 4))
    assert authority_envelope("none", "ok") == ("none", "ok")


def test_unified_solver_and_cli_self_check() -> None:
    suite = run_integrated_suite()
    assert suite["authority_effect"] == AUTHORITY_EFFECT
    assert suite["integrated_pass"]["status"] == "PASS"
    assert suite["integrated_refusal"]["status"] == "REFUSED"
    assert suite["integrated_pass"]["masses"]["phi_1"] == "0/1"
    assert suite["integrated_pass"]["masses"]["gamma_2"] == "3/1"

    over_budget = solve_problem(
        ProblemEnvelope(
            problem_id="over_budget",
            report={"a": "r0"},
            demand={"a": "0"},
            step_request=StepRequest(move="build", born=frozenset({"t"}), external_judge=True),
            lift_costs=(2, 3),
            budget=4,
        )
    )
    assert over_budget.status == "OVER_BUDGET"
    assert over_budget.authority_effect == AUTHORITY_EFFECT

    cli_path = CODE_ROOT / "cli.py"
    proc = subprocess.run(
        [sys.executable, str(cli_path), "--self-check"],
        capture_output=True,
        text=True,
        check=True,
    )
    payload = json.loads(proc.stdout)
    assert payload["program"] == "0_asi"
    assert payload["authority_effect"] == "None"
