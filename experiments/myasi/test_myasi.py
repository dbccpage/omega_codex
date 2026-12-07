"""Falsifiers for the MYASI one-step machine."""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import myasi


def test_demand_count() -> None:
    account = myasi.demand_account({"a", "b", "c"}, {"b"}, {"d"})
    assert account.remaining == frozenset({"a", "c"})
    assert account.nxt == frozenset({"a", "c", "d"})
    assert account.s_next == account.s - account.d + account.b
    assert account.s_next == 3


def test_demand_refusals() -> None:
    try:
        myasi.demand_account({"a"}, {"z"}, set())
    except myasi.Refusal as refusal:
        assert refusal.code == "discharged_not_subset"
    else:
        raise AssertionError("missing subset refusal")
    try:
        myasi.demand_account({"a", "b"}, {"a"}, {"b"})
    except myasi.Refusal as refusal:
        assert refusal.code == "birth_meets_remaining"
    else:
        raise AssertionError("missing birth refusal")


def test_identity_keeps_obstruction() -> None:
    assert myasi.identity_obstruction_after(True) is True
    receipt = myasi.one_step(
        myasi.StepRequest(
            move="discharge",
            previous=frozenset({"a"}),
            discharged=frozenset({"a"}),
            repair="identity",
            external_judge=True,
            obstruction_before=True,
        )
    )
    assert receipt["reason"] == "identity_keeps_obstruction"
    assert receipt["obstruction_before"] is True
    assert receipt["obstruction_after"] is True
    assert receipt["authorized"] is False


def test_two_point_and_triangle() -> None:
    two = myasi.two_point_obstruction()
    assert two["boundary"] == (-1, 1)
    assert two["required"] == (0, 0)
    assert two["admits_retraction"] is False
    triangle = myasi.triangle_obstruction()
    assert triangle["cycle"] == (1, 1, 1)
    assert triangle["cycle_boundary"] == (0, 0, 0)
    assert triangle["admits_retraction"] is False
    assert triangle["zero_sum_is_empty_fiber"] is False


def test_loop_and_edge() -> None:
    report = myasi.graph_component_report()
    assert report["empty"] == 2
    assert report["loop"] == 2
    assert report["edge"] == 1
    assert report["loop_preserves_count"] is True
    assert report["edge_lowers_count"] is True


def test_fiber_descent() -> None:
    same = myasi.fiber_descent({"x": "r", "y": "r"}, {"x": "a", "y": "a"})
    assert same["constant_on_fibers"] is True
    assert same["descended"] == {"r": "a"}
    split = myasi.fiber_descent({"x": "r", "y": "r"}, {"x": "0", "y": "1"})
    assert split["constant_on_fibers"] is False
    assert split["descended"] is None


def test_split_fiber_and_self_judge() -> None:
    receipt = myasi.one_step(
        myasi.StepRequest(
            move="discharge",
            previous=frozenset({"need"}),
            discharged=frozenset({"need"}),
            repair="witnessed_clear",
            report=(("x", "r"), ("y", "r")),
            answer=(("x", "0"), ("y", "1")),
            judge_reads_same_report=True,
            external_judge=True,
        )
    )
    assert receipt["reason"] == "split_fiber"
    assert receipt["move"] == "refuse"
    solo = myasi.one_step(
        myasi.StepRequest(
            move="discharge",
            previous=frozenset({"need"}),
            discharged=frozenset({"need"}),
            repair="witnessed_clear",
            external_judge=False,
        )
    )
    assert solo["reason"] == "self_authorization"
    assert solo["authorized"] is False


def test_invalid_requests_are_refused() -> None:
    for expected, fields in (
        ("report_answer_domain_mismatch", {"report": (("x", "r"),)}),
        ("report_answer_domain_mismatch", {"answer": (("x", "0"),)}),
        (
            "duplicate_candidate",
            {"report": (("x", "r"), ("x", "s")), "answer": (("x", "0"),)},
        ),
        ("unknown_change", {"change": "unlisted"}),
    ):
        receipt = myasi.one_step(
            myasi.StepRequest(move="discharge", external_judge=True, execute=True, **fields)
        )
        assert receipt["move"] == "refuse"
        assert receipt["reason"] == expected
        assert receipt["accepted"] is False
        assert receipt["actually_ran"] is False
    receipt = myasi.one_step(myasi.StepRequest(move="refuse", execute=True))
    assert receipt["accepted"] is False
    assert receipt["actually_ran"] is False


def test_local_clear_stays_unauthorized() -> None:
    receipt = myasi.one_step(
        myasi.StepRequest(
            move="discharge",
            previous=frozenset({"need"}),
            discharged=frozenset({"need"}),
            repair="witnessed_clear",
            external_judge=True,
            joint_witness=False,
            execute=True,
        )
    )
    assert receipt["reason"] == "admitted"
    assert receipt["accepted"] is True
    assert receipt["move"] == "discharge"
    assert receipt["passed_locally"] is True
    assert receipt["holds_jointly"] is False
    assert receipt["authorized"] is False
    assert receipt["proposal_is_execution"] is False
    assert receipt["obstruction_after"] is False
    assert receipt["authority_effect"] == "None"


def test_build_keeps_obstruction_and_stage() -> None:
    receipt = myasi.one_step(
        myasi.StepRequest(
            move="build",
            stage_n=2,
            previous=frozenset({"need"}),
            born=frozenset({"witness-term"}),
            external_judge=True,
            glyphs=frozenset({"a"}),
        )
    )
    assert receipt["move"] == "build"
    assert receipt["stage_n"] == 2
    assert receipt["glyphs"] == frozenset({"a"})
    assert receipt["obstruction_after"] is True
    assert receipt["demands"] == frozenset({"need", "witness-term"})
    assert receipt["authorized"] is False


def test_enlargement_rules() -> None:
    try:
        myasi.enlarge_inventory({"a"}, set(), 0, True, True)
    except myasi.Refusal as refusal:
        assert refusal.code == "zero_k"
    else:
        raise AssertionError("zero k admitted")
    try:
        myasi.enlarge_inventory({"a"}, {"b"}, 1, True, False)
    except myasi.Refusal as refusal:
        assert refusal.code == "cheaper_works"
    else:
        raise AssertionError("cheaper response admitted")
    receipt = myasi.one_step(
        myasi.StepRequest(
            move="enlarge",
            stage_n=1,
            glyphs=frozenset({"a"}),
            fresh=frozenset({"b", "c"}),
            k=2,
            working_spelling=True,
            cheaper_all_fail=True,
            external_judge=True,
        )
    )
    assert receipt["stage_n"] == 2
    assert receipt["glyphs"] == frozenset({"a", "b", "c"})
    assert frozenset({"a"}) <= receipt["glyphs"]


def test_xrx_and_bound_and_budget() -> None:
    receipt = myasi.one_step(
        myasi.StepRequest(
            move="build",
            change="add_xrx",
            born=frozenset({"t"}),
            external_judge=True,
        )
    )
    assert receipt["reason"] == "xrx"
    assert myasi.legal_change("add_term") is True
    assert myasi.legal_change("add_xrx") is False
    assert myasi.report_grounded_steps(4) == 3
    assert myasi.report_grounded_steps(0) == 0
    assert myasi.extra_strict_step_refused(4, 3) is True
    assert myasi.extra_strict_step_refused(4, 2) is False
    assert myasi.budget_covers(5, (2, 3)) is True
    assert myasi.budget_covers(5, (3, 3)) is False


def test_demo_order() -> None:
    assert myasi.run_demo() == [
        "identity_keeps_obstruction",
        "split_fiber",
        "self_authorization",
        "zero_k",
        "xrx",
    ]
    assert myasi.AUTHORITY_EFFECT == "None"


def main() -> None:
    test_demand_count()
    test_demand_refusals()
    test_identity_keeps_obstruction()
    test_two_point_and_triangle()
    test_loop_and_edge()
    test_fiber_descent()
    test_split_fiber_and_self_judge()
    test_invalid_requests_are_refused()
    test_local_clear_stays_unauthorized()
    test_build_keeps_obstruction_and_stage()
    test_enlargement_rules()
    test_xrx_and_bound_and_budget()
    test_demo_order()
    print("myasi checks passed")


if __name__ == "__main__":
    main()
