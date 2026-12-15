from collections.abc import Mapping
import pytest

from omega_epk.evaluation_harness import (
    ExecutionReport,
    FailureRecord,
    EvaluationResult,
    anti_cheat,
    evaluate_system,
    evaluate_system_launch_gate,
    measure_determinism,
    numeric_E,
    run_invariants,
    run_tests,
    score_E,
    score_L,
)


def _ok_target(x: int) -> int:
    return x + 1


def _failing_target(_: int) -> int:
    raise RuntimeError("target exploded")


def _test_pass() -> None:
    return None


def _test_fail() -> None:
    raise AssertionError("broken")


def identity_gpr_minus_lpr_equals_avg_delta() -> None:
    return None


def identity_partition_unity() -> None:
    return None


def identity_egd_equals_ngd_plus_pgd() -> None:
    return None


def inv_trivial_true() -> None:
    return None


def test_run_tests_records_failure_name_and_message():
    report = run_tests([_test_pass, _test_fail])
    assert report.passed == 1
    assert report.failed == 1
    assert report.failures[0].name == "_test_fail"
    assert report.failures[0].error_type == "AssertionError"
    assert "broken" in report.failures[0].message


def test_run_invariants_records_failure_name_and_message():
    report = run_invariants([inv_trivial_true, _test_fail])
    assert report.passed == 1
    assert report.failed == 1
    assert report.passed_names == ("inv_trivial_true",)
    assert report.failures[0].name == "_test_fail"
    assert report.failures[0].error_type == "AssertionError"


def test_measure_determinism_rejects_runs_lt_2():
    with pytest.raises(ValueError, match="runs must be >= 2"):
        measure_determinism(_ok_target, (1,), runs=1)


def test_measure_determinism_captures_execution_failure():
    report = measure_determinism(_failing_target, (1,), runs=3)
    assert report.deterministic is False
    assert report.failure is not None
    assert report.failure.error_type == "RuntimeError"


def test_evaluation_result_is_immutable():
    result = EvaluationResult(
        tests_passed=1,
        tests_failed=0,
        invariants_passed=1,
        invariants_failed=0,
        deterministic=True,
        runtime_ms=1.0,
        score_L=3,
        score_E="A",
        final_score=3.4,
    )
    with pytest.raises(Exception):
        result.tests_failed = 1  # type: ignore[misc]


def test_notes_top_level_mutation_forbidden():
    notes = {"evidence_class": "SyntheticSimulation", "nested": {"items": [1, 2]}}
    result = EvaluationResult(
        tests_passed=1,
        tests_failed=0,
        invariants_passed=1,
        invariants_failed=0,
        deterministic=True,
        runtime_ms=1.0,
        score_L=3,
        score_E="A",
        final_score=3.4,
        notes=notes,
    )
    with pytest.raises(TypeError):
        result.notes["x"] = 1  # type: ignore[index]
    notes["nested"]["items"].append(3)
    assert result.notes["nested"]["items"] == (1, 2)


def test_failure_record_rejects_empty_name():
    with pytest.raises(ValueError, match="non-empty string"):
        FailureRecord(name="", error_type="ValueError", message="bad")


def test_execution_report_rejects_failed_count_mismatch():
    failure = FailureRecord(name="t", error_type="AssertionError", message="bad")
    with pytest.raises(ValueError, match="number of failure records"):
        ExecutionReport(
            passed=0,
            failed=0,
            failures=(failure,),
            passed_names=(),
        )


def test_anti_cheat_raises_without_assert():
    with pytest.raises(ValueError, match="failed_tests"):
        EvaluationResult(
            tests_passed=1,
            tests_failed=1,
            invariants_passed=1,
            invariants_failed=0,
            deterministic=True,
            runtime_ms=1.0,
            score_L=3,
            score_E="C",
            final_score=2.5,
        )
    valid_but_failing = EvaluationResult(
        tests_passed=1,
        tests_failed=1,
        invariants_passed=1,
        invariants_failed=0,
        deterministic=True,
        runtime_ms=1.0,
        score_L=3,
        score_E="C",
        final_score=2.5,
        failed_tests=(run_tests([_test_fail]).failures[0],),
    )
    with pytest.raises(ValueError, match="tests failing"):
        anti_cheat(valid_but_failing)


def test_anti_cheat_raises_on_failed_invariants():
    valid_but_failing = EvaluationResult(
        tests_passed=1,
        tests_failed=0,
        invariants_passed=0,
        invariants_failed=1,
        deterministic=True,
        runtime_ms=1.0,
        score_L=3,
        score_E="C",
        final_score=2.5,
        failed_invariants=(run_invariants([_test_fail]).failures[0],),
    )
    with pytest.raises(ValueError, match="invariants failing"):
        anti_cheat(valid_but_failing)


def test_evaluate_system_no_a_plus_with_zero_invariants():
    result = evaluate_system(
        target_function=_ok_target,
        args=(1,),
        tests=[_test_pass],
        invariants=[],
        declared_structure_flags={},
    )
    assert result.score_E != "A+"


def test_evaluate_system_adds_determinism_failure_note():
    result = evaluate_system(
        target_function=_failing_target,
        args=(1,),
        tests=[_test_pass],
        invariants=[],
        declared_structure_flags={},
    )
    assert result.deterministic is False
    det_note = result.notes.get("determinism_failure")
    assert isinstance(det_note, Mapping)
    assert det_note["error_type"] == "RuntimeError"


def test_evaluate_system_no_a_plus_from_trivial_invariants_only():
    result = evaluate_system(
        target_function=_ok_target,
        args=(1,),
        tests=[_test_pass],
        invariants=[inv_trivial_true],
        declared_structure_flags={},
    )
    assert result.score_E == "A"


def test_evaluate_system_a_plus_when_mandatory_invariants_pass():
    result = evaluate_system(
        target_function=_ok_target,
        args=(1,),
        tests=[_test_pass],
        invariants=[
            identity_gpr_minus_lpr_equals_avg_delta,
            identity_partition_unity,
            identity_egd_equals_ngd_plus_pgd,
        ],
        declared_structure_flags={},
    )
    assert result.score_E == "A+"


def test_score_l_is_explicitly_declared_mode():
    with pytest.raises(ValueError, match="declared_structure_flags"):
        score_L({"typed": 1})  # type: ignore[arg-type]


def test_score_e_returns_c_when_invariant_fails():
    tests = run_tests([_test_pass])
    invs = run_invariants([_test_fail])
    assert score_E(tests, invs, deterministic=True) == "C"


def test_numeric_e_supports_full_scale_and_rejects_unknown():
    assert numeric_E("LF") == 0.0
    assert numeric_E("E") == 0.5
    assert numeric_E("A+") == 5.0
    with pytest.raises(ValueError, match="unknown grade"):
        numeric_E("S")


def test_launch_gate_raises_on_failing_eval():
    with pytest.raises(ValueError, match="non-deterministic system"):
        evaluate_system_launch_gate(
            target_function=_failing_target,
            args=(1,),
            tests=[_test_pass],
            invariants=[],
            declared_structure_flags={},
        )
