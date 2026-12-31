"""Independent Regge update check. The inlet solver is not an input."""

from __future__ import annotations

from pathlib import Path

from gr_l1.domain.regge.regge_update_checker import check_regge_update, record_digest
from gr_l1.domain.result import Err, Ok


def _record(**overrides: object) -> dict[str, object]:
    record: dict[str, object] = {
        "input_offset": "1/10",
        "proposed_offset": "1/8",
        "declared_inlet": "1",
        "boundary_square_count": 64,
        "varied_edge": [6, 15],
        "branch_lo": "1/12",
        "branch_hi": "1/4",
        "sheet": "sector_wise_short_arc",
        "gravity_before": ["4", "4"],
        "gravity_after": ["2", "2"],
        "stress_before": ["-1", "-1"],
        "stress_after": ["-1", "-1"],
        "hinges_after": [{"area": ["2", "2"], "deficit": ["-1/2", "-1/2"]}],
        "linear_f0": "3",
        "linear_jacobian": "1",
        "linear_budget": "4",
    }
    record.update(overrides)
    record["digest"] = record_digest(record)
    return record


def test_improving_step_reports_action_mass_and_residual_separately() -> None:
    outcome = check_regge_update(_record(accepted=True))
    assert isinstance(outcome, Ok)
    value = outcome.value
    assert value["decision"] == "accepted"
    assert value["signed_action"] == ["-1", "-1"]
    assert value["curvature_mass"] == ["1", "1"]
    assert value["residual_before"] == ["3", "3"]
    assert value["residual_after"] == ["1", "1"]
    assert value["covers_nonlinear_residual"] is False
    assert value["toy_remainder_proved"] is False
    assert value["linear_certificate_covers"] == (
        "weighted l1 quotient of the one-row model F0 + J z"
    )
    assert value["linear_objective"] == "0"
    assert value["authority_effect"] == "None"


def test_worsening_step_and_float_input_are_refused() -> None:
    worse = check_regge_update(
        _record(
            gravity_before=["2", "2"],
            gravity_after=["4", "4"],
            linear_f0="1",
            accepted=True,
        )
    )
    assert isinstance(worse, Err)
    assert worse.error.code == "NOT_IMPROVING"
    floated = _record()
    floated["gravity_before"] = [0.5, 0.5]
    floated["digest"] = record_digest(floated)
    refused = check_regge_update(floated)
    assert isinstance(refused, Err)
    assert refused.error.code == "FLOAT_FORBIDDEN"


def test_branch_exit_wrong_sheet_and_digest_are_refused() -> None:
    outside = check_regge_update(_record(proposed_offset="3"))
    assert isinstance(outside, Err)
    assert outside.error.code == "STEP_OUTSIDE_BRANCH"
    sheet = check_regge_update(_record(sheet="flipped_bond"))
    assert isinstance(sheet, Err)
    assert sheet.error.code == "WRONG_SHEET"
    stale = _record()
    stale["digest"] = "0" * 64
    mismatch = check_regge_update(stale)
    assert isinstance(mismatch, Err)
    assert mismatch.error.code == "DIGEST_MISMATCH"
    degenerate = check_regge_update(
        _record(
            branch_lo="5/2",
            branch_hi="7/2",
            input_offset="13/5",
            proposed_offset="14/5",
        )
    )
    assert isinstance(degenerate, Err)
    assert degenerate.error.code == "INVALID_LORENTZIAN_1_3_SIGNATURE"


def test_malformed_bound_fields_are_refused() -> None:
    zero_denominator = check_regge_update(_record(proposed_offset="1/0"))
    assert isinstance(zero_denominator, Err)
    assert zero_denominator.error.code == "INVALID_RATIONAL"

    record = _record()
    record["proposed_offset"] = object()
    invalid_record = check_regge_update(record)
    assert isinstance(invalid_record, Err)
    assert invalid_record.error.code == "INVALID_RECORD"


def test_checker_source_does_not_import_the_inlet_solver() -> None:
    source = (
        Path(__file__).parents[2]
        / "src"
        / "gr_l1"
        / "domain"
        / "regge"
        / "regge_update_checker.py"
    )
    text = source.read_text(encoding="utf-8")
    assert "solve_edge_for_inlet" not in text
    assert "evaluate_regge_equation_step" not in text
