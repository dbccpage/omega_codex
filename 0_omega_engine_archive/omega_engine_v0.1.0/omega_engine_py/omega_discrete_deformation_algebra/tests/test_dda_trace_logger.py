from __future__ import annotations

import json
from pathlib import Path
import pytest

from omega_discrete_deformation_algebra.dda_trace_logger import TraceLogger
from omega_discrete_deformation_algebra.trajectory_recorder import verify_trajectory_chain


def test_trace_logger_lifecycle(tmp_path: Path) -> None:
    runner_id = "test-runner-alpha"
    with TraceLogger(runner_id, trace_dir=tmp_path) as logger:
        logger.record_step(
            letter="E",
            action_name="repair_test_defect",
            input_state="STATE_BEFORE",
            output_state="STATE_AFTER",
            witness="WIT_TEST_REPAIR",
        )

    jsonl_files = list(tmp_path.glob("*.jsonl"))
    assert len(jsonl_files) == 1

    records = [json.loads(line) for line in jsonl_files[0].read_text("utf-8").splitlines() if line.strip()]
    assert len(records) == 4

    assert records[0]["letter"] == "C"
    assert records[1]["letter"] == "E"
    assert records[2]["letter"] == "I"
    assert records[3]["letter"] == "T"

    for r in records:
        assert r["authority_effect"] == "None"
        assert r["runner_id"] == runner_id

    ok, detail = verify_trajectory_chain(records)
    assert ok, f"chain failed: {detail}"


def test_trace_logger_failure_path(tmp_path: Path) -> None:
    runner_id = "test-runner-failing"
    with pytest.raises(RuntimeError, match="simulated failure"):
        with TraceLogger(runner_id, trace_dir=tmp_path) as logger:
            logger.record_step(
                letter="R",
                action_name="project_residual",
                input_state="STATE_ACTIVE",
                output_state="STATE_RESIDUAL",
                witness="WIT_RESIDUAL",
            )
            raise RuntimeError("simulated failure")

    jsonl_files = list(tmp_path.glob("*.jsonl"))
    assert len(jsonl_files) == 1

    records = [json.loads(line) for line in jsonl_files[0].read_text("utf-8").splitlines() if line.strip()]
    assert len(records) == 4

    assert records[0]["letter"] == "C"
    assert records[1]["letter"] == "R"
    assert records[2]["letter"] == "M"
    assert records[2]["refusal_reason"] == "simulated failure"
    assert records[3]["letter"] == "T"

    ok, detail = verify_trajectory_chain(records)
    assert ok, f"chain failed: {detail}"
