"""New graph runs report through the existing native UNS/UTS projection."""

import json
from pathlib import Path

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.graph_task import GraphTaskV1
from omega_engine_woland.domain.intelligence_mining import canonical_bytes
from omega_engine_woland.infrastructure.graph_adapter import GraphCandidateChecker
from omega_engine_woland.infrastructure import graph_persistence
from omega_engine_woland.infrastructure.graph_persistence import GraphRunPersistence
from omega_engine_woland.infrastructure.teamwork_reporting import read_checkpoint_reports
from omega_engine_woland.use_cases.run_graph import RunGraphTask


def task():
    fixture = Path(__file__).resolve().parents[2] / "_fixtures" / "graph" / "triangle_repair.json"
    return GraphTaskV1.from_bytes(fixture.read_bytes())


def test_unavailable_graph_checker_retains_partial_reports_and_unchanged_ddc(tmp_path):
    run = RunGraphTask(checker=None, evaluator=None,
        persistence=GraphRunPersistence(tmp_path)).execute(task(), "repair").unwrap()
    folder = Path(run.directory)
    summary = json.loads((folder / "summary.json").read_bytes())
    assert summary["result"] == run.result.to_dict()
    assert summary["report_context"]["work_status"] == "PARTIAL"
    assert summary["original_seed"] == task().carrier.prompt
    assert (folder / "ddc.jsonl").is_file()
    assert not list(folder.glob("dda*"))
    events = [json.loads(row) for row in (folder / "uts.jsonl").read_text().splitlines()]
    assert events[-1]["work_status"] == "PARTIAL"
    assert "Universal Narrative" in (folder / "uns.md").read_text()
    checkpoints = list((tmp_path / "working").glob("*/state.json"))
    assert len(checkpoints) == 1
    assert read_checkpoint_reports(checkpoints[0])["status"] == "MATERIALIZED"


def test_graph_reporting_failure_retains_checked_result_for_retry(tmp_path, monkeypatch):
    def unavailable(*args, **kwargs):
        raise ValueError("REPORT_PROJECTION_UNAVAILABLE")
    monkeypatch.setattr(graph_persistence, "native_value", unavailable, raising=False)
    outcome = RunGraphTask(checker=None, evaluator=None,
        persistence=GraphRunPersistence(tmp_path)).execute(task(), "repair")
    assert outcome.is_err and outcome.unwrap_err().code == "GRAPH_REPORTING_FAILED"
    retained = list((tmp_path / "working").glob("*/state.json"))
    assert len(retained) == 1
    summary = json.loads(retained[0].read_bytes())
    assert summary["result"]["search_status"] == "VERIFICATION_INCOMPLETE"
    assert not summary["result"]["optimality_certified"]
    assert not (tmp_path / "runs").exists()


def test_graph_failure_retains_actual_proposal_and_refusal_reports(tmp_path):
    declared = task()
    proposed = declared.candidate_bytes(declared.repair_catalog[1])
    turn = canonical_bytes({"role": "begemot", "output_hex": proposed.hex(),
        "validation_outcome": "VALID", "metadata": {"fixture_mode": True}})
    class Model:
        def propose(self, task):
            return Ok(turn)
    class RefusingChecker(GraphCandidateChecker):
        def check(self, task, candidate):
            if candidate == proposed:
                raise ValueError("AFTER_CAPTURE_CHECK_FAILURE")
            return super().check(task, candidate)
    outcome = RunGraphTask(checker=RefusingChecker(), evaluator=None, model=Model(),
        persistence=GraphRunPersistence(tmp_path)).execute(declared, "repair")
    assert outcome.is_err and outcome.unwrap_err().code == "GRAPH_EXECUTION_REFUSED"
    checkpoints = list((tmp_path / "working").glob("*/state.json"))
    assert len(checkpoints) == 1
    retained = json.loads(checkpoints[0].read_bytes())
    assert retained["result"]["model_turns"] == [json.loads(turn)]
    assert retained["refusal"]["message"] == "AFTER_CAPTURE_CHECK_FAILURE"
    reports = read_checkpoint_reports(checkpoints[0])
    assert reports["status"] == "MATERIALIZED"
    uts = Path(reports["report_directory"]) / "uts.jsonl"
    assert json.loads(uts.read_text().splitlines()[-1])["work_status"] == "REFUSED"
    assert not (tmp_path / "runs").exists()


def test_new_graph_attempt_preserves_prior_failed_checkpoint(tmp_path, monkeypatch):
    monkeypatch.setattr(graph_persistence, "checkpoint_reports",
        lambda path, history, **kwargs: {"status": "MATERIALIZED", "state_path": str(path)})
    history = {"task_key": task().task_id, "report_context": {"work_status": "REFUSED"}}
    first = GraphRunPersistence(tmp_path)
    first_report = first.checkpoint(task(), history)
    first_path = Path(first_report["state_path"])
    original = first_path.read_bytes()
    second_report = GraphRunPersistence(tmp_path).checkpoint(task(), {
        **history, "report_context": {"work_status": "INCOMPLETE"}})
    assert first_report["state_path"] != second_report["state_path"]
    assert first_path.read_bytes() == original
    assert first.checkpoint(task(), history)["state_path"] == str(first_path)
