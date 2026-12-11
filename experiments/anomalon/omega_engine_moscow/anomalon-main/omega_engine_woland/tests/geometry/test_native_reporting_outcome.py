"""Missing final reports cannot erase a bounded native task outcome."""
from dataclasses import asdict
from types import SimpleNamespace

from omega_engine_woland.domain.models import WolandBoutOutcomeV1


def test_bout_outcome_retains_task_status_with_absent_bundle_paths():
    outcome = WolandBoutOutcomeV1(receipt_id=None, selected_candidate_id="candidate",
        disposition="COMPOSTED", consecration_state="UNCONSECRATED",
        terminal_verdict="BOUNDED_RESIDUAL", status="BOUNDED_RESIDUAL",
        receipt_path=None, novella_path=None, ddc_path=None, summary_path=None,
        reporting_status="REPORTING_FAILED", reporting_failure_code="DISK_FULL",
        working_state_path="retained/state.json")
    restored = asdict(outcome)
    restored.pop("schema_version")
    assert WolandBoutOutcomeV1(**restored) == outcome
    assert outcome.status == "BOUNDED_RESIDUAL"
    assert outcome.receipt_id is None and outcome.receipt_path is None
    assert outcome.reporting_failure_code == "DISK_FULL"


def test_live_cli_reports_missing_bundle_without_erasing_task_outcome(monkeypatch, capsys):
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.entrypoints.cli import _run_live_bout
    from omega_engine_woland.infrastructure import live_configuration

    outcome = SimpleNamespace(status="BOUNDED_RESIDUAL", terminal_verdict="BOUNDED_RESIDUAL",
        receipt_id=None, receipt_path=None, reporting_status="REPORTING_FAILED",
        reporting_failure_code="DISK_FULL", working_state_path="retained/state.json")
    sealed = SimpleNamespace(outcome=outcome, routing_terminal="BoundedResidual", estate_residuals=())
    monkeypatch.setattr(live_configuration, "execute_cli_configuration",
        lambda _: ({}, SimpleNamespace(task_key="task"), Ok(sealed)))
    assert _run_live_bout(SimpleNamespace(digest=False)) == 2
    captured = capsys.readouterr()
    assert "status=BOUNDED_RESIDUAL" in captured.out
    assert "REPORTING_FAILED" in captured.err and "retained/state.json" in captured.err
