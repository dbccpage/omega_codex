"""SCALE-002 S4 — stage_5 on-demand gate (default skip).

AuthorityEffect: None. Receipt stage_5: skipped_on_demand by default.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.use_cases.research.live_residual import (
    run_fixture_live_residual_round,
)
from omega_engine_woland.use_cases.research.skill_panel_driver import (
    SkillPanelDriver,
    SkillPanelError,
    run_fixture_improver_panel,
)
from omega_engine_woland.use_cases.research.stage5_on_demand import (
    ON_DEMAND_TOKEN,
    STATUS_REQUESTED_ON_DEMAND,
    STATUS_SKIPPED_ON_DEMAND,
    Stage5GateReceipt,
    Stage5OnDemandError,
    evaluate_stage5_on_demand,
    refuse_if_stage5_auto,
    skip_stage5_on_demand,
)


@pytest.fixture()
def paper_pkg(tmp_path: Path) -> Path:
    root = tmp_path / "fixture_paper"
    root.mkdir()
    (root / "000_demo.md").write_text("# Demo\n", encoding="utf-8")
    return root


@pytest.fixture()
def estate_mirror(tmp_path: Path) -> Path:
    root = (
        tmp_path / "omega_engine" / "research" / "published" / "scale_demo" / "000_demo"
    )
    root.mkdir(parents=True)
    (root / "000_demo.md").write_text("# Demo\n", encoding="utf-8")
    docs = root / "docs"
    docs.mkdir()
    (docs / "scale_claim_queue.yaml").write_text(
        "residuals:\n  - id: R-S4\n    priority: 1\n    status: open\n",
        encoding="utf-8",
    )
    return root


def test_default_skip_stage5_on_demand():
    gate = skip_stage5_on_demand()
    d = gate.to_dict()
    assert d["stage_5"] == STATUS_SKIPPED_ON_DEMAND
    assert d["status"] == STATUS_SKIPPED_ON_DEMAND
    assert d["invoked"] is False
    assert d["default_skip"] is True
    assert d["authority_effect"] == "None"
    assert d["claims_global_green"] is False


def test_evaluate_default_is_skip():
    gate = evaluate_stage5_on_demand()
    assert gate.status == STATUS_SKIPPED_ON_DEMAND
    assert gate.invoked is False


def test_auto_invoke_flag_refused():
    with pytest.raises(Stage5OnDemandError, match="auto-invoke refused"):
        evaluate_stage5_on_demand(allow_auto_invoke=True)


def test_request_without_token_refused():
    with pytest.raises(Stage5OnDemandError, match="refused_not_on_demand"):
        evaluate_stage5_on_demand(request_stage_5=True, on_demand_token=None)
    with pytest.raises(Stage5OnDemandError, match="refused_not_on_demand"):
        evaluate_stage5_on_demand(request_stage_5=True, on_demand_token="nope")


def test_request_with_token_is_request_only_not_invoked():
    gate = evaluate_stage5_on_demand(
        request_stage_5=True, on_demand_token=ON_DEMAND_TOKEN
    )
    assert gate.status == STATUS_REQUESTED_ON_DEMAND
    assert gate.invoked is False
    assert gate.to_dict()["stage_5"] == STATUS_REQUESTED_ON_DEMAND


def test_receipt_cannot_set_invoked():
    with pytest.raises(Stage5OnDemandError, match="invoked=True"):
        Stage5GateReceipt(status=STATUS_SKIPPED_ON_DEMAND, invoked=True)


def test_refuse_if_stage5_auto():
    refuse_if_stage5_auto(stage_5_invoked=False)
    with pytest.raises(Stage5OnDemandError, match="auto-invoke forbidden"):
        refuse_if_stage5_auto(stage_5_invoked=True)


def test_panel_receipt_stage_5_skipped_on_demand(paper_pkg: Path):
    receipt = run_fixture_improver_panel(paper_pkg, gateway=OearsLlmGateway.builtin())
    assert receipt["stage_5"] == STATUS_SKIPPED_ON_DEMAND
    assert receipt["stage_5_invoked"] is False
    assert receipt["stage_5_gate"]["stage_5"] == STATUS_SKIPPED_ON_DEMAND
    assert receipt["stage_5_gate"]["invoked"] is False
    assert "OEARS-SCALE-002-STAGE5-ON-DEMAND-SKIP" in receipt["residual_open_ids"]


def test_panel_stage5_request_without_token_refused(paper_pkg: Path):
    d = SkillPanelDriver(gateway=OearsLlmGateway.builtin())
    with pytest.raises(SkillPanelError, match="stage_5 gate"):
        d.run_improver_panel(paper_pkg, request_stage_5=True)


def test_panel_stage5_request_with_token_still_not_invoked(paper_pkg: Path):
    d = SkillPanelDriver(gateway=OearsLlmGateway.builtin())
    rec = d.run_improver_panel(
        paper_pkg,
        request_stage_5=True,
        stage_5_on_demand_token=ON_DEMAND_TOKEN,
    )
    assert rec.stage_5_invoked is False
    assert rec.to_dict()["stage_5"] == STATUS_REQUESTED_ON_DEMAND
    assert rec.to_dict()["stage_5_gate"]["invoked"] is False


def test_live_residual_includes_stage5_skip(estate_mirror: Path):
    receipt = run_fixture_live_residual_round(
        estate_mirror, gateway=OearsLlmGateway.builtin()
    )
    assert receipt["stage_5"] == STATUS_SKIPPED_ON_DEMAND
    assert receipt["stage_5_invoked"] is False
    assert receipt["stage_5_gate"]["status"] == STATUS_SKIPPED_ON_DEMAND
