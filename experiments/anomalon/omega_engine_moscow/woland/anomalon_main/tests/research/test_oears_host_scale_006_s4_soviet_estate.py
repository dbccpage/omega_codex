"""SCALE-006 S4 — Soviet estate for CODE specialization."""

from __future__ import annotations

import importlib
from pathlib import Path

from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.domain.research.stage_spec import CODE_STAGE_PIPELINE
from omega_engine_woland.infrastructure.research.carrier_adapter import DefaultPaperCarrierAdapter
from omega_engine_woland.runtime import DefaultStageRouteAdapter
from omega_engine_woland.use_cases.research.code_panel_driver import (
    run_fixture_code_rust_panel,
)
from omega_engine_woland.use_cases.research.code_plan import plan_software

_MODS = (
    "omega_engine_woland.domain.research.code_plan",
    "omega_engine_woland.use_cases.research.code_panel_driver",
    "omega_engine_woland.use_cases.research.stage_driver",
)


def test_scale_006_modules_importable() -> None:
    for m in _MODS:
        assert importlib.import_module(m) is not None


def test_code_pipeline_has_no_paper_stage5() -> None:
    ids = [s.stage_id for s in CODE_STAGE_PIPELINE]
    assert not any("stage_5" in i and "build_public" in i for i in ids)
    assert "code_stage_5_contracts_adversary" in ids


def test_panel_never_applies(tmp_path: Path) -> None:
    t = tmp_path / "omega_engine_py" / "x"
    t.mkdir(parents=True)
    (t / "a.py").write_text("a=1\n", encoding="utf-8")
    rec = run_fixture_code_rust_panel(
        t, gateway=OearsLlmGateway.builtin(), route_resolver=DefaultStageRouteAdapter(),
    )
    assert rec.applied is False
    assert rec.claims_global_green is False


def test_software_plan_no_global_green(tmp_path: Path) -> None:
    t = tmp_path / "omega_engine" / "crates" / "z"
    t.mkdir(parents=True)
    (tmp_path / "omega_engine_py").mkdir(exist_ok=True)
    payload = plan_software(t, repo_root=tmp_path, carrier_port=DefaultPaperCarrierAdapter())
    assert payload["claims_global_green"] is False
    assert payload["authority_effect"] == "None"
