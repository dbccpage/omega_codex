"""SCALE-006 S1 — CODE_STAGE_PIPELINE + software profile + plan."""

from __future__ import annotations

import ast
import hashlib
import importlib
import json
from pathlib import Path

import pytest

from omega_engine_woland.domain.research.paper_run_graph import PaperRunGraphError
from omega_engine_woland.domain.research.stage_spec import (
    CODE_PANEL_DEFAULT_STAGE_ID,
    CODE_STAGE_PIPELINE,
    code_catalog,
)
from omega_engine_woland.infrastructure.research.carrier_adapter import (
    DefaultPaperCarrierAdapter,
    list_program_ids,
    load_program_profile,
    resolve_program_id,
)
from omega_engine_woland.use_cases.research.code_plan import plan_software
from omega_engine_woland.use_cases.research.stage_driver import (
    get_code_stage,
    get_stage,
)


def test_code_stage_pipeline_has_seven_default_stages() -> None:
    ids = [s.stage_id for s in CODE_STAGE_PIPELINE]
    assert ids[0] == "code_stage_0_lint"
    assert ids[1] == "code_stage_1_rust_propose"
    assert "code_stage_omega_omc" in ids
    assert len(CODE_STAGE_PIPELINE) == 7
    assert all(s.to_dict()["authority_effect"] == "None" for s in CODE_STAGE_PIPELINE)


def test_get_stage_resolves_code_and_paper() -> None:
    assert get_stage("stage_1_improver").skill_id == "paper-improver"
    assert get_code_stage("code_stage_1_rust_propose").skill_id == (
        "techne-code-rust-principal-developer"
    )
    assert get_stage("code_stage_3_soviet_inspect").skill_id == (
        "techne-code-soviet-inspector"
    )


def test_software_profile_loads() -> None:
    assert "software" in list_program_ids()
    p = load_program_profile("software")
    assert p.id == "software"
    assert p.authority_effect == "None"
    assert "omega_engine/crates" in p.estate_paths
    assert resolve_program_id("rip-code") == "software"
    assert resolve_program_id("odasds") == "software"


def test_plan_software_on_omega_engine_py(tmp_path: Path) -> None:
    # portable estate layout
    root = tmp_path / "omega_engine_py" / "pkg"
    root.mkdir(parents=True)
    (root / "mod.py").write_text("x=1\n", encoding="utf-8")
    repo = tmp_path
    (repo / "omega_engine").mkdir()
    payload = plan_software(
        root, repo_root=repo, enforce_estate=True, carrier_port=DefaultPaperCarrierAdapter(),
    )
    plan = payload["plan"]
    assert plan["program_id"] == "software"
    assert plan["authority_effect"] == "None"
    assert plan["claims_global_green"] is False
    assert "code_stage_1_rust_propose" in plan["required_stage_ids"]
    assert plan["skipped_stage_ids"] == []
    assert len(plan["stage_catalog"]) == 7


def test_plan_software_estate_gate(tmp_path: Path) -> None:
    outsider = tmp_path / "not_estate_anywhere_xyz"
    outsider.mkdir()
    with pytest.raises(PaperRunGraphError, match="estate path gate"):
        plan_software(
            outsider, enforce_estate=True, repo_root=tmp_path,
            carrier_port=DefaultPaperCarrierAdapter(),
        )


def test_code_catalog_rows() -> None:
    rows = code_catalog()
    assert len(rows) == 7
    assert rows[0]["stage_id"] == "code_stage_0_lint"


def test_code_catalog_preserves_all_seven_predecessor_rows() -> None:
    """Bind every serialized catalog field to the fd33ebef predecessor.

    This pins stage metadata and ordering, not execution or release authority.
    """
    rows = code_catalog()
    assert [row["stage_id"] for row in rows] == [
        "code_stage_0_lint",
        "code_stage_1_rust_propose",
        "code_stage_2_python_propose",
        "code_stage_3_soviet_inspect",
        "code_stage_4_parity_manager",
        "code_stage_5_contracts_adversary",
        "code_stage_omega_omc",
    ]
    assert [row["order"] for row in rows] == list(range(7))
    canonical = json.dumps(
        rows, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    assert hashlib.sha256(canonical).hexdigest() == (
        "6e078c24fbf1d21678f287db3fb83416f9629408b036feae3079974296e21942"
    )
    assert CODE_PANEL_DEFAULT_STAGE_ID == "code_stage_1_rust_propose"


def _outer_layer_imports(source: str) -> list[str]:
    """Inspect imports, including relative and from-parent outer-layer names."""
    outer = {"use_cases", "infrastructure", "controllers", "entrypoints", "frontend"}
    findings = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Import):
            names = [alias.name for alias in node.names]
        elif isinstance(node, ast.ImportFrom):
            parent = "." * node.level + (node.module or "")
            names = [parent, *(f"{parent}.{alias.name}" for alias in node.names)]
        else:
            continue
        for name in names:
            if outer.intersection(name.split(".")):
                findings.append(name)
                break
    return findings


def test_code_plan_and_stage_catalog_have_no_outer_layer_imports() -> None:
    """The software plan model and stage catalog import no outer layers."""
    subjects = {
        "omega_engine_woland.domain.research.code_plan": "CodeRunPlan",
        "omega_engine_woland.domain.research.stage_spec": "code_catalog",
    }
    examined = []
    for name, callable_name in subjects.items():
        module = importlib.import_module(name)
        assert callable(getattr(module, callable_name))
        source = Path(module.__file__).read_text(encoding="utf-8")
        assert _outer_layer_imports(source) == [], name
        examined.append(module.__name__)
    assert examined == list(subjects), "both declared domain subjects must be reached"
    assert not hasattr(importlib.import_module("omega_engine_woland.domain.research.code_plan"), "plan_software")
    profile = importlib.import_module("omega_engine_woland.domain.research.program_profile")
    assert not hasattr(profile, "load_program_profile")
    assert not hasattr(profile, "plan_with_program")


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        (
            "from omega_engine_woland.use_cases.research.stage_driver import StageDriver",
            "omega_engine_woland.use_cases.research.stage_driver",
        ),
        (
            "import omega_engine_woland.infrastructure.research.stage_routes",
            "omega_engine_woland.infrastructure.research.stage_routes",
        ),
        ("from ..use_cases import stage_driver", "..use_cases"),
        (
            "from omega_engine_woland import infrastructure",
            "omega_engine_woland.infrastructure",
        ),
    ],
)
def test_domain_import_guard_detects_real_outer_layer_imports(source, expected):
    assert _outer_layer_imports(source) == [expected]
    assert _outer_layer_imports(f"# Historical import: {source}\n") == []


def test_stage_driver_has_no_code_catalog_compatibility_exports() -> None:
    driver = importlib.import_module(
        "omega_engine_woland.use_cases.research.stage_driver"
    )
    assert callable(driver.get_code_stage)
    assert not hasattr(driver, "code_catalog")
    assert not hasattr(driver, "CODE_PANEL_DEFAULT_STAGE_ID")
