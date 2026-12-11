"""Wave 0 verification tests for wave0_spine_lock.json and live_openrouter_transport.py.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import csv
import json
import pathlib
import sys

import pytest
import yaml

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
ANOMALON_DIR = REPO_ROOT / "experiments" / "anomalon"
LOCK_PATH = ANOMALON_DIR / "wave0_spine_lock.json"
MAP_PATH = ANOMALON_DIR / "DESIGN_FILE_MAP.yaml"
INVENTORY_PATH = REPO_ROOT / "code" / "rust" / "anomalon" / "inventory.tsv"
TRANSPORT_PATH = (
    REPO_ROOT
    / "experiments"
    / "pfp"
    / "ops"
    / "adversary"
    / "infrastructure"
    / "live_openrouter_transport.py"
)
PFP_RUNTIME_PATH = (
    REPO_ROOT
    / "experiments"
    / "pfp"
    / "pfp"
    / "domain"
    / "contracts"
    / "pfp_runtime.py"
)


def _ensure_pfp_paths() -> None:
    pfp_root = str(REPO_ROOT / "experiments" / "pfp")
    ops_root = str(REPO_ROOT / "experiments" / "pfp" / "ops")
    for p in (ops_root, pfp_root):
        if p not in sys.path:
            sys.path.insert(0, p)


def test_wave0_spine_lock_schema_and_inventory() -> None:
    lock = json.loads(LOCK_PATH.read_text(encoding="utf-8"))
    assert lock["schema_version"] == "moscow.wave0_spine_lock.v1"
    assert lock["authority_effect"] == "None"
    assert set(lock["locked_blockers"].keys()) == {"D-wo_005-1", "W-02", "W-03"}
    for blocker in lock["locked_blockers"].values():
        assert blocker["status"] == "LOCKED"
    assert lock["observed_commits"]["rust_copy_inventory_files"] == 1232

    with INVENTORY_PATH.open("r", encoding="utf-8", newline="") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    assert len(rows) == 1232

    file_map = yaml.safe_load(MAP_PATH.read_text(encoding="utf-8"))
    for section in (
        "moscow_top_level_plans",
        "moscow_component_designs",
        "wave1_decomposition_artifacts",
        "rust_copy_inventory",
        "related_upstream_design_docs",
    ):
        for entry in file_map[section]:
            assert (REPO_ROOT / entry["location"]).is_file(), entry["location"]


def test_live_openrouter_transport_static_import_target_exists_on_disk() -> None:
    tree = ast.parse(TRANSPORT_PATH.read_text(encoding="utf-8"))
    line9_imports = [
        node
        for node in tree.body
        if isinstance(node, ast.ImportFrom) and node.lineno == 9
    ]
    assert len(line9_imports) == 1
    imp = line9_imports[0]
    assert imp.module == "pfp.domain.contracts.pfp_runtime"
    assert {alias.name for alias in imp.names} == {"PfpPrompt", "PfpTaskPrompt"}

    runtime_tree = ast.parse(PFP_RUNTIME_PATH.read_text(encoding="utf-8"))
    defined_classes = {
        node.name for node in runtime_tree.body if isinstance(node, ast.ClassDef)
    }
    assert {"PfpPrompt", "PfpTaskPrompt"} <= defined_classes


def test_live_openrouter_transport_import_and_fail_closed_guards() -> None:
    _ensure_pfp_paths()
    from adversary.infrastructure.live_openrouter_transport import (
        LiveOpenRouterSymbolGameTransport,
    )
    from pfp.infrastructure.estimated_gateway import DurableRunGateway
    from pfp.infrastructure.seat_transport.transport import SYMBOL_GAME_PROTOCOL_V2

    from types import SimpleNamespace

    class _StubDurableGateway(DurableRunGateway):
        def __init__(self) -> None:
            self.model = "test-model"
            self.max_output_tokens = 256
            self.gateway = SimpleNamespace(default_model="test-model")

    assert LiveOpenRouterSymbolGameTransport.protocol_id == SYMBOL_GAME_PROTOCOL_V2

    with pytest.raises(ValueError, match="ACCOUNTED_PFP_GATEWAY_REQUIRED"):
        LiveOpenRouterSymbolGameTransport(gateway=None)

    stub = _StubDurableGateway()
    with pytest.raises(ValueError, match="CREDENTIALS_BELONG_TO_ACCOUNTED_GATEWAY"):
        LiveOpenRouterSymbolGameTransport(gateway=stub, api_key="sk-test")

    transport = LiveOpenRouterSymbolGameTransport(gateway=stub)
    with pytest.raises(ValueError, match="LEGACY_SEAT_TRANSPORT_RETIRED"):
        transport(object())

    with pytest.raises(ValueError, match="PFP_TASK_INPUT_REQUIRED"):
        transport.complete("sys", "{}")
