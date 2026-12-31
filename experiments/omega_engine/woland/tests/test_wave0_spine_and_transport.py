"""Wave 0 checks for the live spine lock and the live OpenRouter transport.

AuthorityEffect: None.

The lock and the design map keep their historical location strings. This module
reads those documents from their current paths and does not restore deleted files.
"""

from __future__ import annotations

import ast
import importlib
import importlib.util
import json
import pathlib
import sys
import types

import pytest
import yaml

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
MOSCOW_DIR = REPO_ROOT / "experiments" / "anomalon" / "omega_engine_moscow"
LOCK_PATH = MOSCOW_DIR / "wave0_spine_lock.json"
MAP_PATH = MOSCOW_DIR / "design_file_map.yaml"
TRANSPORT_PATH = (
    MOSCOW_DIR
    / "woland"
    / "anomalon_main"
    / "infrastructure"
    / "live_openrouter_transport.py"
)
PFP_RUNTIME_PATH = (
    MOSCOW_DIR
    / "pfp"
    / "anomalon_main"
    / "domain"
    / "bounded_contexts"
    / "verification"
    / "contracts"
    / "pfp_runtime.py"
)
HISTORICAL_INVENTORY = "code/rust/anomalon/inventory.tsv"
HISTORICAL_TRANSPORT = (
    "experiments/pfp/ops/adversary/infrastructure/live_openrouter_transport.py"
)
HISTORICAL_RUNTIME = "experiments/pfp/pfp/domain/contracts/pfp_runtime.py"
LIVE_IMPORT_MODULE = (
    "omega_engine_pfp.domain.bounded_contexts.verification.contracts.pfp_runtime"
)
CATALOG_SECTIONS = (
    "moscow_top_level_plans",
    "moscow_component_designs",
    "wave1_decomposition_artifacts",
    "rust_copy_inventory",
    "related_upstream_design_docs",
)
MUST_RESOLVE = (
    "experiments/anomalon/README.md",
    "experiments/anomalon/MOSCOW_SYSTEM_MAP.md",
    "experiments/anomalon/PHASE2_RESEARCH_DESIGN.md",
    "experiments/anomalon/EXTERNAL_OPPOSITION_REVIEW.md",
    "experiments/anomalon/MASTER_FILE_LIST.tsv",
    "experiments/anomalon/DESIGN_FILE_MAP.yaml",
    "experiments/anomalon/wave0_spine_lock.json",
    "experiments/anomalon/tests/test_wave0_spine_and_transport.py",
    "experiments/anomalon/omega_engine_moscow/WOLAND_RETINUE_V01_OUTLINE.md",
    "experiments/anomalon/omega_engine_moscow/WOLAND_CRATE_BOUNDARY_REVIEW.md",
    "experiments/anomalon/omega_engine_moscow/woland_v0001/contracts.py",
    "experiments/anomalon/omega_engine_moscow/operads/contracts.py",
    "experiments/anomalon/omega_engine_moscow/eis/contracts.py",
    "experiments/anomalon/omega_engine_moscow/cogops/contracts.py",
    "experiments/anomalon/omega_engine_os/contracts.py",
)
_PACKAGE_ALIASES = {
    "governance": "govt",
    "operating_system": "os",
}


def _resolve_catalog_location(location: str) -> pathlib.Path | None:
    """Return the live file for a catalog location, or None when it is historical."""
    recorded = REPO_ROOT / location
    if recorded.is_file():
        return recorded
    prefix = "experiments/anomalon/"
    if not location.startswith(prefix):
        return None
    tail = location[len(prefix):]
    if tail.startswith("omega_engine_moscow/") or tail.startswith("omega_engine_os/"):
        return None
    moved = MOSCOW_DIR / tail
    if moved.is_file():
        return moved
    return None


class _PackageStubLoader:
    def create_module(self, spec):  # noqa: ANN001
        return sys.modules.get(spec.name)

    def exec_module(self, module) -> None:  # noqa: ANN001
        return None


class _RenamedPackageFinder:
    """Bind omega_engine_* names onto the directories that hold those modules.

    Package ``__init__`` modules are not executed. The transport file and the
    modules it imports are the files on disk.
    """

    def __init__(self) -> None:
        self._roots: dict[str, pathlib.Path] = {}

    def _bind(self, package_name: str) -> bool:
        if package_name in self._roots:
            return True
        short = package_name.removeprefix("omega_engine_")
        folder = _PACKAGE_ALIASES.get(short, short)
        candidates = (
            MOSCOW_DIR / folder / "anomalon_main",
            MOSCOW_DIR / folder,
        )
        for candidate in candidates:
            if (candidate / "__init__.py").is_file():
                self._roots[package_name] = candidate
                package = types.ModuleType(package_name)
                package.__path__ = [str(candidate)]
                package.__package__ = package_name
                package.__file__ = str(candidate / "__init__.py")
                sys.modules[package_name] = package
                return True
        return False

    def find_spec(self, fullname, path, target=None):  # noqa: ANN001
        top = fullname.split(".", 1)[0]
        if not top.startswith("omega_engine_"):
            return None
        if top not in self._roots and not self._bind(top):
            return None
        base = self._roots[top]
        if fullname == top:
            return importlib.util.spec_from_loader(
                fullname,
                _PackageStubLoader(),
                origin=str(base / "__init__.py"),
            )
        parts = fullname.split(".")[1:]
        package_dir = base.joinpath(*parts)
        module_file = package_dir.with_suffix(".py")
        init_file = package_dir / "__init__.py"
        if package_dir.is_dir() and init_file.is_file():
            return importlib.util.spec_from_file_location(
                fullname,
                init_file,
                submodule_search_locations=[str(package_dir)],
            )
        if module_file.is_file():
            return importlib.util.spec_from_file_location(fullname, module_file)
        return None


def test_wave0_spine_lock_schema_and_inventory() -> None:
    lock = json.loads(LOCK_PATH.read_text(encoding="utf-8"))
    assert lock["schema_version"] == "moscow.wave0_spine_lock.v1"
    assert lock["authority_effect"] == "None"
    assert set(lock["locked_blockers"].keys()) == {"D-wo_005-1", "W-02", "W-03"}
    for blocker in lock["locked_blockers"].values():
        assert blocker["status"] == "LOCKED"
    assert lock["observed_commits"]["rust_copy_inventory_files"] == 1232

    historical = lock["locked_blockers"]["W-03"]["live_openrouter_transport_line_9"]
    codex_record = historical["omega_codex_1"]
    assert codex_record["file"] == HISTORICAL_TRANSPORT
    assert codex_record["line"] == 9
    assert codex_record["import_statement"] == (
        "from pfp.domain.contracts.pfp_runtime import PfpPrompt, PfpTaskPrompt"
    )
    assert codex_record["resolution"] == "RESOLVED_ON_DISK"
    assert codex_record["target"] == HISTORICAL_RUNTIME
    assert not (REPO_ROOT / HISTORICAL_INVENTORY).is_file()
    assert not (REPO_ROOT / HISTORICAL_TRANSPORT).is_file()
    assert not (REPO_ROOT / HISTORICAL_RUNTIME).is_file()

    file_map = yaml.safe_load(MAP_PATH.read_text(encoding="utf-8"))
    assert file_map["schema_version"] == "moscow.design_file_map.v1"
    assert file_map["authority_effect"] == "None"
    locations = []
    for section in CATALOG_SECTIONS:
        for entry in file_map[section]:
            assert entry["location"]
            locations.append(entry["location"])
    assert HISTORICAL_INVENTORY in locations
    for location in MUST_RESOLVE:
        assert location in locations
        assert _resolve_catalog_location(location) is not None, location
    assert _resolve_catalog_location(HISTORICAL_INVENTORY) is None


def test_live_openrouter_transport_static_import_target_exists_on_disk() -> None:
    tree = ast.parse(TRANSPORT_PATH.read_text(encoding="utf-8"))
    prompt_imports = [
        node
        for node in tree.body
        if isinstance(node, ast.ImportFrom)
        and {alias.name for alias in node.names} == {"PfpPrompt", "PfpTaskPrompt"}
    ]
    assert len(prompt_imports) == 1
    imp = prompt_imports[0]
    assert imp.module == LIVE_IMPORT_MODULE

    runtime_tree = ast.parse(PFP_RUNTIME_PATH.read_text(encoding="utf-8"))
    defined_classes = {
        node.name for node in runtime_tree.body if isinstance(node, ast.ClassDef)
    }
    assert {"PfpPrompt", "PfpTaskPrompt"} <= defined_classes


def test_live_openrouter_transport_import_and_fail_closed_guards() -> None:
    sys.meta_path.insert(0, _RenamedPackageFinder())
    transport_module = importlib.import_module(
        "omega_engine_woland.infrastructure.live_openrouter_transport"
    )
    LiveOpenRouterSymbolGameTransport = (
        transport_module.LiveOpenRouterSymbolGameTransport
    )
    from omega_engine_pfp.infrastructure.estimated_gateway import DurableRunGateway
    from omega_engine_pfp.infrastructure.seat_transport.transport import (
        SYMBOL_GAME_PROTOCOL_V2,
    )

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
