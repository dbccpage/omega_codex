"""Coordinator output roots follow the script checkout, not the launch directory."""

from __future__ import annotations

import importlib.util
import os
import sys
import uuid
from pathlib import Path

import pytest

COORDINATORS = ("run_mub6_coordinator", "run_quantum_rsi_coordinator")


def source_root():
    for parent in Path(__file__).resolve().parents:
        if (parent / "scripts/run_mub6_coordinator.py").is_file():
            return parent
    raise RuntimeError("coordinator sources not found")


def load_module(path):
    name = "coordinator_checkout_" + uuid.uuid4().hex
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return name, module


@pytest.fixture(params=COORDINATORS, ids=("mub6", "rsi"))
def coordinator(request):
    name, module = load_module(source_root() / "scripts" / f"{request.param}.py")
    try:
        yield module
    finally:
        del sys.modules[name]


def test_launch_from_another_directory_does_not_bind_cwd(coordinator, tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("ANTHROPIC_API_KEY", raising=False)
    monkeypatch.setenv("OMEGA_CREDENTIAL_DISCOVERY", "off")
    checkout = coordinator.script_checkout()
    bound = coordinator.resolve_output_dir(checkout, coordinator.DEFAULT_OUTPUT_DIR)
    assert checkout == Path(coordinator.__file__).resolve().parents[1]
    assert bound.is_absolute()
    assert bound.is_relative_to(checkout)
    assert not bound.is_relative_to(tmp_path)
    assert "omega_engine_atlas/prompts" in bound.as_posix()
    assert bound.name == "outputs"
    assert "Path.cwd()" not in Path(coordinator.__file__).read_text(encoding="utf-8")
    assert not (tmp_path / "omega_engine_atlas").exists()

    prior = tmp_path / "prior.md"
    prior.write_text("Synthetic prior answer.", encoding="utf-8")
    if "mub6" in Path(coordinator.__file__).name:
        argv = ["coordinator", "--continue-from", str(prior)]
    else:
        argv = ["coordinator", "--round", "1"]
    monkeypatch.setattr(sys, "argv", argv)
    with pytest.raises(SystemExit) as stopped:
        coordinator.main()
    assert stopped.value.code == 1
    assert not (tmp_path / "omega_engine_atlas").exists()
    assert os.environ.get("ANTHROPIC_API_KEY") is None


@pytest.mark.parametrize("name", COORDINATORS)
def test_checkout_helpers_are_defined_exactly_once(name):
    import ast

    tree = ast.parse((source_root() / "scripts" / f"{name}.py").read_text(encoding="utf-8"))
    names = [node.name for node in tree.body if isinstance(node, ast.FunctionDef)]
    assert names.count("script_checkout") == 1
    assert names.count("resolve_output_dir") == 1
