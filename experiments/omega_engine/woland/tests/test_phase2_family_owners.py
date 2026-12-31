"""Live owners for P2-E12 through P2-E19. AuthorityEffect: None.

W-026 and W-029 stay unregistered. research_engine.route() is not called.
The 19L57G1 vendor is not cloned. Deleted archives are not restored.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[4]
MOSCOW = Path(__file__).resolve().parents[1]
LEDGER = MOSCOW / "analyze_routine" / "WOLAND_RETINUE_DONE.md"
RECEIPTS = MOSCOW / "analyze_routine"

PFP_CHILDREN = (
    "controllers",
    "convergence",
    "documentation",
    "documentation_integrity",
    "domain",
    "entrypoints",
    "experiments",
    "fixtures",
    "infrastructure",
    "packet_schemas",
    "regimes",
    "scripts",
    "tests",
    "type_register",
    "use_cases",
    "workflows",
)
SYMBOL_CHILDREN = (
    "workflows",
    "dag",
    "pfp",
    "operads",
    "pfp_lab",
    "_images",
    "tests",
    "pfp_core",
    "pfp_data",
    "lggr",
    "contracts",
)
IC_AGENCIES = (
    "cia",
    "darpa",
    "dea",
    "dhs",
    "dia",
    "dod",
    "doe",
    "ncpc",
    "ncsc",
    "nctc",
    "nro",
    "nsa",
    "odni",
    "treasury",
    "woland",
)


def test_p2_e12_maps_live_application_surfaces(monkeypatch: pytest.MonkeyPatch) -> None:
    """The three application surfaces stay on the live package. No W-026 row is added."""
    apps = ROOT / "omega_engine_applications"
    assert (apps / "anomalon_web").is_dir()
    bench = apps / "prompt_workbench_bench"
    assert (bench / "test_bench.py").is_file()
    assert (bench / "test_capsules.py").is_file()
    assert (bench / "test_hard.py").is_file()
    assert (apps / "tests" / "test_wdp_product_frames.py").is_file()
    assert (apps / "wdp_products").is_dir()
    assert not (MOSCOW / "applications").exists()
    ledger = LEDGER.read_text(encoding="utf-8")
    assert "| W-026 | Moscow `applications` family | assessed; existing application suites; no registered retinue test |" in ledger

    monkeypatch.syspath_prepend(str(ROOT))
    from omega_engine_applications.wdp_products.kernel.contracts import CheckReceipt
    from omega_engine_applications.wdp_products.p1_abstention_governor.contracts import (
        TerminationLabel,
        derive_label,
    )

    digest = "0" * 64
    refused = CheckReceipt(
        accepted=False,
        model_digest=digest,
        certificate_digest=digest,
        failures=("replay mismatch",),
    )
    assert refused.authority_effect == "None"
    label = derive_label(refused, "1/1", task_admits_impossibility=False)
    assert label is TerminationLabel.REFUSED_CERTIFICATE
    assert label is not TerminationLabel.RESOLVED_WITHIN_BUDGET


def test_p2_e13_ic_warehouse_stays_custody() -> None:
    """The agents/_ic warehouse is absent. No W-029 row is added and nothing is restored."""
    assert not (MOSCOW / "agents").exists()
    for agency in IC_AGENCIES:
        assert not (MOSCOW / "agents" / "_ic" / agency).exists()
    ledger = LEDGER.read_text(encoding="utf-8")
    assert "agents/_ic/" in ledger
    assert "| W-029 | Moscow `agents` family | assessed; `_ic` input warehouse; no registered retinue test |" in ledger


def test_p2_e14_parent_names_pfp_children_and_does_not_route() -> None:
    """omega_engine_pfp owns the census children. route() stays unexecuted."""
    pfp = ROOT / "omega_engine_pfp"
    for name in PFP_CHILDREN:
        assert (pfp / name).is_dir(), name
    assert not (MOSCOW / "pfp").exists()
    stage = pfp / "infrastructure" / "level_engine" / "host" / "research_engine" / "stage.py"
    text = stage.read_text(encoding="utf-8")
    assert "def route(" in text
    assert "AuthorityEffect: None" in text
    assert "omega_engine_pfp.infrastructure.level_engine.host.research_engine.stage" not in sys.modules
    assert not (ROOT / "vendor" / "19L57G1").exists()


def test_p2_e15_parent_names_symbol_game_crate() -> None:
    """The live crate is src/omega_engine/symbol_game. The Moscow tree is not restored."""
    crate = ROOT / "src" / "omega_engine" / "symbol_game"
    assert (crate / "Cargo.toml").is_file()
    assert (crate / "src").is_dir()
    assert not (MOSCOW / "symbol_game").exists()
    for name in SYMBOL_CHILDREN:
        assert not (MOSCOW / "symbol_game" / name).exists()
    tower = MOSCOW / "symbol_game" / "pfp" / "domain" / "tower"
    assert not tower.exists()


def test_p2_e16_archive_absence_matches_receipts() -> None:
    """The three deletion receipts still name trees that are not in git."""
    archive = MOSCOW / "_archive"
    assert not archive.exists()
    record = json.loads(
        (MOSCOW / "analyze_routine" / "phase2" / "records" / "p2_e16.jsonl")
        .read_text(encoding="utf-8")
        .splitlines()[0]
    )
    assert record["disposition"] == "DROP"
    assert record["path"] == "experiments/anomalon/omega_engine_moscow/_archive"
    assert "#1335" in record["what"]
    assert "#1336" in record["what"]
    assert "#1337" in record["what"]

    wave0 = json.loads((RECEIPTS / "w-000-receipt.json").read_text(encoding="utf-8"))
    versions = json.loads((RECEIPTS / "w-001-v012-archive.json").read_text(encoding="utf-8"))
    roadmap = json.loads((RECEIPTS / "w-014-archive.json").read_text(encoding="utf-8"))
    assert wave0["authority_effect"] == "None"
    assert wave0["w_run_certificate"] is False
    assert versions["w_run_certificate"] is False
    assert roadmap["w_run_certificate"] is False
    assert versions["to"] == "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012"
    assert roadmap["to"] == "experiments/anomalon/omega_engine_moscow/_archive/woland_versions"
    assert not (ROOT / versions["to"]).exists()
    assert not (ROOT / roadmap["to"]).exists()
    assert not (archive / "wave0_v13").exists()
    ledger = LEDGER.read_text(encoding="utf-8")
    assert "#1335" in ledger
    assert "#1336" in ledger
    assert "#1337" in ledger
    assert "This note is not a PASS." in ledger


def test_p2_e17_operad_crate_has_no_external_caller() -> None:
    """PORT only where a caller exists. These seven files have none outside the crate."""
    crate = ROOT / "code" / "rust" / "omega_engine" / "moscow" / "operads"
    relatives = (
        "Cargo.toml",
        "src/lib.rs",
        "src/parity.rs",
        "src/subcolours.rs",
        "src/woland_swarm_operad.rs",
        "tests/parity_vectors.rs",
        "tests/woland_swarm_operad.rs",
    )
    for relative in relatives:
        assert (crate / relative).is_file(), relative
    completed = subprocess.run(
        ["git", "grep", "-l", "omega_moscow_operads", "--", "*.rs", "*.toml"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr
    hits = [line.strip().replace("\\", "/") for line in completed.stdout.splitlines() if line.strip()]
    assert hits
    prefix = "code/rust/omega_engine/moscow/operads/"
    assert all(hit.startswith(prefix) for hit in hits), hits


def test_p2_e18_tape_rules_compile_and_refuse_drift(tmp_path: Path) -> None:
    """The cited port is code/rust/wdp/ddc/tape_rules.rs. Authority stays None."""
    source = ROOT / "code" / "rust" / "wdp" / "ddc" / "tape_rules.rs"
    text = source.read_text(encoding="utf-8")
    assert 'CANONICAL_LETTERS: [&str; 8] = ["E", "R", "C", "I", "Λ", "D", "M", "T"]' in text
    assert "AuthorityEffect: None." in text
    caller = (ROOT / "src" / "omega_engine" / "woland" / "stage" / "ddc.rs").read_text(encoding="utf-8")
    assert "use wdp::ddc::ddc_alphabet::DdcOp;" in caller
    assert 'fn none() -> String {\n    "None".into()\n}' in caller
    binary = tmp_path / "tape_rules_test.exe"
    compiled = subprocess.run(
        ["rustc", "--test", str(source), "-o", str(binary)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert compiled.returncode == 0, compiled.stderr
    ran = subprocess.run([str(binary)], capture_output=True, text=True, check=False)
    assert ran.returncode == 0, ran.stdout + ran.stderr
    assert re.search(r"test result: ok\. [1-9]\d* passed; 0 failed; 0 ignored;", ran.stdout), ran.stdout


def test_p2_e19_sandbox_refuses_and_symbol_host_mints_nothing(tmp_path: Path) -> None:
    """Sandbox stays fail-closed. The symbol host ceiling stays None."""
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(tmp_path / "target")
    sandbox = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(ROOT / "code" / "rust" / "Cargo.toml"),
            "-p",
            "omega_sandbox",
            "--test",
            "hostile_scripts",
            "unavailable_platform_isolation_refuses_before_command_execution",
            "--",
            "--exact",
        ],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert sandbox.returncode == 0, sandbox.stdout + sandbox.stderr
    assert "test result: ok. 1 passed; 0 failed; 0 ignored;" in sandbox.stdout, sandbox.stdout
    host = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(ROOT / "code" / "rust" / "Cargo.toml"),
            "-p",
            "engine_symbol_host_runtime",
            "--lib",
            "p2_e19_ceiling::symbol_host_authority_effect_stays_none",
            "--",
            "--exact",
        ],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert host.returncode == 0, host.stdout + host.stderr
    assert "test result: ok. 1 passed; 0 failed; 0 ignored;" in host.stdout, host.stdout
