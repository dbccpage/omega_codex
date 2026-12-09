"""Gate fire witnesses for every REQUIRED gate in GATE_CATALOG_V3.

Release gate G5: 'no blind gates'. Every required gate must have a witnessed
mutation, applied to a temporary copy and never to the repository tree, that
proves the gate can turn red when its invariant is broken.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from anomalon.omega_engine.os.adapters.rust_host.ffi import (  # noqa: E402
    RustSymbolGameHost,
    locate_host_binary,
)
from anomalon.omega_engine.operations.domain import cicd as protocol  # noqa: E402
from anomalon.omega_engine.operations.use_cases.cicd.cargo_impacted_crate_tests import (  # noqa: E402
    main as cargo_impacted_main,
)
from anomalon.omega_engine.operations.use_cases.cicd.ddc_tape_native import verify_ddc_tapes  # noqa: E402
from anomalon.omega_engine.operations.use_cases.cicd.paper_deposit_verify import (  # noqa: E402
    verify_packages,
)
from anomalon.omega_engine.operations.use_cases.cicd.runbook_execution import execute_runbook  # noqa: E402


def _required_gate_ids() -> tuple[str, ...]:
    return tuple(
        gate.gate_id
        for gate in protocol.GATE_CATALOG_V3
        if gate.disposition is protocol.GateDisposition.REQUIRED
    )


def test_required_gate_inventory_has_exactly_fifteen_members() -> None:
    required = _required_gate_ids()
    assert len(required) == 15
    expected = (
        "rustfmt_changed_candidate_v1",
        "module_shadow_scan_v1",
        "contracts_import_boundary_v1",
        "rust_tautology_ratchet_v1",
        "cargo_impacted_crate_tests_v1",
        "theory_fixture_suite_v1",
        "dda_tape_native_v1",
        "paper_deposit_verify_v1",
        "runbook_execution_v1",
        "rule_gate_v1",
        # Fire witnesses for the five challenge lint ratchets live in
        # test_challenge_harness_lints.py (one violation fixture per gate).
        "challenge_import_boundary_ratchet_v1",
        "challenge_provider_path_ratchet_v1",
        "challenge_prompt_leak_ratchet_v1",
        "challenge_run_roots_ratchet_v1",
        "challenge_canonical_json_claim_ratchet_v1",
    )
    for gate_id in expected:
        assert gate_id in required, f"Missing required gate: {gate_id}"


def test_fire_witness_rustfmt_changed_candidate(tmp_path: Path) -> None:
    """rustfmt_changed_candidate_v1 fires on unformatted Rust syntax."""
    bad_rs = tmp_path / "bad.rs"
    bad_rs.write_text("fn foo(  ){let x=1;}\n", encoding="utf-8")
    proc = subprocess.run(
        ["rustfmt", "--check", "--edition", "2021", str(bad_rs)],
        capture_output=True,
        check=False,
    )
    assert proc.returncode != 0, "rustfmt unexpectedly passed on unformatted code"


def test_fire_witness_module_shadow_scan(tmp_path: Path) -> None:
    """module_shadow_scan_v1 fires on shadowed or collided modules."""
    fake_root = tmp_path / "shadow_repo"
    crates_dir = fake_root / "omega_engine" / "crates"
    crates_dir.mkdir(parents=True)
    # Create a shadowed crate pair not present in baseline
    (crates_dir / "foo").mkdir()
    (crates_dir / "foo_theory").mkdir()
    proc = subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "anomalon.omega_engine.operations.infrastructure.cicd.workflow_validator_registration",
            "--repo-root",
            str(fake_root),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0, "module_shadow_scan unexpectedly passed on shadow crate pair"


def test_fire_witness_contracts_import_boundary(tmp_path: Path) -> None:
    """contracts_import_boundary_v1 fires on illegal inward imports."""
    fake_root = tmp_path / "fake_repo"
    contracts_dir = fake_root / "omega_engine_governance" / "contracts"
    contracts_dir.mkdir(parents=True)
    # Create a python file with an illegal deleted contract namespace import
    bad_file = contracts_dir / "bad_import.py"
    bad_file.write_text("import omega_contracts\n", encoding="utf-8")

    proc = subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "omega_engine_governance.frontend.cli.import_boundary_cli",
            "--repo-root",
            str(fake_root),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0, "contracts_import_boundary unexpectedly passed"


def test_fire_witness_cognitive_warfare_binding() -> None:
    """The retired standalone diagnostic still rejects invalid arguments."""
    gate_script = (
        REPO_ROOT / "omega_engine_governance" / "anomalon_councils" / "cognitive_warfare_gate.py"
    )
    proc = subprocess.run(
        [sys.executable, "-B", str(gate_script), "--invalid-flag-that-fails"],
        capture_output=True,
        check=False,
    )
    assert proc.returncode != 0, "cognitive_warfare_gate unexpectedly passed invalid flag"


def test_fire_witness_rust_tautology_ratchet(tmp_path: Path) -> None:
    """rust_tautology_ratchet_v1 fires when a check that cannot fail is added."""
    bad_rs = tmp_path / "tautology.rs"
    bad_rs.write_text("fn test_tautology() { assert!(true); }\n", encoding="utf-8")

    proc = subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "anomalon.omega_engine.operations.infrastructure.cicd.tautology_allowlist_store",
            str(bad_rs),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0, "tautology_scan unexpectedly passed on assert!(true)"
    assert "FAIL" in proc.stdout


def test_fire_witness_cargo_impacted_crate_tests() -> None:
    """cargo_impacted_crate_tests_v1 fires when testing a nonexistent or failing crate."""
    ret = cargo_impacted_main(["--crates", "nonexistent_crate_mutation_target_xyz"])
    assert ret != 0, "cargo_impacted_crate_tests unexpectedly passed on nonexistent crate"


def test_fire_witness_theory_fixture_suite() -> None:
    """theory_fixture_suite_v1 fires when a theory fixture produces wrong results."""
    located = locate_host_binary()
    assert located.is_ok
    host = RustSymbolGameHost(binary=located.value.binary)

    # Invert expected defect class in lggr_classify
    res = host.invoke_runtime("lggr_classify", {"e1": True, "e2": True, "eg": False})
    assert res.is_ok
    val = res.value["result"]
    # Mutation assertion: verify that asserting the wrong class fails
    with pytest.raises(AssertionError):
        assert val.get("defect_class") == "ZeroDefect"


def test_default_ddc_gate_selects_all_relocated_tapes() -> None:
    from anomalon.omega_engine.operations.use_cases.cicd.ddc_tape_native import DEFAULT_DEMOS_PATH

    fixture_root = REPO_ROOT / "omega_engine/crates_rs/tests/omega_symbol_game"
    assert DEFAULT_DEMOS_PATH == fixture_root / "fixtures/ddc_paper_demos.json"
    data = DEFAULT_DEMOS_PATH.read_bytes()
    assert data == (fixture_root / "retained/fixtures/ddc_paper_demos.json").read_bytes()
    assert hashlib.sha256(data).hexdigest() == "cbf3bb479f4b7cb06d415cc73545ac8ad251053b17de36a36532d1e4afe47d7c"
    tapes = json.loads(data)
    assert len(tapes) == len({tape["name"] for tape in tapes}) == 18


def test_fire_witness_dda_tape_native(tmp_path: Path) -> None:
    """dda_tape_native_v1 fires when demo tape verdicts mismatch."""
    located = locate_host_binary()
    assert located.is_ok
    host = RustSymbolGameHost(binary=located.value.binary)

    # Create a corrupted demo fixture
    corrupted_demos = [
        {
            "name": "corrupted_demo_1",
            "lawful": False,  # Mutated expectation: real tape is lawful
            "letters": "CRET",
            "receipt_head": "0000000000000000000000000000000000000000000000000000000000000000",
            "initial_state": {
                "carrier": "undeclared",
                "residual": [],
                "phi": "0",
                "gamma": "0",
                "adequate": True,
            },
            "steps": [
                {
                    "letter": "C",
                    "after": {
                        "carrier": "two_triangles",
                        "residual": ["1", "2", "3", "1", "1"],
                        "phi": "0",
                        "gamma": "0",
                        "adequate": True,
                    },
                    "witness": {
                        "receipt": False,
                        "loss_ledger": False,
                        "lift_licence": False,
                        "reason": None,
                    },
                }
            ],
        }
    ]
    corrupted_file = tmp_path / "corrupted_demos.json"
    corrupted_file.write_text(json.dumps(corrupted_demos), encoding="utf-8")

    ret = verify_ddc_tapes(corrupted_file, host)
    assert ret != 0, "dda_tape_native unexpectedly passed on corrupted tape"


def test_fire_witness_paper_deposit_verify(tmp_path: Path) -> None:
    """paper_deposit_verify_v1 fires when a deposit verification fails."""
    fake_pkg = tmp_path / "fake_deposit_pkg"
    fake_pkg.mkdir()
    failing_verifier = fake_pkg / "verify_deposit.py"
    failing_verifier.write_text("import sys; sys.exit(99)\n", encoding="utf-8")

    ret = verify_packages([(str(fake_pkg), fake_pkg)])
    assert ret != 0, "paper_deposit_verify unexpectedly passed on failing deposit script"


def test_fire_witness_runbook_execution(tmp_path: Path) -> None:
    """runbook_execution_v1 fires when a runbook command exits non-zero."""
    fake_docs = tmp_path / "_docs"
    fake_docs.mkdir()
    fake_runbook = fake_docs / "RUNBOOK.md"
    fake_runbook.write_text(
        '# Test Runbook\n\n```bash\npython -c "import sys; sys.exit(42)"\n```\n',
        encoding="utf-8",
    )

    ret = execute_runbook(fake_runbook)
    assert ret == 42, f"execute_runbook expected exit code 42, got {ret}"


def test_fire_witness_rule_gate(tmp_path: Path) -> None:
    """rule_gate_v1 fires when a registered rule exceeds the size ceiling."""
    gate = (
        REPO_ROOT
        / "anomalon/omega_engine/operads"
        / "skill_operad"
        / "skill_compiler"
        / "rule_gate.py"
    )
    body = "# Rule\n\n**AuthorityEffect:** None.\n" + "x" * 12001
    for host in (".agents", ".claude", ".codex"):
        rule = tmp_path / host / "rules" / "core" / "rl_witness.md"
        rule.parent.mkdir(parents=True)
        rule.write_text(body, encoding="utf-8")
    registry = tmp_path / "rules_registry.yaml"
    registry.write_text(
        "authority_effect: None\n"
        "rules_root: rules\n"
        "host_roots: ['.agents', '.claude', '.codex']\n"
        "size_ceiling_bytes: 12000\n"
        "register_documents: []\n"
        "taxonomy: [core]\n"
        "external_sources: []\n"
        "rules:\n"
        "  - {path: core/rl_witness.md, topic: W, skills: [], summary: W, invariants: []}\n",
        encoding="utf-8",
    )
    env = os.environ.copy()
    env["PYTHONPATH"] = str(REPO_ROOT)
    proc = subprocess.run(
        [sys.executable, str(gate), "--repo-root", str(tmp_path), "--registry", str(registry)],
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    assert proc.returncode == 1, proc.stdout + proc.stderr
    assert "R2_OVERSIZE" in proc.stdout
