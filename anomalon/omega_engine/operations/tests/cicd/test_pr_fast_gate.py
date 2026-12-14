"""Tests for the rule-gate check of the fast PR gate.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from subprocess import CompletedProcess

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import pr_fast_gate


def _repo_root() -> Path:
    here = Path(__file__).resolve()
    for candidate in (here, *here.parents):
        if (candidate / ".git").exists() and (candidate / ".agents").is_dir():
            return candidate
    raise RuntimeError(f"no repository root with .git and .agents above {here}")


REPO_ROOT = _repo_root()


def test_ruff_nonzero_without_output_still_fails(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(pr_fast_gate.subprocess, "run", lambda *args, **kwargs: CompletedProcess(args, 1, "", ""))
    result = pr_fast_gate.check_ruff(REPO_ROOT, ["example.py"])
    assert result.status == "FAIL"
    assert "without diagnostics" in result.details[0]


@pytest.mark.parametrize(
    "path",
    [
        ".agents/rules/core/rl_rules_as_code_registry.md",
        ".claude/rules/git/rl_pr_scope_and_branch_diff_audit.md",
        ".agents/registry/rule-core-composition.md",
        ".claude/AGENTS.md",
        "AGENTS.md",
        "GEMINI.md",
        "anomalon/omega_engine/operads/skill_operad/yaml/rules_registry.yaml",
        "anomalon/omega_engine/operads/skill_operad/skill_compiler/rule_scope.py",
    ],
)
def test_rule_files_trigger_the_gate(path: str) -> None:
    assert pr_fast_gate.RULE_GATE_TRIGGER.match(path)


@pytest.mark.parametrize(
    "path",
    [
        ".agents/skills/woland/SKILL.md",
        "anomalon/omega_engine/operads/skill_operad/yaml/other.yaml",
        "docs/AGENTS.md.bak",
        "README.md",
    ],
)
def test_other_files_do_not_trigger_the_gate(path: str) -> None:
    assert not pr_fast_gate.RULE_GATE_TRIGGER.match(path)


def test_untouched_rules_are_not_checked() -> None:
    result = pr_fast_gate.check_rule_gate(REPO_ROOT, ["README.md"])
    assert result.status == "NOT_CHECKED"


def test_rule_gate_passes_on_the_tree() -> None:
    result = pr_fast_gate.check_rule_gate(REPO_ROOT, ["AGENTS.md"])
    assert result.status == "PASS", result.details


def test_rule_gate_fails_on_a_root_without_the_register(tmp_path: Path) -> None:
    """The gate itself must run against the foreign root and refuse it, not fail to import."""
    result = pr_fast_gate.check_rule_gate(tmp_path, [".codex/rules/git/rl_pr_scope_and_branch_diff_audit.md"])
    assert result.status == "FAIL"
    assert any("R8_REGISTER_MISSING" in line for line in result.details), result.details
    assert not any("No module named" in line for line in result.details), result.details


@pytest.mark.parametrize(
    ("path", "fires"),
    [
        ("anomalon/omega_engine/operads/skill_operad/yaml/op_inventory.yaml", True),
        ("anomalon/omega_engine/operads/skill_operad/json/operad_signature.json", True),
        ("anomalon/omega_engine/operads/skill_operad/skill_compiler/op_inventory.py", True),
        ("anomalon/omega_engine/operads/skill_operad/domain/planar.py", True),
        ("anomalon/omega_engine/operads/skill_operad/yaml/rules_registry.yaml", False),
        ("README.md", False),
    ],
)
def test_op_inventory_trigger(path: str, fires: bool) -> None:
    assert bool(pr_fast_gate.OP_INVENTORY_TRIGGER.match(path)) is fires


def test_op_inventory_passes_on_the_tree() -> None:
    result = pr_fast_gate.check_op_inventory(
        REPO_ROOT, ["anomalon/omega_engine/operads/skill_operad/yaml/op_inventory.yaml"]
    )
    assert result.status == "PASS", result.details


def test_op_inventory_fails_on_a_root_without_the_inventory(tmp_path: Path) -> None:
    result = pr_fast_gate.check_op_inventory(
        tmp_path, ["anomalon/omega_engine/operads/skill_operad/yaml/op_inventory.yaml"]
    )
    assert result.status == "FAIL"
    assert any("OI1_SCHEMA" in line for line in result.details), result.details


@pytest.mark.parametrize(
    ("path", "fires"),
    [
        (".agents/skills/woland/SKILL.md", True),
        (".claude/skills/research/SKILL.md", True),
        ("anomalon/omega_engine/operads/skill_operad/json/capability_catalog.v1.json", True),
        ("anomalon/omega_engine/operads/skill_operad/json/operad_signature.json", True),
        ("anomalon/omega_engine/operads/skill_operad/skill_compiler/skill_listing.py", True),
        ("anomalon/omega_engine/operads/infrastructure/capability_catalog_compiler.py", True),
        (".agents/skills/woland/scripts/run.py", False),
        (".agents/rules/git/rl_pr_scope_and_branch_diff_audit.md", False),
    ],
)
def test_skill_listing_trigger(path: str, fires: bool) -> None:
    assert bool(pr_fast_gate.SKILL_LISTING_TRIGGER.match(path)) is fires


def test_skill_listing_passes_on_the_tree() -> None:
    result = pr_fast_gate.check_skill_listing(REPO_ROOT, [".agents/skills/woland/SKILL.md"])
    assert result.status == "PASS", result.details


def test_skill_listing_fails_on_a_root_without_skills(tmp_path: Path) -> None:
    result = pr_fast_gate.check_skill_listing(tmp_path, [".agents/skills/woland/SKILL.md"])
    assert result.status == "FAIL"
    assert not any("No module named" in line for line in result.details), result.details


def test_configure_native_environment_preserves_existing_env(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setenv("WDP_QUESTION_ENCODING_BINARY", "/custom/path/bin")
    pr_fast_gate.configure_native_environment(tmp_path)
    import os

    assert os.environ["WDP_QUESTION_ENCODING_BINARY"] == "/custom/path/bin"


def test_configure_native_environment_discovers_binary(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.delenv("WDP_QUESTION_ENCODING_BINARY", raising=False)
    monkeypatch.delenv("CARGO_TARGET_DIR", raising=False)
    fake_bin = (
        tmp_path
        / "omega_engine"
        / "crates_rs"
        / "target"
        / "debug"
        / "examples"
        / "question_preserving_encoding"
    )
    fake_bin.parent.mkdir(parents=True)
    fake_bin.write_bytes(b"mock-bin")
    pr_fast_gate.configure_native_environment(tmp_path)
    import os

    assert os.environ.get("WDP_QUESTION_ENCODING_BINARY") == str(fake_bin.resolve())


def test_configure_native_environment_leaves_unset_when_missing(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.delenv("WDP_QUESTION_ENCODING_BINARY", raising=False)
    monkeypatch.delenv("CARGO_TARGET_DIR", raising=False)
    pr_fast_gate.configure_native_environment(tmp_path)
    import os

    assert "WDP_QUESTION_ENCODING_BINARY" not in os.environ


def test_configure_native_environment_uses_shared_target(monkeypatch, tmp_path):
    import os

    monkeypatch.delenv("WDP_QUESTION_ENCODING_BINARY", raising=False)
    target = tmp_path / "shared-target"
    binary = target / "debug/examples/question_preserving_encoding"
    binary.parent.mkdir(parents=True)
    binary.write_bytes(b"fixture")
    monkeypatch.setenv("CARGO_TARGET_DIR", str(target))
    pr_fast_gate.configure_native_environment(tmp_path / "checkout")
    assert os.environ["WDP_QUESTION_ENCODING_BINARY"] == str(binary.resolve())


def _plan(monkeypatch, tmp_path, files, selected=()):
    monkeypatch.setattr(pr_fast_gate, "affected_paths", lambda root, base: list(files))
    monkeypatch.setattr(pr_fast_gate, "select_tests", lambda root, paths: (list(selected), set()))
    monkeypatch.setattr(pr_fast_gate, "_git", lambda *args: "a" * 40)
    return pr_fast_gate.development_plan(tmp_path, "base")


def test_planning_only_change_needs_no_native_build(monkeypatch, tmp_path):
    plan = _plan(monkeypatch, tmp_path, ["anomalon/omega_engine/ppo/plans/proposal.md"])
    assert not any(plan[k] for k in ("integration", "providers", "build_host", "build_example", "wdp", "woland_v003", "woland_v004", "woland_v004_connect"))
    assert plan["selected_tests"] == []


def test_woland_v003_crate_selects_its_own_lane(monkeypatch, tmp_path):
    plan = _plan(monkeypatch, tmp_path, ["experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v003/src/tape.rs"])
    assert plan["woland_v003"] is True
    assert plan["woland_v004"] is False
    assert plan["woland_v004_connect"] is True
    assert plan["selected_tests"] == []
    assert plan["dev_tests"] == []
    assert plan["integration"] is False
    assert plan["build_host"] is False


def test_woland_v004_crate_selects_its_own_lane(monkeypatch, tmp_path):
    plan = _plan(monkeypatch, tmp_path, ["experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v004/src/quarantine.rs"])
    assert plan["woland_v004"] is True
    assert plan["woland_v003"] is False
    assert plan["woland_v004_connect"] is True
    assert plan["selected_tests"] == []
    assert plan["dev_tests"] == []
    assert plan["integration"] is False
    assert plan["build_host"] is False


@pytest.mark.parametrize("path", [
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v004/runs/NEXT-W-1/connect.py",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v004/runs/NEXT-W-1/connect_manifest.json",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v001/runs/NEXT-W-1/traces.json",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v003/runs/NEXT-W-1/attachment_trace.json",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v001/src/lib.rs",
    "experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v002/src/lib.rs",
])
def test_woland_v004_connect_replay_selects_its_lane(monkeypatch, tmp_path, path):
    plan = _plan(monkeypatch, tmp_path, [path])
    assert plan["woland_v004_connect"] is True
    assert plan["woland_v004"] is False
    assert plan["woland_v003"] is False
    assert plan["selected_tests"] == []
    assert plan["dev_tests"] == []
    assert plan["integration"] is False
    assert plan["build_host"] is False


@pytest.mark.parametrize("path", [
    "omega_engine_prompt_civilization/tests/falsifiers/test_falsifiers_rank_and_events.py",
    "omega_engine_prompt_civilization/tests/unit/test_backfill_and_coverage_gates.py",
])
def test_prompt_civilization_native_consumers_request_host(monkeypatch, tmp_path, path):
    plan = _plan(monkeypatch, tmp_path, [path], [path])
    assert plan["build_host"] and plan["integration"]
    assert plan["integration_tests"] == [path]


def test_provider_tests_have_one_integration_owner(monkeypatch, tmp_path):
    provider = "omega_engine_woland/tests/providers/test_budget.py"
    consumer = pr_fast_gate.PROVIDER_CONSUMER_TESTS[0]
    other = "omega_engine_woland/tests/test_another_host_consumer.py"
    plan = _plan(monkeypatch, tmp_path, ["omega_engine_woland/domain/providers/budget.py"], [provider, consumer, other])
    assert plan["providers"] and plan["build_host"] and plan["integration"]
    assert plan["delegated_tests"] == [provider, consumer]
    assert plan["integration_tests"] == [other]
    assert plan["dev_tests"] == []


def test_current_native_provider_tree_routes_to_contract_suite(monkeypatch, tmp_path):
    plan = _plan(monkeypatch, tmp_path, ["omega_engine/crates_rs/omega_woland/src/providers/budget.rs"])
    assert plan["providers"] and plan["build_host"]
    assert not plan["build_example"]


def test_wdp_example_is_built_only_for_affected_native_code(monkeypatch, tmp_path):
    plan = _plan(monkeypatch, tmp_path, ["omega_engine/crates_rs/omega_wdp/src/lib.rs"])
    assert plan["integration"] and plan["build_example"]
    assert not plan["build_host"]


def test_overflow_routes_every_test_to_integration(monkeypatch, tmp_path):
    tests = [f"pkg/tests/test_{i}.py" for i in range(41)]
    plan = _plan(monkeypatch, tmp_path, ["pkg/core.py"], tests)
    assert plan["integration_tests"] == tests
    assert plan["dev_tests"] == []
    assert not plan["build_host"]


def test_local_bounded_gate_refuses_truncation(monkeypatch, tmp_path):
    tests = [f"pkg/tests/test_{i}.py" for i in range(41)]
    monkeypatch.setattr(pr_fast_gate, "configure_native_environment", lambda root: None)
    monkeypatch.setattr(pr_fast_gate, "select_tests", lambda root, files: (tests, set(tests)))
    result = pr_fast_gate.check_tests(tmp_path, "base", ["pkg/core.py"], 40, 1)
    assert result.status == "FAIL"
    assert "integration" in result.details[0]


def test_affected_paths_retains_both_rename_sides_and_deletions(monkeypatch, tmp_path):
    calls = []
    def git(root, *args):
        calls.append(args)
        return "pkg/old name.py\0pkg/new name.py\0pkg/deleted.py\0"
    monkeypatch.setattr(pr_fast_gate, "_git", git)
    assert pr_fast_gate.affected_paths(tmp_path, "base") == ["pkg/deleted.py", "pkg/new name.py", "pkg/old name.py"]
    assert "--no-renames" in calls[0] and "-z" in calls[0]


def test_deleted_module_selects_its_surviving_test(monkeypatch, tmp_path):
    test = "pkg/tests/test_deleted.py"
    (tmp_path / test).parent.mkdir(parents=True)
    (tmp_path / test).touch()
    monkeypatch.setattr(pr_fast_gate, "_git", lambda *args: test)
    selected, changed = pr_fast_gate.select_tests(tmp_path, ["pkg/deleted.py", "pkg/tests/test_removed.py"])
    assert selected == [test]
    assert changed == set()


def test_wdp_test_delegation_always_selects_wdp_job(monkeypatch, tmp_path):
    test = pr_fast_gate.WDP_TESTS[0]
    plan = _plan(monkeypatch, tmp_path, [test], [test])
    assert plan["wdp"] and plan["delegated_tests"] == [test]
    assert plan["dev_tests"] == plan["integration_tests"] == []


def test_workflow_changes_select_the_routing_regressions(monkeypatch, tmp_path):
    plan = _plan(monkeypatch, tmp_path, [".github/workflows/pr-fast.yml"])
    assert "anomalon/omega_engine/operations/tests/cicd/test_pr_fast_gate.py" in plan["dev_tests"]
    assert not plan["build_host"]


def test_workflow_boundaries_preserve_explicit_release_scope():
    import yaml
    def workflow(name):
        return yaml.load((REPO_ROOT / ".github/workflows" / name).read_text(), Loader=yaml.BaseLoader)
    fast = workflow("pr-fast.yml")
    nightly = workflow("symbol-game-pr.yml")
    release = workflow("release-verification.yml")
    integration = workflow("provider-contracts.yml")
    assert set(release["on"]) == {"workflow_dispatch"}
    assert release["on"]["workflow_dispatch"]["inputs"]["source_sha"]["required"] == "true"
    assert "schedule" in nightly["on"]
    nightly_commands = "\n".join(s.get("run", "") for s in nightly["jobs"]["health"]["steps"])
    assert "symbol_game_attack_surface import main; raise SystemExit(main())" in nightly_commands
    assert "--help" in nightly_commands
    assert "-k 'not test_shipped_manifest_rebuilds_byte_for_byte_from_its_pinned_commit'" in nightly_commands
    release_commands = "\n".join(s.get("run", "") for s in release["jobs"]["code-change"]["steps"])
    assert "--check anomalon/omega_engine/operations/receipts/historical_evidence_20261011/symbol_game_attack_surface_20260903.jsonl" in release_commands
    assert "-k " not in release_commands
    assert "cargo " not in nightly_commands
    assert "pull_request" not in integration["on"]
    assert "integration" in fast["jobs"]["development"]["needs"]
    fast_commands = "\n".join(s.get("run", "") for s in fast["jobs"]["fast-gate"]["steps"])
    assert "cargo build" not in fast_commands
    assert "--lane dev" in fast_commands
    assert "--max-test-files 0" in str(integration)
    assert "ref" in release["jobs"]["code-change"]["steps"][1]["with"]


def test_nightly_census_cli_imports_without_module_cycle():
    result = pr_fast_gate.subprocess.run(
        [pr_fast_gate.sys.executable, "-c",
         "from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface import main; raise SystemExit(main())",
         "--help"],
        cwd=REPO_ROOT, capture_output=True, text=True, timeout=30, check=False,
    )
    assert result.returncode == 0, result.stderr
    assert "--check" in result.stdout



def test_evidence_gate_is_not_checked_off_the_pilot() -> None:
    result = pr_fast_gate.check_evidence_gate(REPO_ROOT, ["README.md"])
    assert result.status == "NOT_CHECKED"


@pytest.mark.parametrize("source", [
    "omega_engine/crates_rs/omega_wdp/src/observation_cost.rs",
    "omega_engine/crates_rs/Cargo.lock",
    "omega_engine/crates_rs/Cargo.toml",
    "omega_engine/crates_rs/omega_wdp/Cargo.toml",
    "omega_engine/crates_rs/omega_contracts/build.rs",
    "omega_engine/crates_rs/omega_symbol_game/context/observation_cost.codex_pin.json",
])
def test_evidence_gate_runs_on_a_pilot_source(monkeypatch: pytest.MonkeyPatch, source: str) -> None:
    calls: list[list[str]] = []

    def fake_run(command: list[str], **_: object) -> CompletedProcess[str]:
        calls.append(command)
        return CompletedProcess(command, 1, "STALE T1 rust_sources: changed: x\nOWED T1 lean: OBL-03\n", "")

    monkeypatch.setattr(pr_fast_gate.shutil, "which", lambda _: "cargo")
    monkeypatch.setattr(pr_fast_gate.subprocess, "run", fake_run)
    result = pr_fast_gate.check_evidence_gate(REPO_ROOT, [source])
    assert result.status == "FAIL"
    assert result.details == ["STALE T1 rust_sources: changed: x"]
    assert calls and "evidence_gate" in calls[0] and "check" in calls[0]


def test_evidence_gate_fails_closed_without_the_spec(tmp_path: Path) -> None:
    result = pr_fast_gate.check_evidence_gate(tmp_path, ["anything"])
    assert result.status == "FAIL"


@pytest.mark.parametrize("changed", ["proofs/Pilot/Base.lean", "checks/correspondence.py", "records/result.json"])
def test_evidence_gate_selects_lean_and_checker_dependencies(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, changed: str) -> None:
    import json

    spec = json.loads((REPO_ROOT / pr_fast_gate.EVIDENCE_SPEC).read_text(encoding="utf-8"))
    spec["obligations"][0]["lean"] = {"package_dir": "proofs"}
    spec["obligations"][0]["correspondence"] = {
        "inputs": ["checks/correspondence.py"], "record": "records/result.json",
    }
    path = tmp_path / pr_fast_gate.EVIDENCE_SPEC
    path.parent.mkdir(parents=True)
    path.write_text(json.dumps(spec), encoding="utf-8")
    monkeypatch.setattr(pr_fast_gate.shutil, "which", lambda _: "cargo")
    monkeypatch.setattr(pr_fast_gate.subprocess, "run", lambda command, **_: CompletedProcess(command, 0, "evidence_gate: PASS\n", "warning\n" * 30))
    result = pr_fast_gate.check_evidence_gate(tmp_path, [changed])
    assert result.status == "PASS"
    assert result.details[-1] == "evidence_gate: PASS"


@pytest.mark.parametrize(("path", "unit", "connect"), [
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v005/src/lib.rs", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v005/Cargo.lock", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/connect.py", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/connect_manifest.json", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v004/src/lib.rs", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/replay.py", False, True),
    ("anomalon/omega_engine/ppo/plans/proposal.md", False, False),
])
def test_woland_v005_routes(monkeypatch, tmp_path, path, unit, connect):
    plan = _plan(monkeypatch, tmp_path, [path])
    assert plan["woland_v005"] is unit
    assert plan["woland_v005_connect"] is connect


@pytest.mark.parametrize(("path", "unit", "connect"), [
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v006/src/lib.rs", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v006/Cargo.lock", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v006/runs/NEXT-W-1/connect.py", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v006/runs/NEXT-W-1/connect_manifest.json", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v005/src/lib.rs", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/replay.py", False, True),
    ("anomalon/omega_engine/ppo/plans/proposal.md", False, False),
])
def test_woland_v006_routes(monkeypatch, tmp_path, path, unit, connect):
    plan = _plan(monkeypatch, tmp_path, [path])
    assert plan["woland_v006"] is unit
    assert plan["woland_v006_connect"] is connect


@pytest.mark.parametrize(("path", "unit", "connect"), [
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v007/src/lib.rs", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v007/Cargo.lock", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v007/runs/NEXT-W-1/connect.py", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v007/runs/NEXT-W-1/connect_manifest.json", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v006/src/lib.rs", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/replay.py", False, True),
    ("anomalon/omega_engine/ppo/plans/proposal.md", False, False),
])
def test_woland_v007_routes(monkeypatch, tmp_path, path, unit, connect):
    plan = _plan(monkeypatch, tmp_path, [path])
    assert plan["woland_v007"] is unit
    assert plan["woland_v007_connect"] is connect


@pytest.mark.parametrize(("path", "unit", "connect"), [
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v008/src/lib.rs", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v008/Cargo.lock", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v008/runs/NEXT-W-1/connect.py", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v008/runs/NEXT-W-1/connect_manifest.json", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v007/src/lib.rs", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/replay.py", False, True),
    ("anomalon/omega_engine/ppo/plans/proposal.md", False, False),
])
def test_woland_v008_routes(monkeypatch, tmp_path, path, unit, connect):
    plan = _plan(monkeypatch, tmp_path, [path])
    assert plan["woland_v008"] is unit
    assert plan["woland_v008_connect"] is connect


@pytest.mark.parametrize(("path", "unit", "connect"), [
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v009/src/lib.rs", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v009/Cargo.lock", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v009/runs/NEXT-W-1/connect.py", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v009/runs/NEXT-W-1/connect_manifest.json", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v008/src/lib.rs", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/replay.py", False, True),
    ("anomalon/omega_engine/ppo/plans/proposal.md", False, False),
])
def test_woland_v009_routes(monkeypatch, tmp_path, path, unit, connect):
    plan = _plan(monkeypatch, tmp_path, [path])
    assert plan["woland_v009"] is unit
    assert plan["woland_v009_connect"] is connect


@pytest.mark.parametrize(("path", "unit", "connect"), [
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v010/src/lib.rs", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v010/Cargo.lock", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v010/runs/NEXT-W-1/connect.py", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v010/runs/NEXT-W-1/connect_manifest.json", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v009/src/lib.rs", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/replay.py", False, True),
    ("anomalon/omega_engine/ppo/plans/proposal.md", False, False),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v001/runs/NEXT-W-1/traces.json", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v001/src/mine.rs", False, True),
])
def test_woland_v010_routes(monkeypatch, tmp_path, path, unit, connect):
    plan = _plan(monkeypatch, tmp_path, [path])
    assert plan["woland_v010"] is unit
    assert plan["woland_v010_connect"] is connect


@pytest.mark.parametrize(("path", "unit", "connect"), [
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v011/src/lib.rs", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v011/Cargo.lock", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v011/runs/NEXT-W-1/connect.py", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v011/runs/NEXT-W-1/connect_manifest.json", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v010/src/lib.rs", False, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v005/runs/NEXT-W-1/replay.py", False, True),
    ("anomalon/omega_engine/ppo/plans/proposal.md", False, False),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/src/rust/omega_engine/woland_v001/src/mine.rs", True, True),
    ("experiments/anomalon/omega_engine_moscow/_archive/woland_v001_v012/anomalon/omega_engine/woland_v001/runs/NEXT-W-1/traces.json", False, False),
])
def test_woland_v011_routes(monkeypatch, tmp_path, path, unit, connect):
    plan = _plan(monkeypatch, tmp_path, [path])
    assert plan["woland_v011"] is unit
    assert plan["woland_v011_connect"] is connect
