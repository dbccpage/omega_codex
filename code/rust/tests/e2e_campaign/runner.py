#!/usr/bin/env python3
"""Opaque-box E2E Campaign Runner (Tiers 1-4 + --self-test).

Usage:
  py -3.12 code/rust/tests/e2e_campaign/runner.py --tier <1|2|3|4|all> [--profile <m1_m4|full>] [--self-test] [--json-report <path>] [--target-dir <path>]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
import uuid
from pathlib import Path
from typing import Any

# Ensure sibling import works regardless of CWD
CAMPAIGN_DIR = Path(__file__).resolve().parent
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

from campaign_model import (  # noqa: E402
    M1_M4_DEFERRED_MANIFEST_PATHS,
    CommandPlanError,
    discover_workspace_model,
    plan_crate_cargo_commands,
)
import test_tier1_tier2 as t12  # noqa: E402


MIN_FREE_BYTES = 5 * 1024 * 1024 * 1024  # 5 GiB
VALID_STATUSES = ("PASS", "FAIL", "BLOCKED_PREREQUISITE", "NOT_SELECTED")
RUNNER_ERROR_TIMEOUT_PREFIX = "[RUNNER_ERROR:TIMEOUT]"
RUNNER_ERROR_MISSING_BINARY_PREFIX = "[RUNNER_ERROR:MISSING_BINARY]"


def aggregate_campaign_results(checks: list[dict[str, Any]]) -> tuple[str, int, dict[str, int]]:
    counts: dict[str, int] = {status: 0 for status in VALID_STATUSES}
    unknown = 0
    for check in checks:
        st = check.get("status")
        if st in counts:
            counts[st] += 1
        else:
            unknown += 1
    if unknown:
        counts["UNKNOWN"] = unknown
    if counts["FAIL"] > 0 or unknown > 0:
        return "FAIL", 1, counts
    if counts["BLOCKED_PREREQUISITE"] > 0 or counts["PASS"] == 0:
        return "BLOCKED_PREREQUISITE", 3, counts
    return "PASS", 0, counts


def _write_json_atomic(report_path: Path, payload: dict[str, Any]) -> None:
    report_path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(payload, indent=2)
    fd, tmp_name = tempfile.mkstemp(prefix=".e2e_report_", suffix=".tmp", dir=str(report_path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(raw)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, report_path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _git_head_metadata(repo_root: Path) -> dict[str, Any]:
    sha = "unknown"
    dirty: bool | None = None
    try:
        sha_proc = subprocess.run(
            ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=15,
            check=False,
        )
        if sha_proc.returncode == 0 and sha_proc.stdout.strip():
            sha = sha_proc.stdout.strip()
        st_proc = subprocess.run(
            ["git", "-C", str(repo_root), "status", "--porcelain"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=15,
            check=False,
        )
        if st_proc.returncode == 0:
            dirty = bool(st_proc.stdout.strip())
    except (subprocess.TimeoutExpired, FileNotFoundError, OSError):
        pass
    return {"commit_sha": sha, "dirty": dirty}


def cargo_env(target_dir: str | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env["CARGO_INCREMENTAL"] = "0"
    env["CARGO_PROFILE_DEV_DEBUG"] = "0"
    env["CARGO_PROFILE_TEST_DEBUG"] = "0"
    if target_dir:
        env["CARGO_TARGET_DIR"] = str(Path(target_dir).resolve())
    return env


def _existing_ancestor(path: Path) -> Path:
    cur = path.resolve()
    while not cur.exists() and cur.parent != cur:
        cur = cur.parent
    return cur


def check_disk_preflight(rust_root: Path, target_dir: str | None = None) -> tuple[bool, int]:
    paths_to_check = [_existing_ancestor(rust_root)]
    if target_dir:
        paths_to_check.append(_existing_ancestor(Path(target_dir)))
    min_free = min(shutil.disk_usage(p).free for p in paths_to_check)
    return min_free >= MIN_FREE_BYTES, min_free


def _decode_partial(raw: str | bytes | None) -> str:
    if raw is None:
        return ""
    if isinstance(raw, bytes):
        return raw.decode("utf-8", errors="replace")
    return raw


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout: int = 1200,
) -> tuple[int, str, str]:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )
        return proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as exc:
        out = _decode_partial(exc.stdout)
        err = _decode_partial(exc.stderr)
        msg = f"{RUNNER_ERROR_TIMEOUT_PREFIX} command timed out after {timeout}s: {' '.join(cmd)}"
        return 124, out, f"{err}\n{msg}".strip()
    except FileNotFoundError as exc:
        msg = f"{RUNNER_ERROR_MISSING_BINARY_PREFIX} executable not found for {cmd[0]!r}: {exc}"
        return 127, "", msg


def has_lean_toolchain(repo_root: Path, *, require_dot_lake: bool = True) -> bool:
    if shutil.which("lake") is None:
        return False
    if not require_dot_lake:
        return True
    return (repo_root / ".lake").exists()


def has_arm_target() -> bool:
    if shutil.which("rustup") is None:
        return False
    proc = subprocess.run(
        ["rustup", "target", "list", "--installed"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        return False
    return "thumbv8m.main-none-eabihf" in proc.stdout.splitlines()


def run_unittest_tier(
    tier: int,
    *,
    test_case_cls: type[unittest.TestCase] | None = None,
) -> dict[str, Any]:
    res = t12.run_tier_suite(tier, verbosity=2, test_case_cls=test_case_cls)
    failures = [{"test": str(t), "detail": msg} for t, msg in res.failures]
    errors = [{"test": str(t), "detail": msg} for t, msg in res.errors]
    executed_test_ids = list(getattr(res, "executed_test_ids", []))
    skipped_count = len(getattr(res, "skipped", []))
    passed = res.testsRun > 0 and res.wasSuccessful() and skipped_count == 0
    record: dict[str, Any] = {
        "name": f"tier{tier}_unittest",
        "status": "PASS" if passed else "FAIL",
        "exit_code": 0 if passed else 1,
        "tests_run": res.testsRun,
        "executed_test_ids": executed_test_ids,
        "skipped_count": skipped_count,
        "failures_count": len(failures),
        "errors_count": len(errors),
        "failures": failures,
        "errors": errors,
    }
    if res.testsRun == 0:
        record["detail"] = "Empty unittest discovery: testsRun == 0"
    elif skipped_count > 0:
        record["detail"] = f"Unexpected unittest skips: {skipped_count}"
    return record


_CARGO_TEST_RESULT_RE = re.compile(
    r"^test result:\s+(?:ok|FAILED)\.\s+(\d+)\s+passed;\s+(\d+)\s+failed;\s+(\d+)\s+ignored;",
    re.MULTILINE,
)


def _parse_cargo_test_counts(output: str) -> tuple[int, int, int, int]:
    """Parse `cargo test` summary lines into (suites_reported, passed, failed, ignored)."""
    suites = 0
    passed = 0
    failed = 0
    ignored = 0
    for m in _CARGO_TEST_RESULT_RE.finditer(output):
        suites += 1
        passed += int(m.group(1))
        failed += int(m.group(2))
        ignored += int(m.group(3))
    return suites, passed, failed, ignored


def _cargo_check_record(
    name: str,
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout: int = 1200,
    command_kind: str = "check",
    min_expected_tests: int | None = None,
) -> dict[str, Any]:
    assert "--offline" in cmd, f"Cargo command missing --offline: {cmd}"
    if cmd[0] == "cargo" and cmd[1] in ("check", "build", "test", "run"):
        has_j1 = any(
            (cmd[i] == "-j" and i + 1 < len(cmd) and cmd[i + 1] == "1") or cmd[i] == "-j1"
            for i in range(len(cmd))
        )
        assert has_j1, f"Cargo command missing -j 1: {cmd}"
    print(f"[RUN] {' '.join(cmd)}", flush=True)
    rc, out, err = run_cmd(cmd, cwd=cwd, env=env, timeout=timeout)
    status = "PASS" if rc == 0 else "FAIL"
    effective_rc = rc
    combined = out + "\n" + err
    tail = "\n".join(combined.strip().splitlines()[-25:])

    record: dict[str, Any] = {
        "name": name,
        "status": status,
        "exit_code": effective_rc,
        "command_kind": command_kind,
        "cmd": cmd,
        "tail": tail,
    }
    if RUNNER_ERROR_TIMEOUT_PREFIX in err:
        record["error_kind"] = "TIMEOUT"
    elif RUNNER_ERROR_MISSING_BINARY_PREFIX in err:
        record["error_kind"] = "MISSING_BINARY"

    if command_kind == "test":
        suites, passed, failed, ignored = _parse_cargo_test_counts(combined)
        record["test_suites_reported"] = suites
        record["executed_tests_passed"] = passed
        record["executed_tests_failed"] = failed
        record["executed_tests_ignored"] = ignored
        record["min_expected_tests"] = min_expected_tests
        if rc == 0 and min_expected_tests is not None:
            if suites == 0 or passed == 0 or passed < min_expected_tests:
                status = "FAIL"
                effective_rc = 1
                record["status"] = "FAIL"
                record["exit_code"] = 1
                record["error_kind"] = "VACUOUS_ZERO_TESTS" if passed == 0 else "INSUFFICIENT_TESTS_EXECUTED"
                record["detail"] = (
                    f"Expected >= {min_expected_tests} passing executed tests, got {passed} across {suites} suites"
                )

    print(f"[{status}] {name} (exit={effective_rc})", flush=True)
    if effective_rc != 0 and tail:
        print(tail, flush=True)
    return record


def _check_full_profile_prerequisites(rust_root: Path, tier_label: str) -> list[dict[str, Any]] | None:
    missing = [rel for rel in M1_M4_DEFERRED_MANIFEST_PATHS if not (rust_root / rel).is_file()]
    if not missing:
        return None
    return [
        {
            "name": f"{tier_label}_full_migration_prerequisites",
            "status": "BLOCKED_PREREQUISITE",
            "exit_code": 3,
            "missing_manifests": missing,
            "reason": f"Profile 'full' requires deferred M5/M6 manifests not present on disk: {missing}",
        }
    ]


def run_tier3(rust_root: Path, env: dict[str, str], *, profile: str = "m1_m4") -> list[dict[str, Any]]:
    if profile == "full":
        blocked = _check_full_profile_prerequisites(rust_root, "tier3")
        if blocked is not None:
            return blocked

    results: list[dict[str, Any]] = []
    root_manifest = rust_root / "Cargo.toml"

    # 1. Cross-layer E2E Rust integration suite (workspace member e2e_campaign)
    e2e_cmd = ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "-p", "e2e_campaign"]
    if profile == "full":
        e2e_cmd.extend(["--features", "full_migration"])
    results.append(
        _cargo_check_record(
            "tier3_e2e_campaign_stubs",
            e2e_cmd,
            cwd=rust_root,
            env=env,
            command_kind="test",
            min_expected_tests=13,
        )
    )

    # 2. Core governance contracts lib tests (enabled in workspace)
    results.append(
        _cargo_check_record(
            "tier3_engine_contracts_lib",
            ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "-p", "engine_contracts", "--lib"],
            cwd=rust_root,
            env=env,
            command_kind="test",
            min_expected_tests=1,
        )
    )

    # 3. Pairwise layer checks L0..L6
    layer_pairs = [
        ("tier3_pair_L0_L1_L2", ["-p", "engine_kernel", "-p", "linear_algebra", "-p", "algebraic_fields", "-p", "engine_category_theory"]),
        ("tier3_pair_L3_hott_higher_cat", ["-p", "engine_homotopy_type_theory", "-p", "engine_homology", "-p", "engine_higher_category_theory"]),
        ("tier3_pair_L4_holonomy_gr_lggr", ["-p", "engine_holonomy", "-p", "omega_general_relativity", "-p", "lggr_evaluation"]),
    ]
    if profile == "m1_m4":
        layer_pairs.append(("tier3_pair_L5a_quantum_physics", ["-p", "engine_quantum_physics"]))
    else:
        layer_pairs.append(("tier3_pair_L5_quantum_qed", ["-p", "engine_quantum_physics", "-p", "omega_qed"]))
        layer_pairs.append(("tier3_pair_L6_wdp_state_mub", ["-p", "engine_wdp", "-p", "engine_state", "-p", "omega_mub"]))

    for name, pkgs in layer_pairs:
        results.append(
            _cargo_check_record(
                name,
                ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), *pkgs, "--lib"],
                cwd=rust_root,
                env=env,
                command_kind="test",
                min_expected_tests=None,
            )
        )

    if profile == "m1_m4":
        results.append(
            {
                "name": "tier3_pair_L5b_omega_qed",
                "status": "NOT_SELECTED",
                "exit_code": 0,
                "reason": "omega_qed is deferred under profile=m1_m4 (M5)",
            }
        )
        results.append(
            {
                "name": "tier3_pair_L6_wdp_state_mub",
                "status": "NOT_SELECTED",
                "exit_code": 0,
                "reason": "engine_wdp, engine_state, omega_mub are deferred under profile=m1_m4 (M6)",
            }
        )

    # 4. L7 standalone tfqm_engine (DEV-03..DEV-06 integration suite)
    l7_engine_manifest = rust_root / "tests" / "tfqm_engine" / "Cargo.toml"
    results.append(
        _cargo_check_record(
            "tier3_pair_L7_tfqm_engine",
            ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(l7_engine_manifest)],
            cwd=rust_root,
            env=env,
            command_kind="test",
            min_expected_tests=1,
        )
    )
    return results


LEGACY_CRATE_IMPORT_HEADS = frozenset({
    "ascent",
    "epk_engine",
    "majorana_fock_algebra",
    "number_theory",
    "tfqm_import",
})
# DER-9132 registers one Cargo target and preserves the other as historical evidence.
Q03_SINGLE_CROSSING_SHA256 = "174c803a61efc4e6454a45a5f0495ff8e79d7f909de12eb8564bab88aad6711e"
Q03_SINGLE_CROSSING_PATHS = {
    "checks/checks_g09/tests/test_single_crossing.rs",
    "checks/checks_g09/tests/test_single_crossing_registered.rs",
}
Q04_BUILD_RS_SHA256 = "1de89c670397df868c84f607922b9c4767b66a376c48f251070f117eb862fd13"


def _evaluate_source_inventory_results(
    rust_root: Path,
    summary: dict[str, Any],
    missing_data: dict[str, Any],
    tfqm_paths: list[str],
    broken_paths: list[Any],
    *,
    profile: str = "full",
) -> tuple[bool, dict[str, Any]]:
    unresolved_crate_imports = [
        c
        for c in missing_data.get("missing_crate_import_candidates", [])
        if c.get("head") in LEGACY_CRATE_IMPORT_HEADS
        and not (profile == "m1_m4" and str(c.get("source", "")).startswith("tfqm_import/"))
    ]

    unresolved_mods: list[dict[str, Any]] = []
    for m in missing_data.get("missing_mod_candidates", []):
        src_rel = m.get("source", "")
        mod_name = m.get("name", "")
        line_no = int(m.get("line", 0) or 0)
        src_file = rust_root / "src" / src_rel
        sibling_resolved = (
            (src_file.parent / f"{mod_name}.rs").is_file()
            or (src_file.parent / mod_name / "mod.rs").is_file()
        )
        has_path_attr = False
        if src_file.is_file() and line_no > 0:
            lines = src_file.read_text(encoding="utf-8", errors="replace").splitlines()
            ctx = "\n".join(lines[max(0, line_no - 4) : line_no])
            has_path_attr = "#[path" in ctx
        if not sibling_resolved and not has_path_attr:
            unresolved_mods.append({"source": src_rel, "line": line_no, "name": mod_name})

    raw_groups = missing_data.get("byte_identical_quarantine_groups")
    unexpected_byte_identical: list[dict[str, Any]] = []
    if not isinstance(raw_groups, dict):
        unexpected_byte_identical.append(
            {"error": f"expected dict for byte_identical_quarantine_groups, got {type(raw_groups).__name__}"}
        )
    else:
        for sha, paths in raw_groups.items():
            if not isinstance(sha, str) or not isinstance(paths, list) or not all(isinstance(p, str) for p in paths):
                unexpected_byte_identical.append({"sha256": sha, "paths": paths, "error": "invalid group entry"})
                continue
            is_q04_non_tfqm = (
                sha == Q04_BUILD_RS_SHA256
                and len(paths) > 0
                and all(p.endswith("/build.rs") and "tfqm_import" not in p for p in paths)
            )
            is_registered_pair = (
                sha == Q03_SINGLE_CROSSING_SHA256
                and len(paths) == 2
                and set(paths) == Q03_SINGLE_CROSSING_PATHS
            )
            if not (is_registered_pair or is_q04_non_tfqm):
                unexpected_byte_identical.append({"sha256": sha, "paths": paths})

    if profile == "m1_m4":
        active_tfqm_paths = [p for p in tfqm_paths if "tfqm_import/" not in p and "tfqm_import\\" not in p]
    else:
        active_tfqm_paths = tfqm_paths

    ok = (
        len(active_tfqm_paths) == 0
        and len(broken_paths) == 0
        and summary.get("rust_files", 0) > 0
        and len(unresolved_crate_imports) == 0
        and len(unresolved_mods) == 0
        and len(unexpected_byte_identical) == 0
    )
    details = {
        "unresolved_legacy_crate_imports": len(unresolved_crate_imports),
        "unresolved_legacy_crate_import_samples": unresolved_crate_imports[:10],
        "unresolved_missing_mods": len(unresolved_mods),
        "unresolved_missing_mod_samples": unresolved_mods[:10],
        "unexpected_byte_identical_groups": len(unexpected_byte_identical),
    }
    return ok, details


def _run_source_inventory_audit(rust_root: Path, *, profile: str = "full") -> dict[str, Any]:
    si_rs = rust_root / "tools" / "source_inventory.rs"
    with tempfile.TemporaryDirectory(prefix="e2e_si_") as tmp:
        tmp_dir = Path(tmp)
        exe = tmp_dir / ("source_inventory.exe" if os.name == "nt" else "source_inventory")
        comp_rc, _, comp_err = run_cmd(
            ["rustc", "--edition", "2021", str(si_rs), "-O", "-o", str(exe)],
            cwd=rust_root,
            env=os.environ.copy(),
            timeout=300,
        )
        if comp_rc != 0:
            return {
                "name": "tier4_source_inventory_audit",
                "status": "FAIL",
                "exit_code": comp_rc,
                "detail": f"rustc failed: {comp_err}",
            }
        inv_path = tmp_dir / "inventory.jsonl"
        miss_path = tmp_dir / "missing_candidates.json"
        run_rc, run_out, run_err = run_cmd(
            [str(exe), str(rust_root / "src"), str(inv_path), str(miss_path)],
            cwd=rust_root,
            env=os.environ.copy(),
            timeout=300,
        )
        if run_rc != 0:
            return {
                "name": "tier4_source_inventory_audit",
                "status": "FAIL",
                "exit_code": run_rc,
                "detail": f"source_inventory failed: {run_err}",
            }
        summary = json.loads(run_out.strip().splitlines()[-1])
        missing_data = json.loads(miss_path.read_text(encoding="utf-8"))
        tfqm_paths = [
            line
            for line in inv_path.read_text(encoding="utf-8").splitlines()
            if "tfqm_import" in line
        ]
        rs_files = t12.collect_rs_files(rust_root, subdirs=("src",))
        broken_paths = t12.scan_broken_path_attributes(rs_files, rust_root)
        ok, audit_details = _evaluate_source_inventory_results(
            rust_root, summary, missing_data, tfqm_paths, broken_paths, profile=profile
        )
        return {
            "name": "tier4_source_inventory_audit",
            "status": "PASS" if ok else "FAIL",
            "exit_code": 0 if ok else 1,
            "summary": summary,
            "tfqm_import_hits": len(tfqm_paths),
            "broken_path_attrs": broken_paths,
            "byte_identical_groups": missing_data.get("summary", {}).get("byte_identical_groups"),
            **audit_details,
        }


def _omega_codex_kernels_test_cmd(rust_root: Path, root_manifest: Path) -> list[str]:
    k_manifest = rust_root / "src" / "core" / "omega_codex_kernels" / "Cargo.toml"
    k_toml = t12.load_toml_strict(k_manifest)
    test_names = [
        t["name"]
        for t in k_toml.get("test", [])
        if isinstance(t, dict) and isinstance(t.get("name"), str) and t["name"]
    ]
    if not test_names:
        raise ValueError(f"No [[test]] targets found in {k_manifest}")
    cmd = [
        "cargo",
        "test",
        "--offline",
        "--locked",
        "-j",
        "1",
        "--manifest-path",
        str(root_manifest),
        "-p",
        "omega_codex_kernels",
    ]
    for name in test_names:
        cmd.extend(["--test", name])
    return cmd


def run_tier4(
    rust_root: Path,
    repo_root: Path,
    env: dict[str, str],
    *,
    profile: str = "m1_m4",
) -> list[dict[str, Any]]:
    if profile == "full":
        blocked = _check_full_profile_prerequisites(rust_root, "tier4")
        if blocked is not None:
            return blocked

    results: list[dict[str, Any]] = []
    root_manifest = rust_root / "Cargo.toml"
    plan = t12.load_json_strict(rust_root / "migration_plan.json")
    ws_model = discover_workspace_model(rust_root, plan, profile=profile)

    # 1. Full workspace check & build
    results.append(
        _cargo_check_record(
            "tier4_workspace_check_all_targets",
            ["cargo", "check", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "--workspace", "--all-targets"],
            cwd=rust_root,
            env=env,
            command_kind="check",
            min_expected_tests=None,
        )
    )
    results.append(
        _cargo_check_record(
            "tier4_workspace_build",
            ["cargo", "build", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "--workspace"],
            cwd=rust_root,
            env=env,
            command_kind="build",
            min_expected_tests=None,
        )
    )

    # 2. Sequential L0..L6 crate-by-crate cargo check/test via campaign_model.plan_crate_cargo_commands
    by_tier: dict[str, list[dict[str, Any]]] = {t: [] for t in t12.TIER_ORDER}
    for item in plan["workspace_layers"]:
        by_tier[item["tier"]].append(item)

    for tier_name in sorted(by_tier, key=lambda t: t12.TIER_ORDER[t]):
        if tier_name == "L7_integration_and_replay_tests":
            continue
        for item in by_tier[tier_name]:
            pkg = item["package"]
            if profile == "m1_m4" and pkg in t12.M1_M4_DEFERRED_PACKAGES:
                results.append(
                    {
                        "name": f"tier4_{tier_name}_{pkg}",
                        "status": "NOT_SELECTED",
                        "exit_code": 0,
                        "reason": f"{pkg} deferred under profile=m1_m4",
                    }
                )
                continue
            try:
                specs = plan_crate_cargo_commands(rust_root, root_manifest, item, ws_model=ws_model)
            except CommandPlanError as exc:
                results.append(
                    {
                        "name": f"tier4_{tier_name}_{pkg}_plan",
                        "status": "FAIL",
                        "exit_code": 1,
                        "detail": str(exc),
                    }
                )
                continue
            for spec in specs:
                results.append(
                    _cargo_check_record(
                        spec.name,
                        spec.cmd,
                        cwd=rust_root,
                        env=env,
                        command_kind=spec.command_kind,
                        min_expected_tests=spec.min_expected_tests,
                    )
                )

    # 3. All 11 L7 integration suites + ALL omega_codex_kernels [[test]] targets
    for item in by_tier["L7_integration_and_replay_tests"]:
        mf = rust_root / item["target_path"] / "Cargo.toml"
        results.append(
            _cargo_check_record(
                f"tier4_L7_{item['package']}",
                ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(mf)],
                cwd=rust_root,
                env=env,
                command_kind="test",
                min_expected_tests=None,
            )
        )

    k_manifest = rust_root / "src" / "core" / "omega_codex_kernels" / "Cargo.toml"
    if not k_manifest.is_file():
        results.append(
            {
                "name": "tier4_omega_codex_kernels_tests",
                "status": "FAIL",
                "exit_code": 1,
                "detail": f"Missing relocated omega_codex_kernels manifest: {k_manifest}",
            }
        )
    else:
        results.append(
            _cargo_check_record(
                "tier4_omega_codex_kernels_tests",
                _omega_codex_kernels_test_cmd(rust_root, root_manifest),
                cwd=rust_root,
                env=env,
                command_kind="test",
                min_expected_tests=11,
            )
        )

    # 4. operations/cicd/gates.toml Rust CI gates
    gates_data = t12.load_toml_strict(repo_root / "operations" / "cicd" / "gates.toml")
    lean_bin_ok = has_lean_toolchain(repo_root, require_dot_lake=False)
    lean_cache_ok = has_lean_toolchain(repo_root, require_dot_lake=True)
    arm_ok = has_arm_target()
    lean_cache_gated = {"autop_s3", "atpu_s4"}
    for gate in gates_data.get("gate", []):
        gid = gate["id"]
        cmd = list(gate.get("run", []))
        if not cmd or cmd[0] != "cargo":
            continue
        if gid == "suggest_checks":
            continue
        if gid == "autop_s1" and not lean_bin_ok:
            results.append({"name": f"tier4_gate_{gid}", "status": "BLOCKED_PREREQUISITE", "exit_code": 3, "reason": "lake binary absent on PATH"})
            continue
        if gid in lean_cache_gated and not lean_cache_ok:
            results.append({"name": f"tier4_gate_{gid}", "status": "BLOCKED_PREREQUISITE", "exit_code": 3, "reason": "Lean/.lake cache absent"})
            continue
        if gid == "atpu_s4_firmware" and not arm_ok:
            results.append({"name": f"tier4_gate_{gid}", "status": "BLOCKED_PREREQUISITE", "exit_code": 3, "reason": "thumbv8m.main-none-eabihf target not installed"})
            continue
        if "-j" not in cmd and cmd[1] in ("build", "test", "check"):
            cmd = [cmd[0], cmd[1], "-j", "1", *cmd[2:]]
        cmd_kind = "test" if cmd[1] == "test" else ("build" if cmd[1] == "build" else "check")
        results.append(
            _cargo_check_record(
                f"tier4_gate_{gid}",
                cmd,
                cwd=repo_root,
                env=env,
                timeout=gate.get("timeout", 1200),
                command_kind=cmd_kind,
                min_expected_tests=None,
            )
        )

    # 5. source_inventory.rs clean audit
    results.append(_run_source_inventory_audit(rust_root, profile=profile))
    return results


def _finalize_report(
    report_path: str | None,
    *,
    run_id: str,
    mode: str,
    profile: str,
    tier: str,
    git_meta: dict[str, Any],
    overall: str,
    exit_code: int,
    counts: dict[str, int],
    checks: list[Any],
    disk_free_bytes: int | None = None,
    error: str | None = None,
) -> None:
    if not report_path:
        return
    payload: dict[str, Any] = {
        **git_meta,
        "run_id": run_id,
        "mode": mode,
        "profile": profile,
        "tier": tier,
        "status": overall,
        "exit_code": exit_code,
        "counts": counts,
        "disk_free_bytes": disk_free_bytes,
        "checks": checks,
    }
    if error is not None:
        payload["error"] = error
    _write_json_atomic(Path(report_path), payload)


def _verify_preseeded_overwrite(
    label: str,
    rep_file: Path,
    cmd: list[str],
    *,
    env: dict[str, str],
    expected_status: str,
) -> None:
    rep_file.write_text(json.dumps({"status": "PASS", "run_id": "stale_preseeded"}), encoding="utf-8")
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=120, check=False)
    assert proc.returncode != 0, f"{label} expected non-zero exit, got {proc.returncode}: {proc.stdout}\n{proc.stderr}"
    loaded = json.loads(rep_file.read_text(encoding="utf-8"))
    assert loaded.get("status") != "PASS", f"{label} left stale PASS report: {loaded}"
    assert loaded.get("status") == expected_status, f"{label} expected status={expected_status!r}, got {loaded}"
    assert loaded.get("run_id") != "stale_preseeded", f"{label} preserved stale run_id: {loaded}"
    assert loaded.get("exit_code") == proc.returncode, f"{label} exit_code mismatch: {loaded} vs {proc.returncode}"


def _run_self_test_mode(
    rust_root: Path,
    repo_root: Path,
    report_state: dict[str, Any],
) -> tuple[str, int]:
    ok, notes = t12.run_self_tests()
    for n in notes:
        print(n)
    if not ok:
        raise AssertionError("test_tier1_tier2.run_self_tests() returned False")
    runner_checks: list[str] = []

    # 1. Verify runner helpers: _evaluate_source_inventory_results negative & positive controls
    # using the real dict[str, list[str]] schema emitted by tools/source_inventory.rs.
    si_fail_import, _ = _evaluate_source_inventory_results(
        rust_root,
        {"rust_files": 10},
        {"missing_crate_import_candidates": [{"head": "epk_engine", "source": "x.rs", "line": 1}], "missing_mod_candidates": [], "byte_identical_quarantine_groups": {}},
        [],
        [],
    )
    assert not si_fail_import, "source_inventory audit must fail on unresolved epk_engine crate import"
    si_fail_mod, _ = _evaluate_source_inventory_results(
        rust_root,
        {"rust_files": 10},
        {"missing_crate_import_candidates": [], "missing_mod_candidates": [{"source": "nonexistent/lib.rs", "line": 1, "name": "paper_derivation_controls"}], "byte_identical_quarantine_groups": {}},
        [],
        [],
    )
    assert not si_fail_mod, "source_inventory audit must fail on unresolved missing mod candidate"
    si_fail_dup, _ = _evaluate_source_inventory_results(
        rust_root,
        {"rust_files": 10},
        {"missing_crate_import_candidates": [], "missing_mod_candidates": [], "byte_identical_quarantine_groups": {"deadbeef": ["a.rs", "b.rs"]}},
        [],
        [],
    )
    assert not si_fail_dup, "source_inventory audit must fail on unexpected byte-identical group"
    si_fail_bad_schema, _ = _evaluate_source_inventory_results(
        rust_root,
        {"rust_files": 10},
        {"missing_crate_import_candidates": [], "missing_mod_candidates": [], "byte_identical_quarantine_groups": [{"sha256": "deadbeef", "paths": ["a.rs", "b.rs"]}]},
        [],
        [],
    )
    assert not si_fail_bad_schema, "source_inventory audit must fail closed when byte_identical_quarantine_groups is not a dict"
    si_pass_q04, _ = _evaluate_source_inventory_results(
        rust_root,
        {"rust_files": 10},
        {"missing_crate_import_candidates": [], "missing_mod_candidates": [], "byte_identical_quarantine_groups": {Q04_BUILD_RS_SHA256: ["crate_a/build.rs", "crate_b/build.rs"]}},
        [],
        [],
    )
    assert si_pass_q04, "source_inventory audit must allow Q-04 non-tfqm_import build.rs group"
    si_fail_q04_tfqm, _ = _evaluate_source_inventory_results(
        rust_root,
        {"rust_files": 10},
        {"missing_crate_import_candidates": [], "missing_mod_candidates": [], "byte_identical_quarantine_groups": {Q04_BUILD_RS_SHA256: ["crate_a/build.rs", "tfqm_import/crate_b/build.rs"]}},
        [],
        [],
    )
    assert not si_fail_q04_tfqm, "source_inventory audit must reject Q-04 build.rs group containing tfqm_import"
    msg_si = "PASS: runner source_inventory audit validates dict[str, list[str]] schema, Q-04 exemption, and rejects bad imports/mods/dups"
    print(msg_si)
    runner_checks.append(msg_si)

    # 2. End-to-end compile & execute tools/source_inventory.rs with rustc --edition 2021 on 3-file temp src/ fixtures
    si_rs = rust_root / "tools" / "source_inventory.rs"
    with tempfile.TemporaryDirectory(prefix="e2e_si_selftest_") as si_tmp:
        si_tmp_dir = Path(si_tmp)
        exe = si_tmp_dir / ("source_inventory.exe" if os.name == "nt" else "source_inventory")
        comp_rc, _, comp_err = run_cmd(
            ["rustc", "--edition", "2021", str(si_rs), "-O", "-o", str(exe)],
            cwd=rust_root,
            env=os.environ.copy(),
            timeout=300,
        )
        assert comp_rc == 0, f"rustc --edition 2021 source_inventory.rs failed: {comp_err}"

        clean_rust = si_tmp_dir / "clean_rust"
        (clean_rust / "src" / "demo_pkg").mkdir(parents=True)
        (clean_rust / "src" / "demo_pkg" / "lib.rs").write_text(
            "pub mod alpha;\npub mod beta;\npub fn root_ok() -> i32 { alpha::a() + beta::b() }\n",
            encoding="utf-8",
        )
        (clean_rust / "src" / "demo_pkg" / "alpha.rs").write_text("pub fn a() -> i32 { 1 }\n", encoding="utf-8")
        (clean_rust / "src" / "demo_pkg" / "beta.rs").write_text(
            "use crate::alpha;\npub fn b() -> i32 { alpha::a() + 1 }\n",
            encoding="utf-8",
        )
        clean_inv = si_tmp_dir / "clean_inv.jsonl"
        clean_miss = si_tmp_dir / "clean_miss.json"
        rc_c, out_c, err_c = run_cmd(
            [str(exe), str(clean_rust / "src"), str(clean_inv), str(clean_miss)],
            cwd=clean_rust,
            env=os.environ.copy(),
            timeout=120,
        )
        assert rc_c == 0, f"source_inventory clean run failed: {err_c}"
        sum_c = json.loads(out_c.strip().splitlines()[-1])
        miss_c = json.loads(clean_miss.read_text(encoding="utf-8"))
        assert isinstance(miss_c.get("byte_identical_quarantine_groups"), dict)
        assert sum_c.get("rust_files") == 3
        ok_c, det_c = _evaluate_source_inventory_results(clean_rust, sum_c, miss_c, [], [])
        assert ok_c, f"clean 3-file source_inventory output failed evaluation: {det_c}"

        dup_rust = si_tmp_dir / "dup_rust"
        (dup_rust / "src" / "dup_pkg").mkdir(parents=True)
        (dup_rust / "src" / "dup_pkg" / "lib.rs").write_text(
            "pub mod alpha;\npub mod dup;\npub fn root_dup() -> i32 { alpha::a() + dup::a() }\n",
            encoding="utf-8",
        )
        (dup_rust / "src" / "dup_pkg" / "alpha.rs").write_text("pub fn a() -> i32 { 7 }\n", encoding="utf-8")
        (dup_rust / "src" / "dup_pkg" / "dup.rs").write_text("pub fn a() -> i32 { 7 }\n", encoding="utf-8")
        dup_inv = si_tmp_dir / "dup_inv.jsonl"
        dup_miss = si_tmp_dir / "dup_miss.json"
        rc_d, out_d, err_d = run_cmd(
            [str(exe), str(dup_rust / "src"), str(dup_inv), str(dup_miss)],
            cwd=dup_rust,
            env=os.environ.copy(),
            timeout=120,
        )
        assert rc_d == 0, f"source_inventory dup run failed: {err_d}"
        sum_d = json.loads(out_d.strip().splitlines()[-1])
        miss_d = json.loads(dup_miss.read_text(encoding="utf-8"))
        assert isinstance(miss_d.get("byte_identical_quarantine_groups"), dict) and len(miss_d["byte_identical_quarantine_groups"]) == 1
        ok_d, det_d = _evaluate_source_inventory_results(dup_rust, sum_d, miss_d, [], [])
        assert not ok_d and det_d["unexpected_byte_identical_groups"] == 1, f"duplicate 3-file fixture should fail: {det_d}"

    msg_si_e2e = "PASS: rustc --edition 2021 compiles tools/source_inventory.rs and real missing_candidates.json integrates end-to-end"
    print(msg_si_e2e)
    runner_checks.append(msg_si_e2e)

    # 3. Exhaustive campaign_model.plan_crate_cargo_commands across every active m1_m4 plan entry + standalone/missing-manifest controls
    with tempfile.TemporaryDirectory(prefix="e2e_cmd_selftest_") as cmd_tmp:
        cmd_root = Path(cmd_tmp)
        standalone_dir = cmd_root / "src" / "standalone_demo"
        standalone_dir.mkdir(parents=True)
        (standalone_dir / "Cargo.toml").write_text(
            '[workspace]\n[package]\nname = "standalone_demo"\nversion = "0.1.0"\nedition = "2021"\n',
            encoding="utf-8",
        )
        sa_specs = plan_crate_cargo_commands(
            cmd_root,
            rust_root / "Cargo.toml",
            {"package": "standalone_demo", "tier": "L0_core_utils", "target_path": "src/standalone_demo"},
        )
        assert any("--manifest-path" in s.cmd and str(standalone_dir / "Cargo.toml") in s.cmd and "--lib" not in s.cmd for s in sa_specs), sa_specs
        missing_raised = False
        try:
            plan_crate_cargo_commands(
                cmd_root,
                rust_root / "Cargo.toml",
                {"package": "ghost_pkg", "tier": "L0_core_utils", "target_path": "src/ghost_pkg"},
            )
        except CommandPlanError:
            missing_raised = True
        assert missing_raised, "plan_crate_cargo_commands must raise CommandPlanError on missing manifest"

    plan = t12.load_json_strict(rust_root / "migration_plan.json")
    ws_model = discover_workspace_model(rust_root, plan, profile="m1_m4")
    checked_active = 0
    seen_canonical: dict[str, str] = {}
    for item in plan["workspace_layers"]:
        if item["package"] in t12.M1_M4_DEFERRED_PACKAGES:
            continue
        mf_toml = t12.load_toml_strict(rust_root / item["target_path"] / "Cargo.toml")
        declared_pkg = mf_toml["package"]["name"]
        specs = plan_crate_cargo_commands(rust_root, rust_root / "Cargo.toml", item, ws_model=ws_model)
        assert specs and all(s.canonical_package == declared_pkg for s in specs), specs
        for s in specs:
            if "-p" in s.cmd:
                p_idx = s.cmd.index("-p")
                assert s.cmd[p_idx + 1] == declared_pkg, (item["package"], declared_pkg, s.cmd)
        seen_canonical[item["package"]] = declared_pkg
        checked_active += 1
    assert seen_canonical.get("three_role_gate") == "tfqm_three_role_gate", seen_canonical.get("three_role_gate")
    assert seen_canonical.get("engine_integration_tests") == "tfqm_engine_integration_tests", seen_canonical.get("engine_integration_tests")
    msg_cmds = f"PASS: plan_crate_cargo_commands verified on all {checked_active} active m1_m4 crates including alias resolution and missing-manifest refusal"
    print(msg_cmds)
    runner_checks.append(msg_cmds)

    # 4. e2e_campaign active manifest + templates hygiene
    e2e_toml = t12.load_toml_strict(CAMPAIGN_DIR / "Cargo.toml")
    assert "workspace" not in e2e_toml, "e2e_campaign/Cargo.toml must not declare standalone [workspace]"
    assert "full_migration" not in e2e_toml.get("features", {}), "Active e2e_campaign/Cargo.toml must not declare deferred full_migration feature"
    tpl_toml = t12.load_toml_strict(CAMPAIGN_DIR / "Cargo.full_migration.toml.template")
    assert "full_migration" in tpl_toml.get("features", {}), "Cargo.full_migration.toml.template missing full_migration feature"
    assert (CAMPAIGN_DIR / "tests" / "tier3_full_migration.rs.template").is_file(), "tests/tier3_full_migration.rs.template missing"
    root_toml = t12.load_toml_strict(rust_root / "Cargo.toml")
    assert "tests/e2e_campaign" in root_toml.get("workspace", {}).get("members", []), "tests/e2e_campaign must be in workspace.members"
    e2e_rs = t12.collect_rs_files(CAMPAIGN_DIR, subdirs=("src", "tests"), exclude_e2e_campaign=False)
    assert t12.scan_todo_unimplemented(e2e_rs, CAMPAIGN_DIR) == [], "todo!/unimplemented! found in e2e_campaign"
    empty_hits, taut_hits = t12.scan_empty_and_tautological_tests(e2e_rs, CAMPAIGN_DIR)
    assert empty_hits == [] and taut_hits == [], f"Test-quality violation in e2e_campaign: {empty_hits} {taut_hits}"
    msg_hygiene = f"PASS: e2e_campaign Cargo.toml, full templates & {len(e2e_rs)} Rust files pass self-hygiene"
    print(msg_hygiene)
    runner_checks.append(msg_hygiene)

    # 5. Vacuous zero-test & full-profile BLOCKED_PREREQUISITE & fail-closed controls
    class _EmptyCase(unittest.TestCase):
        pass

    empty_rec = run_unittest_tier(1, test_case_cls=_EmptyCase)
    assert empty_rec["status"] == "FAIL" and empty_rec["tests_run"] == 0, empty_rec

    agg_status, agg_rc, agg_counts = aggregate_campaign_results([
        {"name": "ok_gate", "status": "PASS"},
        {"name": "autop_s1", "status": "BLOCKED_PREREQUISITE"},
        {"name": "deferred_m5", "status": "NOT_SELECTED"},
    ])
    assert agg_status == "BLOCKED_PREREQUISITE" and agg_rc == 3 and agg_counts["BLOCKED_PREREQUISITE"] == 1

    zero_test_cmd = [
        sys.executable,
        "-c",
        'print("running 0 tests\\n\\ntest result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s")',
        "--offline",
        "-j",
        "1",
    ]
    vac_fail = _cargo_check_record(
        "vacuous_required_probe",
        zero_test_cmd,
        cwd=rust_root,
        env=os.environ.copy(),
        timeout=30,
        command_kind="test",
        min_expected_tests=1,
    )
    assert vac_fail["status"] == "FAIL" and vac_fail.get("error_kind") == "VACUOUS_ZERO_TESTS" and vac_fail.get("executed_tests_passed") == 0, vac_fail
    vac_opt = _cargo_check_record(
        "vacuous_optional_probe",
        zero_test_cmd,
        cwd=rust_root,
        env=os.environ.copy(),
        timeout=30,
        command_kind="test",
        min_expected_tests=None,
    )
    assert vac_opt["status"] == "PASS" and vac_opt.get("executed_tests_passed") == 0, vac_opt
    check_only = _cargo_check_record(
        "check_only_probe",
        zero_test_cmd,
        cwd=rust_root,
        env=os.environ.copy(),
        timeout=30,
        command_kind="check",
        min_expected_tests=None,
    )
    assert check_only["status"] == "PASS", check_only
    real_count_cmd = [
        sys.executable,
        "-c",
        'print("test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s")',
        "--offline",
        "-j",
        "1",
    ]
    req_pass = _cargo_check_record(
        "required_threshold_pass_probe",
        real_count_cmd,
        cwd=rust_root,
        env=os.environ.copy(),
        timeout=30,
        command_kind="test",
        min_expected_tests=3,
    )
    assert req_pass["status"] == "PASS" and req_pass.get("executed_tests_passed") == 3, req_pass

    full_t3 = run_tier3(rust_root, os.environ.copy(), profile="full")
    assert len(full_t3) == 1 and full_t3[0]["status"] == "BLOCKED_PREREQUISITE" and full_t3[0]["exit_code"] == 3, full_t3
    full_t4 = run_tier4(rust_root, repo_root, os.environ.copy(), profile="full")
    assert len(full_t4) == 1 and full_t4[0]["status"] == "BLOCKED_PREREQUISITE" and full_t4[0]["exit_code"] == 3, full_t4

    timeout_rec = _cargo_check_record(
        "timeout_probe",
        [sys.executable, "-c", "import time; time.sleep(2)", "--offline", "-j", "1"],
        cwd=rust_root,
        env=os.environ.copy(),
        timeout=1,
    )
    assert timeout_rec["status"] == "FAIL" and timeout_rec.get("error_kind") == "TIMEOUT", timeout_rec
    missing_rec = _cargo_check_record(
        "missing_bin_probe",
        ["nonexistent_binary_omega_e2e_probe", "--offline", "-j", "1"],
        cwd=rust_root,
        env=os.environ.copy(),
        timeout=5,
    )
    assert missing_rec["status"] == "FAIL" and missing_rec.get("error_kind") == "MISSING_BINARY", missing_rec

    # 6. R2-05 subprocess --json-report preseeded-"PASS" overwrite controls across all failure paths
    with tempfile.TemporaryDirectory(prefix="e2e_report_overwrite_") as rep_tmp:
        rep_file = Path(rep_tmp) / "sub" / "report.json"
        rep_file.parent.mkdir(parents=True, exist_ok=True)

        empty_path_env = {"PATH": ""}
        if os.environ.get("SystemRoot"):
            empty_path_env["SystemRoot"] = os.environ["SystemRoot"]
        _verify_preseeded_overwrite(
            "empty_PATH_missing_rustc",
            rep_file,
            [sys.executable, str(CAMPAIGN_DIR / "runner.py"), "--self-test", "--json-report", str(rep_file)],
            env=empty_path_env,
            expected_status="FAIL",
        )

        py_assert = (
            "import sys; "
            f"sys.path.insert(0, {str(CAMPAIGN_DIR)!r}); "
            "import runner, test_tier1_tier2 as t12; "
            "t12.run_self_tests = lambda: (_ for _ in ()).throw(AssertionError('injected selftest failure')); "
            f"sys.exit(runner.main(['--self-test', '--json-report', {str(rep_file)!r}]))"
        )
        _verify_preseeded_overwrite(
            "selftest_assertion_failure",
            rep_file,
            [sys.executable, "-c", py_assert],
            env=os.environ.copy(),
            expected_status="FAIL",
        )

        py_timeout = (
            "import sys; "
            f"sys.path.insert(0, {str(CAMPAIGN_DIR)!r}); "
            "import runner; "
            "orig = runner._cargo_check_record; "
            "runner.run_tier3 = lambda rr, env, profile='m1_m4': [orig('t_probe', [sys.executable, '-c', 'import time; time.sleep(2)', '--offline', '-j', '1'], cwd=rr, env=env, timeout=1)]; "
            f"sys.exit(runner.main(['--tier', '3', '--json-report', {str(rep_file)!r}]))"
        )
        _verify_preseeded_overwrite(
            "tier3_timeout_failure",
            rep_file,
            [sys.executable, "-c", py_timeout],
            env=os.environ.copy(),
            expected_status="FAIL",
        )

        py_disk_preflight = (
            "import sys; "
            f"sys.path.insert(0, {str(CAMPAIGN_DIR)!r}); "
            "import runner; "
            "runner.check_disk_preflight = lambda *_a, **_kw: (False, 128); "
            f"sys.exit(runner.main(['--tier', '3', '--json-report', {str(rep_file)!r}]))"
        )
        _verify_preseeded_overwrite(
            "disk_preflight_blocked",
            rep_file,
            [sys.executable, "-c", py_disk_preflight],
            env=os.environ.copy(),
            expected_status="BLOCKED_PREREQUISITE",
        )

        _verify_preseeded_overwrite(
            "full_profile_tier3_blocked",
            rep_file,
            [sys.executable, str(CAMPAIGN_DIR / "runner.py"), "--profile", "full", "--tier", "3", "--json-report", str(rep_file)],
            env=os.environ.copy(),
            expected_status="BLOCKED_PREREQUISITE",
        )

    msg_failclosed = (
        "PASS: runner fail-closed controls (empty unittest, vacuous 0-test detection, full-profile prerequisite block, "
        "TimeoutExpired/FileNotFoundError, and 5 preseeded-PASS report overwrite subprocess tests)"
    )
    print(msg_failclosed)
    runner_checks.append(msg_failclosed)

    all_checks = notes + runner_checks
    passed_notes = sum(1 for n in notes if n.startswith("PASS:"))
    total_self = len(all_checks)
    print(f"SELF-TEST SUMMARY: {passed_notes + len(runner_checks)}/{total_self} passed")
    report_state["checks"] = all_checks
    report_state["counts"] = {"PASS": total_self, "FAIL": 0, "BLOCKED_PREREQUISITE": 0, "NOT_SELECTED": 0}
    return "PASS", 0


def _run_campaign_mode(
    args: argparse.Namespace,
    rust_root: Path,
    repo_root: Path,
    report_state: dict[str, Any],
) -> tuple[str, int]:
    tiers = ["1", "2", "3", "4"] if args.tier == "all" else [args.tier]
    need_cargo = any(t in ("3", "4") for t in tiers)
    disk_ok, free_bytes = check_disk_preflight(rust_root, args.target_dir)
    report_state["disk_free_bytes"] = free_bytes
    print(f"Pre-flight disk free: {free_bytes / (1024**3):.2f} GiB (min 5.00 GiB)", flush=True)
    if need_cargo and not disk_ok:
        print("FAIL: insufficient disk space (< 5 GiB) for Cargo compilation", file=sys.stderr)
        report_state["checks"] = [
            {"name": "disk_preflight", "status": "BLOCKED_PREREQUISITE", "reason": "less than 5 GiB free"}
        ]
        report_state["counts"] = {"PASS": 0, "FAIL": 0, "BLOCKED_PREREQUISITE": 1, "NOT_SELECTED": 0}
        return "BLOCKED_PREREQUISITE", 2

    env = cargo_env(args.target_dir)
    all_checks: list[dict[str, Any]] = []
    if "1" in tiers:
        all_checks.append(run_unittest_tier(1))
    if "2" in tiers:
        all_checks.append(run_unittest_tier(2))
    if "3" in tiers:
        all_checks.extend(run_tier3(rust_root, env, profile=args.profile))
    if "4" in tiers:
        all_checks.extend(run_tier4(rust_root, repo_root, env, profile=args.profile))

    overall, exit_code, counts = aggregate_campaign_results(all_checks)
    report_state["checks"] = all_checks
    report_state["counts"] = counts
    return overall, exit_code


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Omega Codex Rust Migration E2E Campaign Runner")
    parser.add_argument("--tier", choices=("1", "2", "3", "4", "all"), default="1")
    parser.add_argument("--profile", choices=t12.VALID_PROFILES, default="m1_m4")
    parser.add_argument("--self-test", action="store_true", help="Run positive & negative controls on disposable fixtures")
    parser.add_argument("--json-report", type=str, default=None, help="Optional path to write JSON report")
    parser.add_argument("--target-dir", type=str, default=None, help="Optional isolated CARGO_TARGET_DIR")
    args = parser.parse_args(argv)

    run_id = uuid.uuid4().hex
    mode = "self-test" if args.self_test else "campaign"
    git_meta: dict[str, Any] = {"commit_sha": "unknown", "dirty": None}
    report_state: dict[str, Any] = {
        "overall": "FAIL",
        "exit_code": 1,
        "counts": {st: 0 for st in VALID_STATUSES},
        "checks": [],
        "disk_free_bytes": None,
        "error": None,
    }

    try:
        t12.set_profile(args.profile)
        rust_root = t12.default_rust_root()
        repo_root = t12.default_repo_root(rust_root)
        git_meta = _git_head_metadata(repo_root)
        if args.self_test:
            overall, exit_code = _run_self_test_mode(rust_root, repo_root, report_state)
        else:
            overall, exit_code = _run_campaign_mode(args, rust_root, repo_root, report_state)
        report_state["overall"] = overall
        report_state["exit_code"] = exit_code
    except Exception as exc:
        err_msg = f"{type(exc).__name__}: {exc}"
        print(f"ERROR: {err_msg}", file=sys.stderr, flush=True)
        report_state["error"] = err_msg
        if isinstance(report_state["checks"], list):
            report_state["checks"].append(
                {
                    "name": "runner_unhandled_exception",
                    "status": "FAIL",
                    "exit_code": 1,
                    "detail": err_msg,
                }
            )
            overall, _, counts = aggregate_campaign_results(
                [c for c in report_state["checks"] if isinstance(c, dict)]
            )
            report_state["overall"] = overall if overall != "PASS" else "FAIL"
            report_state["counts"] = counts
        else:
            report_state["overall"] = "FAIL"
        report_state["exit_code"] = 1
    finally:
        counts = report_state["counts"]
        if not args.self_test:
            print(
                f"\nE2E CAMPAIGN RESULT: {report_state['overall']} (profile={args.profile}, "
                f"total={len(report_state['checks'])}, pass={counts.get('PASS', 0)}, "
                f"fail={counts.get('FAIL', 0)}, blocked_prerequisite={counts.get('BLOCKED_PREREQUISITE', 0)}, "
                f"not_selected={counts.get('NOT_SELECTED', 0)})",
                flush=True,
            )
        _finalize_report(
            args.json_report,
            run_id=run_id,
            mode=mode,
            profile=args.profile,
            tier=args.tier,
            git_meta=git_meta,
            overall=report_state["overall"],
            exit_code=report_state["exit_code"],
            counts=counts,
            checks=report_state["checks"],
            disk_free_bytes=report_state["disk_free_bytes"],
            error=report_state["error"],
        )

    return int(report_state["exit_code"])


if __name__ == "__main__":
    sys.exit(main())
