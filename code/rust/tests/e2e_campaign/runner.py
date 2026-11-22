#!/usr/bin/env python3
"""Opaque-box E2E Campaign Runner (Tiers 1-4 + --self-test).

Usage:
  py -3.12 code/rust/tests/e2e_campaign/runner.py --tier <1|2|3|4|all> [--profile <m1_m4|full>] [--self-test] [--json-report <path>] [--target-dir <path>]
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path
from typing import Any

# Ensure sibling import works regardless of CWD
CAMPAIGN_DIR = Path(__file__).resolve().parent
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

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


def _cargo_check_record(
    name: str,
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout: int = 1200,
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
    tail = "\n".join((out + "\n" + err).strip().splitlines()[-25:])
    print(f"[{status}] {name} (exit={rc})", flush=True)
    if rc != 0 and tail:
        print(tail, flush=True)
    record: dict[str, Any] = {
        "name": name,
        "status": status,
        "exit_code": rc,
        "cmd": cmd,
        "tail": tail,
    }
    if RUNNER_ERROR_TIMEOUT_PREFIX in err:
        record["error_kind"] = "TIMEOUT"
    elif RUNNER_ERROR_MISSING_BINARY_PREFIX in err:
        record["error_kind"] = "MISSING_BINARY"
    return record


def run_tier3(rust_root: Path, env: dict[str, str], *, profile: str = "m1_m4") -> list[dict[str, Any]]:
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
        )
    )

    # 2. Core governance contracts lib tests (enabled in workspace)
    results.append(
        _cargo_check_record(
            "tier3_engine_contracts_lib",
            ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "-p", "engine_contracts", "--lib"],
            cwd=rust_root,
            env=env,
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


def _crate_cargo_commands(
    rust_root: Path, root_manifest: Path, item: dict[str, Any]
) -> list[tuple[str, list[str]]]:
    pkg = item["package"]
    tier_name = item["tier"]
    crate_dir = rust_root / item["target_path"]
    crate_mf = crate_dir / "Cargo.toml"
    if not crate_mf.is_file():
        return [
            (
                f"tier4_{tier_name}_{pkg}",
                ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(root_manifest), "-p", pkg, "--lib"],
            )
        ]

    crate_toml = t12.load_toml_strict(crate_mf)
    is_standalone = "workspace" in crate_toml
    has_lib = (
        ("lib" in crate_toml)
        or (crate_dir / "src" / "lib.rs").is_file()
        or (crate_dir / "lib.rs").is_file()
    )
    autotests_enabled = crate_toml.get("package", {}).get("autotests", True)
    has_tests = bool(crate_toml.get("test")) or (
        autotests_enabled
        and (crate_dir / "tests").is_dir()
        and any((crate_dir / "tests").glob("*.rs"))
    )
    bins = crate_toml.get("bin", [])
    device_only_bin = (
        not has_lib
        and not has_tests
        and bool(bins)
        and all(
            b.get("test") is False and bool(b.get("required-features"))
            for b in bins
            if isinstance(b, dict)
        )
    )

    if device_only_bin:
        base_cmd = ["cargo", "check", "--offline", "-j", "1", "--manifest-path"]
        if is_standalone:
            return [(f"tier4_{tier_name}_{pkg}_host_check", [*base_cmd, str(crate_mf)])]
        return [(f"tier4_{tier_name}_{pkg}_host_check", [*base_cmd, str(root_manifest), "-p", pkg])]

    if is_standalone:
        return [
            (
                f"tier4_{tier_name}_{pkg}_check",
                ["cargo", "check", "--offline", "-j", "1", "--manifest-path", str(crate_mf), "--all-targets"],
            ),
            (
                f"tier4_{tier_name}_{pkg}",
                ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(crate_mf)],
            ),
        ]

    if pkg == "omega_codex_kernels":
        # Integration [[test]] targets of omega_codex_kernels run in tier4_omega_codex_kernels_tests.
        return [
            (
                f"tier4_{tier_name}_{pkg}",
                ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(root_manifest), "-p", pkg, "--lib"],
            )
        ]

    if has_lib and has_tests:
        return [
            (
                f"tier4_{tier_name}_{pkg}",
                ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(root_manifest), "-p", pkg, "--lib", "--tests"],
            )
        ]
    if has_lib:
        return [
            (
                f"tier4_{tier_name}_{pkg}",
                ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(root_manifest), "-p", pkg, "--lib"],
            )
        ]
    return [
        (
            f"tier4_{tier_name}_{pkg}",
            ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(root_manifest), "-p", pkg],
        )
    ]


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
    results: list[dict[str, Any]] = []
    root_manifest = rust_root / "Cargo.toml"
    plan = t12.load_json_strict(rust_root / "migration_plan.json")

    # 1. Full workspace check & build
    results.append(
        _cargo_check_record(
            "tier4_workspace_check_all_targets",
            ["cargo", "check", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "--workspace", "--all-targets"],
            cwd=rust_root,
            env=env,
        )
    )
    results.append(
        _cargo_check_record(
            "tier4_workspace_build",
            ["cargo", "build", "--offline", "--locked", "-j", "1", "--manifest-path", str(root_manifest), "--workspace"],
            cwd=rust_root,
            env=env,
        )
    )

    # 2. Sequential L0..L6 crate-by-crate cargo check/test (handling standalone [workspace], bin-only, and tests/)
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
            for check_name, cmd in _crate_cargo_commands(rust_root, root_manifest, item):
                results.append(_cargo_check_record(check_name, cmd, cwd=rust_root, env=env))

    # 3. All 11 L7 integration suites + ALL omega_codex_kernels [[test]] targets
    for item in by_tier["L7_integration_and_replay_tests"]:
        mf = rust_root / item["target_path"] / "Cargo.toml"
        results.append(
            _cargo_check_record(
                f"tier4_L7_{item['package']}",
                ["cargo", "test", "--offline", "-j", "1", "--manifest-path", str(mf)],
                cwd=rust_root,
                env=env,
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
        results.append(_cargo_check_record(f"tier4_gate_{gid}", cmd, cwd=repo_root, env=env, timeout=gate.get("timeout", 1200)))

    # 5. source_inventory.rs clean audit
    results.append(_run_source_inventory_audit(rust_root, profile=profile))
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="Omega Codex Rust Migration E2E Campaign Runner")
    parser.add_argument("--tier", choices=("1", "2", "3", "4", "all"), default="1")
    parser.add_argument("--profile", choices=t12.VALID_PROFILES, default="m1_m4")
    parser.add_argument("--self-test", action="store_true", help="Run positive & negative controls on disposable fixtures")
    parser.add_argument("--json-report", type=str, default=None, help="Optional path to write JSON report")
    parser.add_argument("--target-dir", type=str, default=None, help="Optional isolated CARGO_TARGET_DIR")
    args = parser.parse_args()
    t12.set_profile(args.profile)

    rust_root = t12.default_rust_root()
    repo_root = t12.default_repo_root(rust_root)
    git_meta = _git_head_metadata(repo_root)

    if args.self_test:
        ok, notes = t12.run_self_tests()
        for n in notes:
            print(n)
        runner_checks: list[str] = []

        # Verify runner helpers: _evaluate_source_inventory_results negative & positive controls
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

        # End-to-end compile & execute tools/source_inventory.rs with rustc --edition 2021 on 3-file temp src/ fixtures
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

            # Clean 3-file fixture -> must PASS _evaluate_source_inventory_results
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

            # Duplicate 3-file fixture -> real dict[str, list[str]] duplicate group must FAIL evaluation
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

        # Verify standalone [workspace] (disposable fixture) & real workspace member/bin-only command generation
        with tempfile.TemporaryDirectory(prefix="e2e_cmd_selftest_") as cmd_tmp:
            cmd_root = Path(cmd_tmp)
            standalone_dir = cmd_root / "src" / "standalone_demo"
            standalone_dir.mkdir(parents=True)
            (standalone_dir / "Cargo.toml").write_text(
                '[workspace]\n[package]\nname = "standalone_demo"\nversion = "0.1.0"\nedition = "2021"\n',
                encoding="utf-8",
            )
            sa_cmds = _crate_cargo_commands(cmd_root, rust_root / "Cargo.toml", {"package": "standalone_demo", "tier": "L0_core_utils", "target_path": "src/standalone_demo"})
            assert any("--manifest-path" in c and str(standalone_dir / "Cargo.toml") in c and "--lib" not in c for _, c in sa_cmds), sa_cmds

        ravera_cmds = _crate_cargo_commands(rust_root, rust_root / "Cargo.toml", {"package": "tfqm_ravera_dfm", "tier": "L0_core_utils", "target_path": "src/ravera_dfm"})
        assert any("-p" in c and "tfqm_ravera_dfm" in c for _, c in ravera_cmds), ravera_cmds
        atpu_fw_cmds = _crate_cargo_commands(rust_root, rust_root / "Cargo.toml", {"package": "omega_atpu_c5_firmware", "tier": "L2_algebra_categories_and_core", "target_path": "src/atpu/atpu_c5_firmware"})
        assert len(atpu_fw_cmds) == 1 and "--lib" not in atpu_fw_cmds[0][1] and atpu_fw_cmds[0][1][1] == "check", atpu_fw_cmds
        slope_cmds = _crate_cargo_commands(rust_root, rust_root / "Cargo.toml", {"package": "energy_slope_harness", "tier": "L0_core_utils", "target_path": "src/tools/energy_slope_harness"})
        assert all("--lib" not in c for _, c in slope_cmds), slope_cmds
        msg_cmds = "PASS: runner _crate_cargo_commands handles standalone [workspace] and bin-only crates"
        print(msg_cmds)
        runner_checks.append(msg_cmds)

        # Verify e2e_campaign is a workspace member without standalone [workspace] & passes self-hygiene
        e2e_toml = t12.load_toml_strict(CAMPAIGN_DIR / "Cargo.toml")
        assert "workspace" not in e2e_toml, "e2e_campaign/Cargo.toml must not declare standalone [workspace]"
        assert "full_migration" in e2e_toml.get("features", {}), "e2e_campaign/Cargo.toml must declare full_migration feature"
        root_toml = t12.load_toml_strict(rust_root / "Cargo.toml")
        assert "tests/e2e_campaign" in root_toml.get("workspace", {}).get("members", []), "tests/e2e_campaign must be in workspace.members"
        e2e_rs = t12.collect_rs_files(CAMPAIGN_DIR, subdirs=("src", "tests"), exclude_e2e_campaign=False)
        assert t12.scan_todo_unimplemented(e2e_rs, CAMPAIGN_DIR) == [], "todo!/unimplemented! found in e2e_campaign"
        empty_hits, taut_hits = t12.scan_empty_and_tautological_tests(e2e_rs, CAMPAIGN_DIR)
        assert empty_hits == [] and taut_hits == [], f"Test-quality violation in e2e_campaign: {empty_hits} {taut_hits}"
        msg_hygiene = f"PASS: e2e_campaign Cargo.toml workspace membership & {len(e2e_rs)} Rust files pass self-hygiene"
        print(msg_hygiene)
        runner_checks.append(msg_hygiene)

        # Verify empty unittest discovery fails closed, BLOCKED_PREREQUISITE prevents PASS, and timeout/atomic report work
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

        with tempfile.TemporaryDirectory(prefix="e2e_report_atomic_") as rep_tmp:
            rep_file = Path(rep_tmp) / "sub" / "report.json"
            _write_json_atomic(rep_file, {"status": agg_status, "timeout": timeout_rec["status"]})
            loaded_rep = json.loads(rep_file.read_text(encoding="utf-8"))
            assert loaded_rep["status"] == "BLOCKED_PREREQUISITE"

        msg_failclosed = "PASS: runner fail-closed controls (empty unittest, BLOCKED_PREREQUISITE exit 3, TimeoutExpired/FileNotFoundError, atomic report)"
        print(msg_failclosed)
        runner_checks.append(msg_failclosed)

        passed_notes = sum(1 for n in notes if n.startswith("PASS:"))
        total_self = len(notes) + len(runner_checks)
        print(f"SELF-TEST SUMMARY: {passed_notes + len(runner_checks)}/{total_self} passed")
        if args.json_report:
            _write_json_atomic(
                Path(args.json_report),
                {
                    **git_meta,
                    "mode": "self-test",
                    "profile": args.profile,
                    "status": "PASS" if ok else "FAIL",
                    "checks": notes + runner_checks,
                },
            )
        return 0 if ok else 1

    tiers = ["1", "2", "3", "4"] if args.tier == "all" else [args.tier]
    need_cargo = any(t in ("3", "4") for t in tiers)
    disk_ok, free_bytes = check_disk_preflight(rust_root, args.target_dir)
    print(f"Pre-flight disk free: {free_bytes / (1024**3):.2f} GiB (min 5.00 GiB)", flush=True)
    if need_cargo and not disk_ok:
        print("FAIL: insufficient disk space (< 5 GiB) for Cargo compilation", file=sys.stderr)
        if args.json_report:
            _write_json_atomic(
                Path(args.json_report),
                {
                    **git_meta,
                    "profile": args.profile,
                    "tier": args.tier,
                    "status": "BLOCKED_PREREQUISITE",
                    "disk_free_bytes": free_bytes,
                    "checks": [{"name": "disk_preflight", "status": "BLOCKED_PREREQUISITE", "reason": "less than 5 GiB free"}],
                },
            )
        return 2

    env = cargo_env(args.target_dir)
    all_checks: list[dict[str, Any]] = []
    overall = "FAIL"
    exit_code = 1
    counts: dict[str, int] = {st: 0 for st in VALID_STATUSES}

    try:
        if "1" in tiers:
            all_checks.append(run_unittest_tier(1))
        if "2" in tiers:
            all_checks.append(run_unittest_tier(2))
        if "3" in tiers:
            all_checks.extend(run_tier3(rust_root, env, profile=args.profile))
        if "4" in tiers:
            all_checks.extend(run_tier4(rust_root, repo_root, env, profile=args.profile))
        overall, exit_code, counts = aggregate_campaign_results(all_checks)
    except Exception as exc:
        all_checks.append(
            {
                "name": "runner_unhandled_exception",
                "status": "FAIL",
                "exit_code": 1,
                "detail": f"{type(exc).__name__}: {exc}",
            }
        )
        overall, exit_code, counts = aggregate_campaign_results(all_checks)
        raise
    finally:
        print(
            f"\nE2E CAMPAIGN RESULT: {overall} (profile={args.profile}, total={len(all_checks)}, "
            f"pass={counts['PASS']}, fail={counts['FAIL']}, blocked_prerequisite={counts['BLOCKED_PREREQUISITE']}, "
            f"not_selected={counts['NOT_SELECTED']})",
            flush=True,
        )
        if args.json_report:
            _write_json_atomic(
                Path(args.json_report),
                {
                    **git_meta,
                    "profile": args.profile,
                    "tier": args.tier,
                    "status": overall,
                    "counts": counts,
                    "disk_free_bytes": free_bytes,
                    "checks": all_checks,
                },
            )

    return exit_code


if __name__ == "__main__":
    sys.exit(main())
