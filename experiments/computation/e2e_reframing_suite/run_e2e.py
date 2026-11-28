#!/usr/bin/env python3
"""Primary CLI runner for the Opaque-Box 4-Tier E2E Reframing Test Suite (FI-17).

Supports:
- Default (live execution of Tiers 1-4 against --repo-root, exiting 0 iff 100% pass)
- --tier {1,2,3,4,5,all}
- --json (deterministic UTF-8 LF-only float-free JSON output)
- --dry-run (inventory of all 198 tests and FI-01..FI-16 counts with zero live builds)
- --self-test (AST/hygiene audit + Oracles A-E + empty-repo 0/198 + mock_pass & mock_alt 198/198 + 44/44 kills)
- --repo-root, --scratch-dir, --lean-bin-dir, --cargo-bin-dir, --expected-branch, --base-commit
"""

from __future__ import annotations

import argparse
import importlib
import importlib.util
import os
from pathlib import Path
import shutil
import sys
import time
from typing import Any


SUITE_DIR = Path(__file__).resolve().parent
DEFAULT_REPO_ROOT = SUITE_DIR.parent.parent.parent


def _bootstrap_package_name() -> str:
    if __package__:
        return __package__
    pkg_name = "e2e_reframing_suite_pkg"
    if pkg_name not in sys.modules:
        init_py = SUITE_DIR.joinpath("__init__.py")
        spec = importlib.util.spec_from_file_location(
            pkg_name,
            str(init_py),
            submodule_search_locations=[str(SUITE_DIR)],
        )
        if spec is None or spec.loader is None:
            raise RuntimeError(f"Unable to initialize package spec from {init_py}")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[pkg_name] = mod
        spec.loader.exec_module(mod)
    return pkg_name


def _load_suite_modules() -> dict[str, Any]:
    pkg = _bootstrap_package_name()
    mods: dict[str, Any] = {
        "common": importlib.import_module(f"{pkg}.e2e_common"),
        "oracles": importlib.import_module(f"{pkg}.e2e_oracles"),
        "selftest": importlib.import_module(f"{pkg}.e2e_selftest_mocks"),
        "tier1": importlib.import_module(f"{pkg}.tier1_feature_coverage"),
        "tier2": importlib.import_module(f"{pkg}.tier2_boundary_corner"),
        "tier3": importlib.import_module(f"{pkg}.tier3_cross_feature"),
        "tier4": importlib.import_module(f"{pkg}.tier4_real_world_scenarios"),
    }
    tier5_file = SUITE_DIR.joinpath("tier5_adversarial_hardening.py")
    if tier5_file.exists():
        mods["tier5"] = importlib.import_module(f"{pkg}.tier5_adversarial_hardening")
    else:
        mods["tier5"] = None
    return mods


def _build_parser(common_mod: Any) -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="run_e2e.py",
        description="Opaque-box E2E test runner for the Computation Monograph tensor reframing slice.",
    )
    parser.add_argument(
        "--tier",
        choices=("1", "2", "3", "4", "5", "all"),
        default="all",
        help="Select a single tier (1..5) or all available tiers (default: all).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit deterministic UTF-8 LF-only float-free JSON output.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="List all registered E2E tests and per-feature coverage counts without executing commands.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run hermetic AST/hygiene audit, Oracles A-E, empty-repo 0/198, mock_pass/alt 198/198, and 44 kills.",
    )
    parser.add_argument(
        "--repo-root",
        default=str(DEFAULT_REPO_ROOT),
        help="Target repository root under test.",
    )
    parser.add_argument(
        "--scratch-dir",
        default=None,
        help="Optional scratch parent directory inside /home/antigravity/.gemini/jetski/scratch.",
    )
    parser.add_argument(
        "--lean-bin-dir",
        default=str(common_mod.DEFAULT_LEAN_BIN_DIR),
        help="Directory containing lean and lake executables.",
    )
    parser.add_argument(
        "--cargo-bin-dir",
        default=str(common_mod.DEFAULT_CARGO_BIN_DIR),
        help="Directory containing cargo and rustc executables.",
    )
    parser.add_argument(
        "--expected-branch",
        default=common_mod.DEFAULT_EXPECTED_BRANCH,
        help="Expected git feature branch name.",
    )
    parser.add_argument(
        "--base-commit",
        default=common_mod.PINNED_BASE_COMMIT,
        help="Expected merge-base commit hash.",
    )
    parser.add_argument(
        "--lock-timeout-sec",
        type=int,
        default=600,
        help="Max seconds to wait for concurrent cargo/lake builds to finish.",
    )
    parser.add_argument(
        "--enforce-build-lock",
        action="store_true",
        help="Enforce global single-heavy-build ps polling even when toolchains reside in scratch.",
    )
    parser.add_argument(
        "--codex-tools-root",
        default=None,
        help="Optional explicit root containing apps/codex_search/atlas tools.",
    )
    return parser


def _execute_one_spec(common_mod: Any, spec: Any, ctx: Any) -> Any:
    t0 = time.monotonic_ns()
    try:
        ev = spec.fn(ctx)
        t1 = time.monotonic_ns()
        return common_mod.TestResult(
            test_id=spec.test_id,
            tier=spec.tier,
            feature_ids=spec.feature_ids,
            title=spec.title,
            status="PASS",
            duration_ms=(t1 - t0) // 1_000_000,
            detail="ok",
            evidence=ev if isinstance(ev, dict) else {},
        )
    except Exception as exc:  # noqa: BLE001
        t1 = time.monotonic_ns()
        return common_mod.TestResult(
            test_id=spec.test_id,
            tier=spec.tier,
            feature_ids=spec.feature_ids,
            title=spec.title,
            status="FAIL",
            duration_ms=(t1 - t0) // 1_000_000,
            detail=f"{type(exc).__name__}: {exc}",
            evidence={},
        )


def _compute_inventory_summary(specs: tuple[Any, ...], common_mod: Any) -> dict[str, Any]:
    tier_counts: dict[str, int] = {"1": 0, "2": 0, "3": 0, "4": 0, "5": 0}
    fi_t1: dict[str, int] = {f"FI-{i:02d}": 0 for i in range(1, 17)}
    fi_t2: dict[str, int] = {f"FI-{i:02d}": 0 for i in range(1, 17)}
    fi_total: dict[str, int] = {f"FI-{i:02d}": 0 for i in range(1, 17)}

    seen_ids: set[str] = set()
    for sp in specs:
        common_mod.require(sp.test_id not in seen_ids, f"Duplicate test_id {sp.test_id}")
        seen_ids.add(sp.test_id)
        t_key = str(sp.tier)
        tier_counts[t_key] = tier_counts.get(t_key, 0) + 1
        for fid in sp.feature_ids:
            if fid in fi_total:
                fi_total[fid] += 1
            if sp.tier == 1 and fid in fi_t1:
                fi_t1[fid] += 1
            if sp.tier == 2 and fid in fi_t2:
                fi_t2[fid] += 1

    return {
        "feature_tier1_counts": fi_t1,
        "feature_tier2_counts": fi_t2,
        "feature_total_counts": fi_total,
        "tests": [
            {
                "external_commands": list(sp.external_commands),
                "feature_ids": list(sp.feature_ids),
                "test_id": sp.test_id,
                "tier": sp.tier,
                "title": sp.title,
            }
            for sp in specs
        ],
        "tier_counts": {k: v for k, v in tier_counts.items() if v > 0},
        "total_tests": len(specs),
    }


def _emit_output(payload: dict[str, Any], as_json: bool, common_mod: Any, human_lines: list[str]) -> None:
    if as_json:
        raw = common_mod.serialize_json_deterministic_lf(payload)
        sys.stdout.buffer.write(raw)
    else:
        sys.stdout.write("\n".join(human_lines) + "\n")


def main(argv: list[str] | None = None) -> int:
    mods = _load_suite_modules()
    cm = mods["common"]
    parser = _build_parser(cm)
    args = parser.parse_args(argv)

    t1_specs = mods["tier1"].build_tier1_specs()
    t2_specs = mods["tier2"].build_tier2_specs()
    t3_specs = mods["tier3"].build_tier3_specs()
    t4_specs = mods["tier4"].build_tier4_specs()
    t5_specs: tuple[Any, ...] = (
        mods["tier5"].build_tier5_specs() if mods["tier5"] is not None else ()
    )
    tiers_1_to_4 = (*t1_specs, *t2_specs, *t3_specs, *t4_specs)

    repo_root = Path(args.repo_root).expanduser().resolve()
    scratch_parent: Path | None = None
    if args.scratch_dir is not None:
        try:
            scratch_parent = cm.validate_scratch_parent(Path(args.scratch_dir), repo_root=repo_root)
        except Exception as exc:  # noqa: BLE001
            err_payload = {
                "authority_effect": "None",
                "detail": str(exc),
                "mode": "cli-validation",
                "status": "FAIL",
            }
            if args.json:
                _emit_output(err_payload, True, cm, [])
            else:
                sys.stderr.write(f"Refusing --scratch-dir: {exc}\n")
            return 1

    # 1. --dry-run mode (zero external subprocess execution)
    if args.dry_run:
        if args.tier == "5" and not t5_specs:
            err_payload = {
                "authority_effect": "None",
                "detail": "tier5_adversarial_hardening.py is not yet created (scheduled for M6 Phase 2)",
                "mode": "dry-run",
                "status": "FAIL",
                "tier_requested": "5",
            }
            _emit_output(
                err_payload,
                args.json,
                cm,
                ["[FAIL] --tier 5 requested, but tier5_adversarial_hardening.py is not yet created."],
            )
            return 1

        selected = (
            t1_specs
            if args.tier == "1"
            else t2_specs
            if args.tier == "2"
            else t3_specs
            if args.tier == "3"
            else t4_specs
            if args.tier == "4"
            else t5_specs
            if args.tier == "5"
            else (*tiers_1_to_4, *t5_specs)
        )
        inv = _compute_inventory_summary(selected, cm)
        if args.tier == "all":
            cm.require_eq(len(t1_specs), 80, "Tier 1 test count == 80")
            cm.require_eq(len(t2_specs), 80, "Tier 2 test count == 80")
            cm.require(len(t3_specs) >= 24, "Tier 3 test count >= 24")
            cm.require(len(t4_specs) >= 8, "Tier 4 test count >= 8")
            for fid_k, cnt_1 in inv["feature_tier1_counts"].items():
                cm.require_eq(cnt_1, 5, f"Tier 1 count for {fid_k}")
            for fid_k, cnt_2 in inv["feature_tier2_counts"].items():
                cm.require_eq(cnt_2, 5, f"Tier 2 count for {fid_k}")

        payload = {
            "authority_effect": "None",
            "inventory": inv,
            "mode": "dry-run",
            "schema": "omega.e2e_reframing_suite.dry_run.v1",
            "status": "PASS",
            "tier_requested": args.tier,
        }
        lines = [
            f"E2E Dry-Run Inventory (tier={args.tier}): total_tests={inv['total_tests']}",
            f"Tier counts: {inv['tier_counts']}",
            f"Tier 1 per-feature counts: {inv['feature_tier1_counts']}",
            f"Tier 2 per-feature counts: {inv['feature_tier2_counts']}",
        ]
        for item in inv["tests"]:
            lines.append(f"  [{item['test_id']}] (T{item['tier']} {','.join(item['feature_ids'])}) {item['title']}")
        _emit_output(payload, args.json, cm, lines)
        return 0

    # 2. --self-test mode (hermetic in scratch child dir, zero real cargo/lake invocations)
    if args.self_test:
        t0 = time.monotonic_ns()
        try:
            st_summary = mods["selftest"].run_hermetic_selftest(
                real_repo_root=repo_root,
                all_specs=tiers_1_to_4,
                execute_spec_fn=lambda sp, cx: _execute_one_spec(cm, sp, cx),
                scratch_override=scratch_parent,
            )
            dur_ms = (time.monotonic_ns() - t0) // 1_000_000
            payload = {
                "authority_effect": "None",
                "duration_ms": dur_ms,
                "mode": "self-test",
                "schema": "omega.e2e_reframing_suite.selftest.v1",
                "selftest": st_summary,
                "status": "PASS",
            }
            lines = [
                f"[PASS] E2E Hermetic Self-Test completed in {dur_ms} ms",
                f"  AST/Hygiene/Terms scanned files: {st_summary['ast_files_scanned']} (0 violations)",
                f"  Oracles verified: {', '.join(st_summary['oracles_verified'])}",
                f"  Gate A (dual empty-repo zero-pass): non_git={st_summary['empty_nongit_passed']}/{st_summary['mock_pass_total']}, git_init={st_summary['empty_git_passed']}/{st_summary['mock_pass_total']}",
                f"  Gate B (compliant workspaces): mock_pass={st_summary['mock_pass_passed']}/{st_summary['mock_pass_total']}, mock_alt={st_summary['mock_alt_passed']}/{st_summary['mock_pass_total']}",
                f"  Gate C (targeted & adversarial corruptions killed): {st_summary['corruptions_killed']} / {st_summary['corruptions_total']} (100% PASS -> FAIL)",
            ]
            _emit_output(payload, args.json, cm, lines)
            return 0
        except Exception as exc:  # noqa: BLE001
            dur_ms = (time.monotonic_ns() - t0) // 1_000_000
            err_payload = {
                "authority_effect": "None",
                "detail": f"{type(exc).__name__}: {exc}",
                "duration_ms": dur_ms,
                "mode": "self-test",
                "schema": "omega.e2e_reframing_suite.selftest.v1",
                "status": "FAIL",
            }
            _emit_output(err_payload, args.json, cm, [f"[FAIL] Self-test failed: {type(exc).__name__}: {exc}"])
            return 1

    # 3. Live execution mode (Tiers 1-4 or single tier against --repo-root)
    if args.tier == "5" and not t5_specs:
        err_payload = {
            "authority_effect": "None",
            "detail": "tier5_adversarial_hardening.py is not yet created (scheduled for M6 Phase 2)",
            "mode": "live",
            "schema": "omega.e2e_reframing_suite.live.v1",
            "status": "FAIL",
            "tier_requested": "5",
        }
        _emit_output(
            err_payload,
            args.json,
            cm,
            ["[FAIL] --tier 5 requested, but tier5_adversarial_hardening.py is not yet created."],
        )
        return 1

    selected_specs = (
        t1_specs
        if args.tier == "1"
        else t2_specs
        if args.tier == "2"
        else t3_specs
        if args.tier == "3"
        else t4_specs
        if args.tier == "4"
        else t5_specs
        if args.tier == "5"
        else (*tiers_1_to_4, *t5_specs)
    )

    parent_for_live = scratch_parent if scratch_parent is not None else cm.DEFAULT_SCRATCH_PARENT
    parent_for_live.mkdir(parents=True, exist_ok=True)
    live_scratch = parent_for_live.joinpath(f"e2e_run_{os.getpid()}_{time.monotonic_ns()}")
    live_scratch.mkdir(parents=True, exist_ok=False)

    lean_bin_resolved = Path(args.lean_bin_dir).expanduser().resolve()
    cargo_bin_resolved = Path(args.cargo_bin_dir).expanduser().resolve()
    if args.codex_tools_root is not None:
        resolved_tools_root: Path | None = Path(args.codex_tools_root).expanduser().resolve()
    elif repo_root.joinpath("apps", "codex_search", "atlas", "omega_memory.py").is_file():
        resolved_tools_root = repo_root
    elif (
        cm.is_within_allowed_scratch(lean_bin_resolved)
        and cm.is_within_allowed_scratch(cargo_bin_resolved)
        and repo_root.joinpath("dag", "derivation_dag.json").is_file()
    ):
        resolved_tools_root = DEFAULT_REPO_ROOT
    else:
        resolved_tools_root = None

    ctx = cm.E2EContext(
        repo_root=repo_root,
        scratch_root=live_scratch,
        lean_bin_dir=lean_bin_resolved,
        cargo_bin_dir=cargo_bin_resolved,
        expected_branch=args.expected_branch,
        base_commit=args.base_commit,
        lock_timeout_sec=args.lock_timeout_sec,
        real_codex_root=resolved_tools_root,
        skip_build_lock=False,
        enforce_build_lock=bool(args.enforce_build_lock),
    )

    t0_live = time.monotonic_ns()
    results: list[Any] = []
    try:
        for spec in selected_specs:
            results.append(_execute_one_spec(cm, spec, ctx))
    finally:
        shutil.rmtree(live_scratch, ignore_errors=True)

    total_ms = (time.monotonic_ns() - t0_live) // 1_000_000
    passed_cnt = sum(1 for r in results if r.status == "PASS")
    failed_cnt = len(results) - passed_cnt
    overall_status = "PASS" if failed_cnt == 0 else "FAIL"

    payload = {
        "authority_effect": "None",
        "duration_ms": total_ms,
        "failed": failed_cnt,
        "mode": "live",
        "passed": passed_cnt,
        "repo_root": str(repo_root),
        "results": [r.to_dict() for r in results],
        "schema": "omega.e2e_reframing_suite.live.v1",
        "status": overall_status,
        "tier_requested": args.tier,
        "total": len(results),
    }
    human_lines = [
        f"[{overall_status}] E2E Live Run (tier={args.tier}): {passed_cnt}/{len(results)} passed, {failed_cnt} failed ({total_ms} ms)"
    ]
    for r in results:
        if r.status != "PASS":
            human_lines.append(f"  [FAIL] {r.test_id} ({r.title}): {r.detail}")
    _emit_output(payload, args.json, cm, human_lines)
    return 0 if failed_cnt == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
