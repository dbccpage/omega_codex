"""Replay the M1 binding-consumer checkpoint on a clean Windows worktree.
The all-source audit is expected to retain gaps, not certify M1 completion.
AuthorityEffect: None.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import sys

from omega_engine_operations.use_cases.verification.windows_campaign_preflight import (
    Recorder, PreflightError, digest, git, utc_now,
)
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import test_result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--source", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--target", type=Path, required=True)
    args = parser.parse_args()
    root, output, target = args.root.resolve(), args.output.resolve(), args.target.resolve()
    if platform.system() != "Windows" or not (root / ".git").is_file():
        raise PreflightError("OWNED_WINDOWS_LINKED_WORKTREE_REQUIRED")
    if git(root, "status", "--porcelain=v1", "--untracked-files=all"):
        raise PreflightError("CLEAN_WORKTREE_REQUIRED")
    if git(root, "rev-parse", "HEAD").decode().strip() != args.source:
        raise PreflightError("EXACT_SOURCE_REQUIRED")
    if output.exists() or output.is_relative_to(root) or target.is_relative_to(root):
        raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
    output.mkdir(parents=True)
    env = dict(os.environ)
    env.update(RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",
               CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
               CARGO_TARGET_DIR=str(target), PYTHONDONTWRITEBYTECODE="1")
    recorder = Recorder(output, env)
    workspace = root / "omega_engine/crates_rs"
    receipt = {
        "schema_version": "omega.windows-binding-consumer-checkpoint.v1",
        "authority_effect": "None", "status": "FAILED", "source_commit": args.source,
        "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
        "tracked_dirty": False, "untracked_paths": [], "host": platform.platform(),
        "python": sys.version, "python_executable": sys.executable,
        "runner_sha256": digest(Path(__file__).read_bytes()),
        "started_utc": utc_now(), "commands": recorder.records,
        "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
        "build_environment": {key: env[key] for key in ("RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR",
                            "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG")},
        "nonclaims": ["M1 completion", "full operational governance", "all package tests",
                      "live providers", "Linux portability", "release or merge authority"],
        "test_populations": [],
    }
    try:
        receipt["rustc"] = recorder.run("rustc-version", ["rustc", "-vV"], workspace).decode()
        receipt["cargo"] = recorder.run("cargo-version", ["cargo", "--version"], workspace).decode()
        for label, selection in (
            ("command-unit", ["--bin", "omega_contract_binding_audit"]),
            ("binding-api", ["--test", "source_bindings"]),
            ("command-native", ["--test", "source_binding_command"]),
        ):
            raw = recorder.run(label, ["cargo", "test", "--offline", "--locked", "-j", "1",
                                      "-p", "omega_contracts", *selection], workspace)
            summary = test_result(raw, (output / (label + ".stderr.log")).read_bytes(), 0)
            if summary["filtered_out"]:
                raise PreflightError("UNEXPECTED_FILTERED_TESTS")
            receipt["test_populations"].append({"target": selection, **summary})
        native = target / "debug/omega_contract_binding_audit.exe"
        native_digest = digest(native.read_bytes())
        receipt["native_binary"] = {"path": str(native), "sha256": native_digest}
        argv = [sys.executable, "-B", "-m",
                "omega_engine_operations.use_cases.verification.omega_rust_binding_audit",
                "--root", str(root), "--commit", args.source, "--native", str(native),
                "--native-sha256", native_digest, "--output", str(output / "population")]
        try:
            recorder.run("whole-population", argv, root, timeout=300)
        except PreflightError:
            if recorder.records[-1]["exit_code"] != 1 or recorder.records[-1]["failure"]:
                raise
        population = json.loads((output / "population/receipt.json").read_bytes())
        inventory = json.loads((output / "population/inventory.json").read_bytes())
        names = git(root, "ls-tree", "-r", "--name-only", "-z", args.source).decode().split("\0")[:-1]
        expected_sources = sorted(path for path in names if path.lower().endswith(".rs"))
        if expected_sources != [row["path"] for row in inventory["sources"]]:
            raise PreflightError("INDEPENDENT_SOURCE_POPULATION_MISMATCH")
        if population["source_commit"] != args.source or population["native_binary"]["sha256"] != native_digest:
            raise PreflightError("POPULATION_PROVENANCE_MISMATCH")
        if population["status"] not in {"STATIC_COMPLETE", "STATIC_INCOMPLETE"}:
            raise PreflightError("POPULATION_TRANSPORT_REFUSED")
        receipt["population"] = {
            "receipt_sha256": digest((output / "population/receipt.json").read_bytes()),
            "inventory_sha256": digest((output / "population/inventory.json").read_bytes()),
            "status": population["status"], "counts": inventory["counts"],
            "finding_counts": population["finding_counts"],
        }
        if git(root, "status", "--porcelain=v1", "--untracked-files=all"):
            raise PreflightError("SOURCE_CHANGED_DURING_VERIFICATION")
        if git(root, "rev-parse", "HEAD").decode().strip() != args.source:
            raise PreflightError("SOURCE_CHANGED_DURING_VERIFICATION")
        receipt["status"] = "CHECKPOINT_EXECUTED_WITH_OPEN_FINDINGS"
    except (PreflightError, OSError, ValueError) as error:
        receipt["error"] = str(error)
    finally:
        receipt["finished_utc"] = utc_now()
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"status": receipt["status"], "error": receipt.get("error")}), flush=True)
    return 0 if receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_FINDINGS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
