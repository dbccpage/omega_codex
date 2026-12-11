"""Exact Windows consumer-gate checkpoint; red corpus findings stay red.
AuthorityEffect: None. No simulation, installation, provider or mutation here.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import sys

from omega_engine_operations.use_cases.verification.windows_campaign_preflight import (
    Recorder, PreflightError, digest, git, utc_now,
)
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import test_result

SOURCE = "0893132095c4506fc7f1162d214728c7fe36a5ba"
TARGETS = (
    ("packet_coverage_test", 6, {"test_all_workspace_crates_mapped", "test_registry_prefixes_and_packets_exist"}),
    ("v1_core_lifts", 2, set()),
    ("v1_rust_binding_conformance", 7, {"every_v1_rust_binding_symbol_resolves_in_code"}),
)
parser = argparse.ArgumentParser()
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--target", type=Path, required=True)
args = parser.parse_args()
root, output, target = Path.cwd().resolve(), args.output.resolve(), args.target.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file():
    raise PreflightError("OWNED_WINDOWS_LINKED_WORKTREE_REQUIRED")
if git(root, "status", "--porcelain=v1", "--untracked-files=all"):
    raise PreflightError("CLEAN_WORKTREE_REQUIRED")
if git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
    raise PreflightError("EXACT_SOURCE_REQUIRED")
if output.exists() or output.is_relative_to(root) or target.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
output.mkdir(parents=True)
environment = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",
                   CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
                   CARGO_TARGET_DIR=str(target), CARGO_TERM_COLOR="never",
                   PYTHONDONTWRITEBYTECODE="1")
recorder = Recorder(output, environment)
workspace = root / "omega_engine/crates_rs"
receipt = {
    "schema_version": "omega.canonical-consumer-gates.checkpoint.v1", "authority_effect": "None",
    "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
    "tracked_dirty": False, "untracked_paths": [], "host": platform.platform(),
    "python": sys.version, "python_executable": sys.executable,
    "runner_sha256": digest(Path(__file__).read_bytes()), "commands": recorder.records,
    "started_utc": utc_now(), "status": "FAILED", "populations": [],
    "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
    "build_environment": {key: environment[key] for key in (
        "RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG")},
    "nonclaims": ["whole governance acceptance", "operational packet enforcement", "M1 completion",
                  "AST implies type checking or executed behavior", "Linux", "live providers"],
}
try:
    recorder.run("rustc-version", ["rustc", "-vV"], workspace)
    recorder.run("cargo-version", ["cargo", "--version"], workspace)
    for name, expected_count, expected_failures in TARGETS:
        try:
            recorder.run(name, ["cargo", "test", "--offline", "--locked", "-j", "1",
                                "-p", "omega_contracts", "--test", name], workspace)
        except PreflightError:
            if not expected_failures:
                raise
        command = recorder.records[-1]
        if command["failure"] is not None:
            raise PreflightError("TEST_PRODUCER_UNAVAILABLE_OR_TIMEOUT")
        stdout = (output / (name + ".stdout.log")).read_bytes()
        stderr = (output / (name + ".stderr.log")).read_bytes()
        observed = test_result(stdout, stderr, command["exit_code"], next(iter(sorted(expected_failures)), None))
        if observed["executed"] != expected_count or set(observed["failing_tests"]) != expected_failures:
            raise PreflightError("UNEXPECTED_TEST_POPULATION_OR_FAILURE")
        binaries = re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr)
        if len(binaries) != 1:
            raise PreflightError("SINGLE_TEST_BINARY_REQUIRED")
        binary = Path(binaries[0].decode())
        if not binary.is_absolute():
            binary = workspace / binary
        receipt["populations"].append({"name": name, **observed,
            "binary": {"path": str(binary), "sha256": digest(binary.read_bytes())}})
    recorder.run("contracts-clippy", ["cargo", "clippy", "--offline", "--locked", "-j", "1",
                                     "-p", "omega_contracts", "--all-targets", "--", "-D", "warnings"], workspace)
    receipt["clippy"] = "PASS"
    if (git(root, "status", "--porcelain=v1", "--untracked-files=all")
            or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE):
        raise PreflightError("SOURCE_CHANGED_DURING_CHECKPOINT")
    receipt["source_unchanged_after"] = True
    receipt["status"] = "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"status": receipt["status"], "clippy": receipt.get("clippy"),
                  "populations": receipt["populations"], "error": receipt.get("error")}), flush=True)
raise SystemExit(0 if receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES" else 1)
