"""Replay the exact Windows projection tranche; incomplete reconciliation stays red.
AuthorityEffect: None. No provider calls, simulation, installation or mutation.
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

SOURCE = "25c507f2815fabdc8d90c395e3f4308056802e19"
TARGETS = (
    ("projections", "omega_contract_core", ["--test", "contract_projections"], 12),
    ("firewall", "omega_contracts", ["--test", "v1_trichotomy_firewall"], 4),
    ("math-population", "omega_contracts", ["--test", "v1_math_recent"], 5),
    ("corpus", "omega_contracts", ["--test", "v1_corpus_gate"], 1),
    ("images", "omega_contracts", ["--test", "v1_image_descriptor_conformance"], 4),
    ("functional-trichotomy", "omega_functional", ["--lib", "trichotomy::"], 6),
)
OPEN_MATH = {"promoted_math_contracts_are_active", "recent_math_batch_is_v1_and_validates",
             "v1_math_urn_dependencies_resolve_to_v1_math_contracts"}
parser = argparse.ArgumentParser()
parser.add_argument("--output", required=True, type=Path)
parser.add_argument("--target", required=True, type=Path)
args = parser.parse_args()
root, output, target = Path.cwd().resolve(), args.output.resolve(), args.target.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file():
    raise PreflightError("OWNED_WINDOWS_LINKED_WORKTREE_REQUIRED")
if git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
    raise PreflightError("EXACT_SOURCE_REQUIRED")
if git(root, "status", "--porcelain=v1", "--untracked-files=all"):
    raise PreflightError("CLEAN_WORKTREE_REQUIRED")
if output.exists() or output.is_relative_to(root) or target.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
output.mkdir(parents=True)
environment = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",
                   CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
                   CARGO_TARGET_DIR=str(target), CARGO_TERM_COLOR="never",
                   PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", PYTHONIOENCODING="utf-8")
recorder = Recorder(output, environment)
workspace = root / "omega_engine/crates_rs"
receipt = {
    "schema_version": "omega.math-restoration.checkpoint.v1", "authority_effect": "None",
    "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
    "tracked_dirty": False, "untracked_paths": [], "host": platform.platform(),
    "python": sys.version, "python_executable": sys.executable,
    "runner_sha256": digest(Path(__file__).read_bytes()), "commands": recorder.records,
    "started_utc": utc_now(), "status": "FAILED", "populations": [],
    "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
    "build_environment": {key: environment[key] for key in (
        "RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG")},
    "nonclaims": ["operational contract acceptance", "complete corpus reconciliation", "M1-M5 completion",
                  "all Rust files reviewed", "native workload acceptance", "Linux", "live providers"],
}
try:
    recorder.run("rustc-version", ["rustc", "-vV"], workspace)
    recorder.run("cargo-version", ["cargo", "--version"], workspace)
    recorder.run("projection-review", [sys.executable, "-B", "-m", "omega_engine_operations.use_cases.verification.omega_contract_projections", "review-check"], root)
    try:
        recorder.run("projection-completeness", [sys.executable, "-B", "-m", "omega_engine_operations.use_cases.verification.omega_contract_projections", "check", "--require-complete"], root)
    except PreflightError:
        pass
    command = recorder.records[-1]
    refused = json.loads((output / "projection-completeness.stderr.log").read_bytes())
    if command["failure"] is not None or command["exit_code"] != 2 or "PROJECTION_RECONCILIATION_INCOMPLETE: 258" not in refused.get("error", ""):
        raise PreflightError("INCOMPLETE_CORPUS_MUST_NOT_PASS")
    receipt["reconciliation"] = "INCOMPLETE"
    for name, package, selection, count in TARGETS:
        try:
            recorder.run(name, ["cargo", "test", "--offline", "--locked", "-j", "1", "-p", package, *selection], workspace)
        except PreflightError:
            if name != "math-population": raise
        command = recorder.records[-1]
        stdout = (output / (name + ".stdout.log")).read_bytes()
        stderr = (output / (name + ".stderr.log")).read_bytes()
        observed = test_result(stdout, stderr, command["exit_code"], "promoted_math_contracts_are_active" if name == "math-population" else None)
        if name == "math-population" and set(observed["failing_tests"]) != OPEN_MATH:
            raise PreflightError("UNEXPECTED_MATH_GATE_FAILURES")
        if observed["executed"] != count or (observed["filtered_out"] and name != "functional-trichotomy"):
            raise PreflightError("UNEXPECTED_TEST_POPULATION")
        binaries = re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr)
        if len(binaries) != 1:
            raise PreflightError("SINGLE_TEST_BINARY_REQUIRED")
        binary = Path(binaries[0].decode())
        if not binary.is_absolute():
            binary = workspace / binary
        receipt["populations"].append({"name": name, "package": package, "selection": selection, **observed,
                                       "binary": {"path": str(binary), "sha256": digest(binary.read_bytes())}})
    for package in ("omega_contract_core", "omega_contracts"):
        recorder.run(package + "-clippy", ["cargo", "clippy", "--offline", "--locked", "-j", "1", "-p", package, "--all-targets", "--", "-D", "warnings"], workspace)
    receipt["clippy"] = "PASS"
    recorder.run("binding-auditor-build", ["cargo", "build", "--offline", "--locked", "-j", "1", "-p", "omega_contracts", "--bin", "omega_contract_binding_audit"], workspace)
    binary = target / "debug/omega_contract_binding_audit.exe"
    receipt["binding_auditor"] = {"path": str(binary), "sha256": digest(binary.read_bytes())}
    audit_output = output / "binding-audit"
    try:
        recorder.run("binding-audit", [sys.executable, "-B", "-m", "omega_engine_operations.use_cases.verification.omega_rust_binding_audit", "--root", str(root), "--commit", SOURCE, "--native", str(binary), "--native-sha256", receipt["binding_auditor"]["sha256"], "--output", str(audit_output)], root)
    except PreflightError:
        pass
    audit = json.loads((audit_output / "receipt.json").read_bytes())
    if audit["status"] != "STATIC_INCOMPLETE" or recorder.records[-1]["exit_code"] != 1:
        raise PreflightError("UNEXPECTED_COMPLETE_INPUT_AUDIT_STATE")
    receipt["binding_audit"] = {"status": audit["status"], "finding_counts": audit["finding_counts"], "receipt_sha256": digest((audit_output / "receipt.json").read_bytes())}
    if git(root, "status", "--porcelain=v1", "--untracked-files=all") or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
        raise PreflightError("SOURCE_CHANGED_DURING_CHECKPOINT")
    receipt["source_unchanged_after"] = True
    receipt["status"] = "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"status": receipt["status"], "populations": receipt["populations"], "error": receipt.get("error")}), flush=True)
raise SystemExit(0 if receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES" else 1)
