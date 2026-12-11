"""Observe one externally applied, exact-anchor mutation or clean restoration.
Never writes production files. Setup failures never kill mutants. AuthorityEffect: None.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import sys
import xml.etree.ElementTree as ET

from omega_engine_operations.use_cases.verification.windows_campaign_preflight import (
    Recorder, PreflightError, digest, git, utc_now,
)
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import test_result

SOURCE = "25c507f2815fabdc8d90c395e3f4308056802e19"
FIREWALL = "omega_engine/crates_rs/omega_contracts/tests/v1_trichotomy_firewall.rs"
LIFECYCLE = "omega_engine/crates_rs/omega_contracts/tests/v1_math_recent.rs"
PYTHON = "omega_engine_operations/use_cases/verification/omega_contract_projections.py"
TEST = "omega_engine_operations/tests/unit/test_omega_contract_projections.py"
CASES = {
    "review-debate": (PYTHON, 'and "nomos_debate_NOT_CANONICAL" not in after_document\n                    and before_document == after_document',
                     'and "nomos_debate_NOT_CANONICAL" not in after_document\n                    and True',
                     "test_noncanonical_debate_review_cannot_remove_or_weaken_contract_law[weaken-law]"),
    "firewall-law": (FIREWALL, "if !declared {", "if false { // isolated complete-law bypass",
                     "keyword_spoofing_or_removing_the_law_is_refused"),
    "lifecycle": (LIFECYCLE, "if contract.status != OmegaContractV1Status::Active {",
                   "if false { // isolated top-level lifecycle bypass",
                   "nested_lifecycle_and_comments_cannot_promote_a_wip_contract"),
    "schema-drop": (LIFECYCLE, "let (schema, _) = classify_contract_document(text)?;",
                    "let Ok((schema, _)) = classify_contract_document(text) else { return Ok(None); };",
                    "malformed_or_unknown_math_input_cannot_be_silently_dropped"),
}
parser = argparse.ArgumentParser()
parser.add_argument("--case", choices=[*CASES, "restored"], required=True)
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--target", type=Path, required=True)
args = parser.parse_args()
root, output, target = Path.cwd().resolve(), args.output.resolve(), args.target.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file():
    raise PreflightError("OWNED_WINDOWS_LINKED_WORKTREE_REQUIRED")
if git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
    raise PreflightError("EXACT_SOURCE_REQUIRED")
if output.exists() or output.is_relative_to(root) or target.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
originals = {p: git(root, "cat-file", "blob", f"{SOURCE}:{p}") for p in (FIREWALL, LIFECYCLE, PYTHON)}
status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
mutation = None
if args.case == "restored":
    if status or any((root / p).read_bytes() != raw for p, raw in originals.items()):
        raise PreflightError("BYTE_IDENTICAL_CLEAN_RESTORATION_REQUIRED")
else:
    path, anchor, applied, expected = CASES[args.case]
    original = originals[path]
    if original.count(anchor.encode()) != 1:
        raise PreflightError("UNIQUE_PRODUCTION_ANCHOR_REQUIRED")
    changed = original.replace(anchor.encode(), applied.encode())
    if changed == original or (root / path).read_bytes() != changed or status != b" M " + path.encode() + b"\0":
        raise PreflightError("ONLY_EXACT_DECLARED_MUTATION_MAY_BE_DIRTY")
    mutation = {"path": path, "anchor": anchor, "applied": applied, "expected_failure": expected,
                "original_sha256": digest(original), "applied_sha256": digest(changed)}
before = {p: (root / p).read_bytes() for p in originals}
output.mkdir(parents=True)
environment = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",
                   CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
                   CARGO_TARGET_DIR=str(target), CARGO_TERM_COLOR="never", PYTHONDONTWRITEBYTECODE="1",
                   PYTHONUTF8="1", PYTHONIOENCODING="utf-8")
recorder = Recorder(output, environment)
workspace = root / "omega_engine/crates_rs"
receipt = {
    "schema_version": "omega.math-declaration.isolated-mutation.v1", "authority_effect": "None",
    "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
    "name": args.case, "host": platform.platform(), "python": sys.version, "python_executable": sys.executable,
    "tracked_dirty": mutation is not None, "untracked_paths": [], "mutation": mutation,
    "runner_sha256": digest(Path(__file__).read_bytes()), "commands": recorder.records,
    "started_utc": utc_now(), "status": "FAILED", "populations": [],
    "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
    "restoration_sha256": {p: digest(raw) for p, raw in originals.items()} if mutation is None else None,
    "nonclaims": ["whole governance acceptance", "M1-M5 completion", "all operational gates mutated", "Linux", "live providers"],
}
try:
    recorder.run("rustc-version", ["rustc", "-vV"], workspace)
    recorder.run("cargo-version", ["cargo", "--version"], workspace)
    if args.case != "review-debate":
        argv = ["cargo", "test", "--offline", "--locked", "-j", "1", "-p", "omega_contracts", "--test", "v1_trichotomy_firewall" if args.case in {"firewall-law", "restored"} else "v1_math_recent"]
        if mutation:
            argv += [mutation["expected_failure"], "--", "--exact"]
        try:
            recorder.run("rust-witness", argv, workspace)
        except PreflightError:
            if mutation is None:
                raise
        command = recorder.records[-1]
        if command["failure"] is not None:
            raise PreflightError("TEST_PRODUCER_UNAVAILABLE_OR_TIMEOUT")
        stdout = (output / "rust-witness.stdout.log").read_bytes()
        stderr = (output / "rust-witness.stderr.log").read_bytes()
        result = test_result(stdout, stderr, command["exit_code"], mutation["expected_failure"] if mutation else None)
        if result["executed"] != (1 if mutation else 4):
            raise PreflightError("UNEXPECTED_TEST_POPULATION")
        binaries = re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr)
        if len(binaries) != 1:
            raise PreflightError("SINGLE_TEST_BINARY_REQUIRED")
        binary = Path(binaries[0].decode())
        if not binary.is_absolute(): binary = workspace / binary
        receipt["populations"].append({"name": "rust-witness", **result, "binary": {"path": str(binary), "sha256": digest(binary.read_bytes())}})
    if args.case == "restored":
        for name in (
            "nested_lifecycle_and_comments_cannot_promote_a_wip_contract",
            "malformed_or_unknown_math_input_cannot_be_silently_dropped",
        ):
            recorder.run(name, ["cargo", "test", "--offline", "--locked", "-j", "1", "-p", "omega_contracts", "--test", "v1_math_recent", name, "--", "--exact"], workspace)
            command = recorder.records[-1]
            stdout = (output / f"{name}.stdout.log").read_bytes()
            stderr = (output / f"{name}.stderr.log").read_bytes()
            result = test_result(stdout, stderr, command["exit_code"])
            if command["failure"] is not None or result["executed"] != 1:
                raise PreflightError("RESTORED_MATH_WITNESS_FAILED")
            binaries = re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr)
            if len(binaries) != 1:
                raise PreflightError("SINGLE_TEST_BINARY_REQUIRED")
            binary = Path(binaries[0].decode())
            if not binary.is_absolute(): binary = workspace / binary
            receipt["populations"].append({"name": name, **result, "binary": {"path": str(binary), "sha256": digest(binary.read_bytes())}})
    if args.case in {"review-debate", "restored"}:
        selected = TEST + ("::" + mutation["expected_failure"] if mutation else "")
        argv = [sys.executable, "-B", "-m", "pytest", "-q", "-p", "no:cacheprovider", "-n", "8", "--import-mode=importlib", "-o", "xfail_strict=true", "--basetemp", str(output / "pytest-tmp"), "--junitxml", str(output / "pytest.junit.xml"), selected]
        try:
            recorder.run("python-witness", argv, root)
        except PreflightError:
            if mutation is None:
                raise
        command = recorder.records[-1]
        tree = ET.parse(output / "pytest.junit.xml")
        cases = list(tree.iter("testcase"))
        failures = [c.get("name") for c in cases if c.find("failure") is not None]
        if command["failure"] is not None or any(c.find("error") is not None or c.find("skipped") is not None for c in cases):
            raise PreflightError("PYTEST_SETUP_FAILURE_OR_SKIP")
        if mutation:
            if command["exit_code"] != 1 or len(cases) != 1 or failures != [mutation["expected_failure"]]:
                raise PreflightError("EXPECTED_BYPASS_NOT_REJECTED")
        elif command["exit_code"] != 0 or len(cases) != 55 or failures:
            raise PreflightError("RESTORED_PYTHON_WITNESS_FAILED")
        receipt["populations"].append({"name": "python-witness", "collected": len(cases), "executed": len(cases), "failed": len(failures), "passed": len(cases)-len(failures), "failing_tests": failures})
    if any((root / p).read_bytes() != raw for p, raw in before.items()):
        raise PreflightError("SOURCE_CHANGED_DURING_WITNESS")
    receipt["status"] = "EXPECTED_BYPASS_REJECTED" if mutation else "BYTE_IDENTICAL_RESTORATION_PASSED"
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"status": receipt["status"], "populations": receipt["populations"], "error": receipt.get("error")}), flush=True)
raise SystemExit(0 if receipt["status"] != "FAILED" else 1)
