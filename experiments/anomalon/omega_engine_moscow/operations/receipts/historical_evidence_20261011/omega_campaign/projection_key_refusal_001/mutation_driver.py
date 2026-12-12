"""Run named Rust bypass witnesses in an owned linked Windows worktree.

This driver never edits production files. The operator applies and restores the
one declared anchor separately; setup failures cannot kill a mutant.
AuthorityEffect: None.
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

SOURCE = "84f85f4f6fbd763a9530002210633bc284ebda8f"
CORE = "omega_engine/crates_rs/omega_contract_core/src/registry/v1_loader.rs"
KEY = "omega_engine/crates_rs/omega_contracts/src/authorization_basis.rs"
CASES = {
    "drop-projection-parity": (CORE, "omega_contract_core",
        "registry::v1_loader::tests::reviewed_projection_requires_exact_identity_and_raw_bytes",
        "    if authoritative != projection {",
        "    if false && authoritative != projection {"),
    "constant-key-fallback": (KEY, "omega_contracts",
        "authorization_basis::tests::malformed_configured_key_cannot_use_the_old_constant_key_fallback",
        '''        let key: &[u8; 32] =
            key.as_slice()
                .try_into()
                .map_err(|_| LanderRefusal::SignatureVerificationFailed {
                    reason: "Configured verification key must be exactly 32 bytes".into(),
                })?;''',
        "        let key: &[u8; 32] = key.as_slice().try_into().unwrap_or(&[0x42; 32]);"),
}
parser = argparse.ArgumentParser()
parser.add_argument("--name", choices=[*CASES, "restored"], required=True)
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
status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
originals = {path: git(root, "cat-file", "blob", f"{SOURCE}:{path}") for path in (CORE, KEY)}
if args.name == "restored":
    if status or any((root / path).read_bytes() != raw for path, raw in originals.items()):
        raise PreflightError("BYTE_IDENTICAL_CLEAN_RESTORATION_REQUIRED")
    targets = [("restored-projection", "omega_contract_core", "registry::v1_loader::tests", None),
               ("restored-key", "omega_contracts", "authorization_basis::tests", None)]
    mutation = None
else:
    path, package, expected, anchor, applied = CASES[args.name]
    original = originals[path]
    if original.count(anchor.encode()) != 1:
        raise PreflightError("UNIQUE_PRODUCTION_ANCHOR_REQUIRED")
    changed = original.replace(anchor.encode(), applied.encode())
    if changed == original or (root / path).read_bytes() != changed:
        raise PreflightError("EXACT_MUTATION_REQUIRED")
    if status != b" M " + path.encode() + b"\0":
        raise PreflightError("ONLY_DECLARED_ANCHOR_MAY_BE_DIRTY")
    mutation = {"path": path, "anchor": anchor, "applied": applied,
                "original_sha256": digest(original), "observed_sha256": digest(changed),
                "expected_failure": expected}
    targets = [(args.name, package, expected, expected)]
before = {path: (root / path).read_bytes() for path in originals}
output.mkdir(parents=True)
environment = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",
                   CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
                   CARGO_TARGET_DIR=str(target), CARGO_TERM_COLOR="never",
                   PYTHONDONTWRITEBYTECODE="1")
recorder = Recorder(output, environment)
workspace = root / "omega_engine/crates_rs"
receipt = {
    "schema_version": "omega.projection-key.isolated-mutation.v1", "authority_effect": "None",
    "name": args.name, "source_commit": SOURCE,
    "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
    "host": platform.platform(), "python": sys.version, "python_executable": sys.executable,
    "tracked_dirty": args.name != "restored", "untracked_paths": [],
    "runner_sha256": digest(Path(__file__).read_bytes()), "started_utc": utc_now(),
    "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
    "build_environment": {key: environment[key] for key in (
        "RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG")},
    "mutation": mutation, "commands": recorder.records, "populations": [],
    "restoration_sha256": {path: digest(raw) for path, raw in originals.items()} if args.name == "restored" else None,
    "status": "FAILED", "nonclaims": ["full governance", "cryptographic protocol soundness", "M1 completion"],
}
try:
    recorder.run("rustc-version", ["rustc", "-vV"], workspace)
    recorder.run("cargo-version", ["cargo", "--version"], workspace)
    for name, package, selection, expected in targets:
        try:
            recorder.run(name, ["cargo", "test", "--offline", "--locked", "-j", "1",
                                "-p", package, "--lib", selection], workspace)
        except PreflightError:
            if expected is None:
                raise
        row = recorder.records[-1]
        if row["failure"] is not None:
            raise PreflightError("TEST_PRODUCER_UNAVAILABLE_OR_TIMEOUT")
        stdout = (output / (name + ".stdout.log")).read_bytes()
        stderr = (output / (name + ".stderr.log")).read_bytes()
        counts = test_result(stdout, stderr, row["exit_code"], expected)
        if expected is not None and counts["executed"] != 1:
            raise PreflightError("SINGLE_DECISIVE_WITNESS_REQUIRED")
        binaries = re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr)
        if len(binaries) != 1:
            raise PreflightError("SINGLE_TEST_BINARY_IDENTITY_REQUIRED")
        binary = Path(binaries[0].decode())
        if not binary.is_absolute():
            binary = workspace / binary
        receipt["populations"].append({"name": name, **counts,
            "binary": {"path": str(binary), "sha256": digest(binary.read_bytes())}})
    if (git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all") != status
            or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE
            or any((root / path).read_bytes() != raw for path, raw in before.items())):
        raise PreflightError("SOURCE_CHANGED_DURING_EXPERIMENT")
    receipt["source_unchanged_during_test"] = True
    receipt["status"] = "RESTORED_PASS" if args.name == "restored" else "INTENDED_ASSERTION_FAILED"
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"status": receipt["status"], "populations": receipt["populations"], "error": receipt.get("error")}), flush=True)
raise SystemExit(0 if receipt["status"] in ("RESTORED_PASS", "INTENDED_ASSERTION_FAILED") else 1)
