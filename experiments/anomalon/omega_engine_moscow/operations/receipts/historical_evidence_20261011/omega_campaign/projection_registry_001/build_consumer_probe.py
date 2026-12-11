"""Witness the actual Cargo build refusal for a changed governance input.
This is an ingress-negative fixture, not a mutation-kill claim. AuthorityEffect: None.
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

SOURCE = "c89c985b2b32490f8d09ff1e6ba387b8c9f63f92"
PATH = "omega_engine_governance/contracts/contract_governance/authority_minting.contract.yaml"
MARKER = b"# Isolated build-ingress negative fixture; AuthorityEffect: None.\n"
parser = argparse.ArgumentParser()
parser.add_argument("--case", choices=("negative", "restored"), required=True)
parser.add_argument("--output", required=True, type=Path)
parser.add_argument("--target", required=True, type=Path)
args = parser.parse_args()
root, output, target = Path.cwd().resolve(), args.output.resolve(), args.target.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file() or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
    raise PreflightError("OWNED_EXACT_WINDOWS_SOURCE_REQUIRED")
original = git(root, "cat-file", "blob", f"{SOURCE}:{PATH}")
raw = (root / PATH).read_bytes()
status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
if args.case == "negative":
    if MARKER in original or raw != MARKER + original or status != b" M " + PATH.encode() + b"\0":
        raise PreflightError("EXACT_NEGATIVE_FIXTURE_REQUIRED")
elif status or raw != original:
    raise PreflightError("BYTE_IDENTICAL_CLEAN_RESTORATION_REQUIRED")
if output.exists() or output.is_relative_to(root) or target.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
output.mkdir(parents=True)
environment = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc", CARGO_PROFILE_DEV_DEBUG="0",
                   CARGO_PROFILE_TEST_DEBUG="0", CARGO_TARGET_DIR=str(target), CARGO_TERM_COLOR="never")
recorder = Recorder(output, environment)
workspace = root / "omega_engine/crates_rs"
receipt = {"schema_version": "omega.projection-build.ingress-witness.v1", "authority_effect": "None",
           "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
           "case": args.case, "host": platform.platform(), "source": PATH,
           "source_before_sha256": digest(original), "observed_sha256": digest(raw),
           "fixture_prefix": MARKER.decode() if args.case == "negative" else None,
           "tracked_dirty": args.case == "negative", "untracked_paths": [],
           "started_utc": utc_now(), "runner_sha256": digest(Path(__file__).read_bytes()),
           "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
           "commands": recorder.records, "status": "FAILED", "counts": {"tests_executed": 0, "kind": "BUILD_INGRESS_WITNESS_NOT_TEST_OR_MUTANT_KILL"}}
try:
    recorder.run("rustc-version", ["rustc", "-vV"], workspace)
    recorder.run("cargo-version", ["cargo", "--version"], workspace)
    try:
        recorder.run("consumer-check", ["cargo", "check", "--offline", "--locked", "-j", "1", "-p", "omega_contracts", "--lib"], workspace)
    except PreflightError:
        if args.case == "restored": raise
    command = recorder.records[-1]
    stderr = (output / "consumer-check.stderr.log").read_text(encoding="utf-8")
    if command["failure"] is not None:
        raise PreflightError("BUILD_PRODUCER_UNAVAILABLE_OR_TIMEOUT")
    if args.case == "negative":
        expected = "governance projection refused: PROJECTION_SOURCE_DIGEST_MISMATCH: " + PATH
        if command["exit_code"] != 101 or expected not in stderr or "error[E" in stderr:
            raise PreflightError("EXPECTED_BUILD_INGRESS_REFUSAL_MISSING")
        receipt["expected_refusal"] = expected
    if (root / PATH).read_bytes() != raw:
        raise PreflightError("SOURCE_CHANGED_DURING_CHECK")
    receipt["status"] = "EXPECTED_BUILD_INGRESS_REFUSAL" if args.case == "negative" else "BYTE_IDENTICAL_BUILD_RESTORATION_PASSED"
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"status": receipt["status"], "error": receipt.get("error")}), flush=True)
raise SystemExit(0 if receipt["status"] != "FAILED" else 1)
