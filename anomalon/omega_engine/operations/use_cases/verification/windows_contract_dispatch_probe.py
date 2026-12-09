"""Replay the bounded M1 dispatch repair and its isolated bypass experiments.

This is not the full operational-contract gate. Run only in an owned, clean
linked worktree. No installation, global toolchain selection, or provider calls.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import sys
from dataclasses import dataclass
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.verification.windows_campaign_preflight import (
    PreflightError,
    Recorder,
    digest,
    git,
    select_toolchain,
    utc_now,
)

TARGET = "omega_engine/crates_rs/omega_contract_core/src/registry/v1_loader.rs"
TEST_PREFIX = "registry::v1_loader::tests::"
RESULT = re.compile(
    r"^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; "
    r"(\d+) measured; (\d+) filtered out;", re.MULTILINE,
)


@dataclass(frozen=True)
class Bypass:
    identity: str
    anchor: str
    applied: str
    expected_failure: str


BYPASSES = (
    Bypass(
        "M1-DISPATCH-DROP-ERROR",
        '                report.findings.push(format!("{}: {error}", path.display()));',
        '                let _ = error; // deliberately discard dispatch failure',
        TEST_PREFIX + "malformed_yaml_is_a_named_finding_not_a_silent_skip",
    ),
    Bypass(
        "M1-DISPATCH-ACCEPT-UNKNOWN",
        '        other => return Err(format!("CONTRACT_SCHEMA_UNSUPPORTED: {other:?}")),',
        '        _ => DocumentSchema::FileV1, // deliberately accept unsupported schema',
        TEST_PREFIX + "unsupported_and_missing_schema_versions_are_findings",
    ),
    Bypass(
        "M1-DISPATCH-EMPTY-GREEN",
        "    if report.seen == 0 {",
        "    if false { // deliberately permit empty corpus",
        TEST_PREFIX + "empty_corpus_is_not_a_green_gate",
    ),
    Bypass(
        "M1-DISPATCH-DROP-NONV1",
        "            report.non_v1_documents.push(NonV1Document {",
        "            let _discarded = Some(NonV1Document {",
        TEST_PREFIX + "known_non_v1_schemas_are_accounted_without_v1_validation_credit",
    ),
)

SOURCE_BINDING_TARGET = (
    "omega_engine/crates_rs/omega_contracts/src/validation/source_bindings.rs"
)
SOURCE_BINDING_BYPASSES = (
    Bypass(
        "M1-BINDING-DROP-EMPTY",
        "        if empty {",
        "        if false { // deliberately discard empty-scope refusal",
        "empty_population_cannot_pass_zero_over_zero",
    ),
    Bypass(
        "M1-BINDING-DROP-SOURCE-PIN",
        "        if source_digest != binding.source_sha256 {",
        "        if false { // deliberately discard source-digest mismatch",
        "raw_document_and_source_digest_pins_both_bite",
    ),
    Bypass(
        "M1-BINDING-DROP-UNCOVERED",
        "        if !bound_sources.contains(path) {",
        "        if false { // deliberately discard uncovered source",
        "extra_source_is_a_coverage_failure_not_a_percentage_tolerance",
    ),
    Bypass(
        "M1-BINDING-DROP-OBLIGATIONS",
        "            for test in &contract.required_tests {",
        "            for test in &Vec::<String>::new() { // deliberately discard test obligations",
        "obligations_survive_unbound_missing_or_invalid_sources_without_binding_duplicates",
    ),
)


def test_result(stdout: bytes, stderr: bytes, exit_code: int | None,
                expected_failure: str | None = None) -> dict:
    """Require actual test execution, not a compilation/setup error as a kill."""
    output = stdout.decode("utf-8", errors="replace")
    error = stderr.decode("utf-8", errors="replace")
    summaries = RESULT.findall(output)
    if "could not compile" in error or len(summaries) != 1:
        raise PreflightError("TEST_SETUP_FAILURE: no single completed test population")
    state, passed, failed, ignored, measured, filtered = summaries[0]
    passed, failed, ignored, measured, filtered = map(
        int, (passed, failed, ignored, measured, filtered)
    )
    executed = passed + failed
    if executed == 0 or ignored or measured:
        raise PreflightError("TEST_POPULATION_INVALID: zero, ignored, or benchmark tests")
    names = re.findall(r"^test (\S+) \.\.\. FAILED$", output, re.MULTILINE)
    if expected_failure is None:
        if exit_code != 0 or state != "ok" or failed or names:
            raise PreflightError("POSITIVE_TEST_FAILURE")
    elif (exit_code != 101 or state != "FAILED" or failed != len(names)
          or expected_failure not in names):
        raise PreflightError("EXPECTED_BYPASS_NOT_REJECTED")
    return {
        "collected": executed + ignored + measured, "executed": executed,
        "passed": passed, "failed": failed, "ignored": ignored,
        "filtered_out": filtered, "failing_tests": names,
    }


def _save_dispatch_receipt(directory: Path, receipt: dict) -> None:
    (directory / "receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )


def _dispatch_plan(suite: str):
    if suite not in {"dispatch", "source-bindings"}:
        raise PreflightError("UNKNOWN_CONTRACT_PROBE_SUITE")
    binding_suite = suite == "source-bindings"
    target = SOURCE_BINDING_TARGET if binding_suite else TARGET
    bypasses = SOURCE_BINDING_BYPASSES if binding_suite else BYPASSES
    package = "omega_contracts" if binding_suite else "omega_contract_core"
    selection = ["--test", "source_bindings"] if binding_suite else ["--lib", TEST_PREFIX]
    return binding_suite, target, bypasses, package, selection


def _require_dispatch_workspace(root: Path, directory: Path) -> Path:
    if platform.system() != "Windows":
        raise PreflightError("WINDOWS_ONLY_CAMPAIGN")
    if git(root, "rev-parse", "--git-dir") == git(root, "rev-parse", "--git-common-dir"):
        raise PreflightError("ISOLATED_LINKED_WORKTREE_REQUIRED")
    if git(root, "status", "--porcelain=v1", "--untracked-files=all"):
        raise PreflightError("CLEAN_WORKTREE_REQUIRED")
    if directory.is_relative_to(root) or directory.exists():
        raise PreflightError("NEW_EXTERNAL_EVIDENCE_DIRECTORY_REQUIRED")
    journal = root / ".windows-contract-dispatch-journal.json"
    if journal.exists():
        raise PreflightError("ORPHANED_MUTATION_JOURNAL: recover before continuing")
    return journal


def _record_test_binary(receipt, name: str, stderr: bytes, workspace: Path) -> None:
    for raw in re.findall(rb"Running .*?\(([^\r\n]+\.exe)\)", stderr):
        binary = Path(raw.decode("utf-8"))
        if not binary.is_absolute():
            binary = workspace / binary
        receipt["test_binaries"][name] = {"path": str(binary), "sha256": digest(binary.read_bytes())}
    if name not in receipt["test_binaries"]:
        raise PreflightError("TEST_BINARY_IDENTITY_MISSING")


def _run_contract_tests(
    name: str, package: str, selection: list[str], workspace: Path, directory: Path,
    recorder, receipt: dict, expected: str | None = None,
) -> dict:
    argv = ["cargo", "test", "--offline", "--locked", "-j", "1", "-p", package, *selection]
    try:
        recorder.run(name, argv, workspace)
    except PreflightError:
        if expected is None:
            raise
    record = recorder.records[-1]
    if record["failure"] is not None:
        raise PreflightError("TEST_PRODUCER_UNAVAILABLE_OR_TIMEOUT")
    stdout = (directory / f"{name}.stdout.log").read_bytes()
    stderr = (directory / f"{name}.stderr.log").read_bytes()
    _record_test_binary(receipt, name, stderr, workspace)
    result = test_result(stdout, stderr, record["exit_code"], expected)
    receipt["tests"][name] = result
    _save_dispatch_receipt(directory, receipt)
    return result


def _apply_one_dispatch_bypass(
    root, directory, source, receipt, journal, path, original, bypass, target,
    package, selection, workspace, recorder,
) -> None:
    anchor, applied = bypass.anchor.encode(), bypass.applied.encode()
    if original.count(anchor) != 1:
        raise PreflightError(f"ANCHOR_COUNT_INVALID: {bypass.identity}")
    mutated = original.replace(anchor, applied)
    if mutated == original:
        raise PreflightError("MUTATION_DID_NOT_CHANGE_TARGET")
    row = {
        "identity": bypass.identity, "target": target,
        "anchor": bypass.anchor, "applied": bypass.applied,
        "expected_failure": bypass.expected_failure, "status": "SETUP_FAILURE",
        "before_sha256": digest(original), "mutated_sha256": digest(mutated),
        "restore_sha256": None,
    }
    receipt["mutations"].append(row)
    journal.write_text(json.dumps({**row, "source_commit": source,
                                  "backup": str(directory / "target.before.bin")}), encoding="utf-8")
    _save_dispatch_receipt(directory, receipt)
    try:
        path.write_bytes(mutated)
        if path.read_bytes() != mutated:
            raise PreflightError("MUTATION_READBACK_MISMATCH")
        result = _run_contract_tests(
            bypass.identity, package, selection, workspace, directory, recorder, receipt,
            bypass.expected_failure,
        )
        row.update(status="KILLED", failing_tests=result["failing_tests"])
    finally:
        path.write_bytes(original)
        restored = path.read_bytes()
        row["restore_sha256"] = digest(restored)
        row["byte_identical_restore"] = restored == original
        _save_dispatch_receipt(directory, receipt)
        if restored != original:
            raise PreflightError("RESTORE_FAILED: retain journal")
        journal.unlink()


def _apply_dispatch_bypasses(
    root, directory, source, receipt, journal, target, bypasses, package, selection,
    workspace, recorder,
) -> None:
    path = root / target
    original = path.read_bytes()
    (directory / "target.before.bin").write_bytes(original)
    for bypass in bypasses:
        _apply_one_dispatch_bypass(
            root, directory, source, receipt, journal, path, original, bypass, target,
            package, selection, workspace, recorder,
        )


def _run_positive_contract_tests(
    binding_suite, package, selection, workspace, directory, recorder, receipt,
) -> None:
    if binding_suite:
        _run_contract_tests(
            "positive-bindings", package, selection, workspace, directory, recorder, receipt,
        )
        return
    _run_contract_tests(
        "positive-core", "omega_contract_core", ["--lib"],
        workspace, directory, recorder, receipt,
    )
    _run_contract_tests(
        "positive-consumer", "omega_contracts", ["--test", "v1_corpus_gate"],
        workspace, directory, recorder, receipt,
    )


def run(root: Path, directory: Path, target_dir: Path, suite: str = "dispatch") -> int:
    binding_suite, target, bypasses, package, selection = _dispatch_plan(suite)
    journal = _require_dispatch_workspace(root, directory)
    directory.mkdir(parents=True)
    environment = dict(os.environ)
    environment.update(CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
                       CARGO_TARGET_DIR=str(target_dir), CARGO_TERM_COLOR="never")
    recorder = Recorder(directory, environment)
    source = git(root, "rev-parse", "HEAD").decode().strip()
    workspace = root / "omega_engine/crates_rs"
    receipt = {
        "schema": "omega.windows-contract-dispatch.probe.v1", "authority_effect": "None",
        "suite": suite,
        "source_commit": source,
        "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
        "tracked_dirty": False, "untracked_paths": [], "host": platform.platform(),
        "python": sys.version, "python_executable": sys.executable,
        "started_utc": utc_now(), "status": "FAILED", "commands": recorder.records,
        "runner_sha256": digest(Path(__file__).read_bytes()),
        "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
        "native_host": "NOT_USED: these are compiled Rust contract tests",
        "mutations": [], "tests": {}, "test_binaries": {},
        "nonclaims": ["operational contract completeness", "v2 validation", "file binding enforcement",
                      "full Rust workspace coverage", "Linux portability", "live providers"],
    }

    try:
        installed = recorder.run("installed-toolchains", ["rustup", "toolchain", "list"], root).decode()
        environment["RUSTUP_TOOLCHAIN"] = select_toolchain(installed, environment.get("RUSTUP_TOOLCHAIN", ""))
        receipt["build_environment"] = {key: environment[key] for key in (
            "RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR", "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG"
        )}
        recorder.run("rustc-version", ["rustc", "-vV"], workspace)
        recorder.run("cargo-version", ["cargo", "--version"], workspace)
        _run_positive_contract_tests(
            binding_suite, package, selection, workspace, directory, recorder, receipt,
        )
        _apply_dispatch_bypasses(
            root, directory, source, receipt, journal, target, bypasses, package, selection,
            workspace, recorder,
        )
        _run_contract_tests(
            "restored-bindings" if binding_suite else "restored-dispatch",
            package, selection, workspace, directory, recorder, receipt,
        )
        if (git(root, "status", "--porcelain=v1", "--untracked-files=all")
                or git(root, "rev-parse", "HEAD").decode().strip() != source):
            raise PreflightError("SOURCE_CHANGED_DURING_EXPERIMENT")
        receipt["status"] = "PASS"
    except (PreflightError, OSError, ValueError) as error:
        receipt["error"] = str(error)
    finally:
        receipt["finished_utc"] = utc_now()
        _save_dispatch_receipt(directory, receipt)
    print(json.dumps({"status": receipt["status"], "error": receipt.get("error"),
                      "receipt": str(directory / "receipt.json")}), flush=True)
    return 0 if receipt["status"] == "PASS" else 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=Path.cwd())
    parser.add_argument("--report-dir", type=Path, required=True)
    parser.add_argument("--target-dir", type=Path, required=True)
    parser.add_argument("--suite", choices=("dispatch", "source-bindings"), default="dispatch")
    args = parser.parse_args()
    try:
        return run(args.repository.resolve(), args.report_dir.resolve(), args.target_dir.resolve(), args.suite)
    except PreflightError as error:
        print(str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
