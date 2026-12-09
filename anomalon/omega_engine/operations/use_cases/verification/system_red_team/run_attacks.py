"""Execute selected bounded probes and publish honest, source-bound observations."""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path

from omega_engine_woland.domain.native import NativeOperationPort

from .compare import cases
from .probes import CASES, denied_network, persistence_recovery

SCHEMA = "omega.system-red-team.attacks.v1"


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


def _save_attacks(output: Path, report: dict) -> None:
    (output / "attacks.json").write_text(
        json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )


def _bind_attack_sources(root: Path, source: str, report: dict, selection) -> None:
    for path in sorted(Path(__file__).parent.glob("*.py")):
        report["harness_files"][path.name] = digest(path.read_bytes())
    for path in sorted({p for c in selection for p in c.paths}):
        blob = git(root, "show", f"{source}:{path}")
        report["source_bindings"][path] = {
            "blob_oid": git(root, "rev-parse", f"{source}:{path}").decode().strip(),
            "blob_sha256": digest(blob), "worktree_sha256": digest((root / path).read_bytes()),
        }


def _invoke_attack_case(root: Path, output: Path, case, *, native_support: NativeOperationPort):
    with tempfile.TemporaryDirectory(prefix=case.identity + "-", dir=output) as folder:
        with denied_network():
            if case.run is persistence_recovery:
                return case.run(root, Path(folder), native_support=native_support)
            return case.run(root, Path(folder))


def _run_attack_cases(root: Path, output: Path, selection, report: dict, witness_digest: str, *, native_support: NativeOperationPort) -> None:
    for case in selection:
        started = time.monotonic()
        row = {
            "id": case.identity, "title": case.title, "source_paths": list(case.paths),
            "expected": case.expected, "severity": case.severity, "started_utc": now(),
            "witness_definition_sha256": witness_digest,
        }
        try:
            row.update(_invoke_attack_case(root, output, case, native_support=native_support))
        except Exception as error:  # noqa: BLE001 - attack harness supervisor catches target failures
            row.update(
                execution_status="ERROR", security_status="ERROR",
                positive_control="UNVERIFIED", recovery_status="UNVERIFIED",
                error_type=type(error).__name__, error=str(error)[:1000],
            )
        row["elapsed_seconds"] = round(time.monotonic() - started, 6)
        report["cases"].append(row)
        _save_attacks(output, report)
        print(json.dumps({key: row[key] for key in
                          ("id", "execution_status", "security_status", "recovery_status")}),
              flush=True)


def execute(root: Path, output: Path, selected: list[str] | None = None, *, native_support: NativeOperationPort) -> dict:
    root, output = root.resolve(), output.resolve()
    if root != Path(__file__).resolve().parents[4]:
        raise ValueError("HARNESS_AND_IMPORTED_SUBJECT_ROOT_MUST_MATCH")
    if output.exists() or output.is_relative_to(root):
        raise ValueError("NEW_EXTERNAL_OUTPUT_REQUIRED")
    source = git(root, "rev-parse", "HEAD").decode().strip()
    initial_status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
    if initial_status:
        raise ValueError("CLEAN_SUBJECT_REQUIRED_COMMIT_HARNESS_FIRST")
    selection = [c for c in CASES if not selected or c.identity in selected]
    if not selection or (selected and set(selected) != {c.identity for c in selection}):
        raise ValueError("UNKNOWN_OR_EMPTY_CASE_SELECTION")
    output.mkdir(parents=True)
    report = {
        "schema": SCHEMA, "authority_effect": "None",
        "subject_commit": source, "harness_commit": source,
        "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
        "source_clean": not initial_status, "status_sha256": digest(initial_status),
        "host": platform.platform(), "python": sys.version,
        "python_executable": sys.executable, "started_utc": now(),
        "cases": [], "harness_files": {}, "source_bindings": {},
        "nonclaims": [
            "ASGI probes do not verify a deployed HTTP server or proxy.",
            "Side-effect recorders establish dispatch reachability, not provider execution.",
            "A completed probe is not a passing security check.",
            "No Linux, live-provider, arbitrary-code sandbox or release claim.",
        ],
    }
    _bind_attack_sources(root, source, report, selection)
    _save_attacks(output, report)
    witness_digest = digest(json.dumps(report["harness_files"], sort_keys=True).encode())
    _run_attack_cases(root, output, selection, report, witness_digest, native_support=native_support)
    after_status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
    report["source_state_unchanged"] = (
        initial_status == after_status
        and git(root, "rev-parse", "HEAD").decode().strip() == source
        and all(digest((root / path).read_bytes()) == binding["worktree_sha256"]
                for path, binding in report["source_bindings"].items())
    )
    report["finished_utc"] = now()
    report["execution_status"] = (
        "EXECUTED" if report["source_state_unchanged"]
        and all(c["execution_status"] == "EXECUTED" for c in report["cases"])
        else "INCOMPLETE"
    )
    report["security_status"] = (
        "FAIL" if any(c["security_status"] == "FAIL" for c in report["cases"])
        else "UNVERIFIED" if any(
            c[key] != "PASS" for c in report["cases"] for key in
            ("security_status", "positive_control", "recovery_status")
        ) else "PASS"
    )
    _save_attacks(output, report)
    if report["execution_status"] == "EXECUTED":
        cases(report)
    return report


def main(argv=None, *, native_support: NativeOperationPort):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--case", action="append")
    args = parser.parse_args(argv)
    report = execute(args.root, args.output, args.case, native_support=native_support)
    return 0 if report["execution_status"] == "EXECUTED" and report["security_status"] == "PASS" else 1


if __name__ == "__main__":
    from anomalon.omega_engine.operations.infrastructure.cross_package_adapters import (
        default_native_operation_port,
    )
    raise SystemExit(main(native_support=default_native_operation_port()))
