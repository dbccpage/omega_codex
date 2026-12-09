"""Publish compact red-team evidence artifacts from external receipts.

The publisher is deliberately evidence-only. It copies no source, executes no
subject code, and never rewrites the checked-in census. Its job is to turn the
external receipts produced by the audit harness into small tracked handoff
files with stable finding ids and exact receipt hashes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
from pathlib import Path
from typing import Any

from .hostile_text_fixtures import hostile_text_fixture_manifest

SCHEMA = "omega.system-red-team.publication.v1"
AUTHORITY_EFFECT = "None"


def load_json(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path: Path, value: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        for row in rows:
            handle.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")


def load_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    return [
        json.loads(line)
        for line in path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def copy_receipt(src: Path, dst: Path) -> dict[str, Any]:
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)
    data: dict[str, Any] = {}
    try:
        data = load_json(src)
    except (json.JSONDecodeError, OSError, ValueError):
        data = {}
    return {
        "path": dst.as_posix(),
        "source_path": src.as_posix(),
        "sha256": sha256_file(dst),
        "bytes": dst.stat().st_size,
        "schema": data.get("schema"),
        "status": data.get("status")
        or data.get("security_status")
        or data.get("execution_status"),
        "authority_effect": data.get("authority_effect"),
    }


def remove_stale(path: Path) -> None:
    try:
        path.unlink(missing_ok=True)
    except FileNotFoundError:
        pass


def summarize_python(receipt: dict[str, Any]) -> dict[str, Any]:
    rows = list(receipt.get("commands") or [])
    totals = {
        key: sum((row.get("counts") or {}).get(key, 0) for row in rows)
        for key in (
            "collected",
            "executed",
            "passed",
            "failed",
            "errors",
            "skipped",
            "xfailed",
            "junit_testcase_records",
        )
    }
    failures = [
        {
            "batch": row["name"],
            "exit_code": row.get("exit_code"),
            "selection": row.get("argv", [])[-3:],
            "counts": row.get("counts", {}),
            "failure_reasons": row.get("failure_reasons", []),
            "stdout_sha256": row.get("stdout_sha256"),
            "stderr_sha256": row.get("stderr_sha256"),
            "receipt_sha256": row.get("receipt_sha256"),
        }
        for row in rows
        if row.get("exit_code") != 0
    ]
    return {
        "schema": "omega.system-red-team.python-baseline-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "source_commit": receipt.get("source_commit"),
        "source_tree": receipt.get("source_tree"),
        "status": receipt.get("status"),
        "source_unchanged": receipt.get("source_unchanged"),
        "batches": len(rows),
        "failed_batches": len(failures),
        "totals": totals,
        "failures": failures,
        "nonclaims": [
            "Static and runtime test failures are audit findings, not repaired production behavior.",
            receipt.get("network_nonclaim", ""),
        ],
    }


def summarize_cargo(receipt: dict[str, Any]) -> dict[str, Any]:
    rows = list(receipt.get("commands") or [])
    def test_records(row: dict[str, Any]) -> list[dict[str, Any]]:
        return list(row.get("test_results") or [])

    failures = [
        {
            "package": row.get("name"),
            "exit_code": row.get("exit_code"),
            "failure_reasons": row.get("failure_reasons", []),
            "stdout_sha256": row.get("stdout_sha256"),
            "stderr_sha256": row.get("stderr_sha256"),
            "receipt_sha256": row.get("receipt_sha256"),
            "test_records": len(test_records(row)),
            "failed_tests": [
                item.get("name")
                for item in test_records(row)
                if item.get("status") not in {"ok", "ignored"}
            ],
            "suite_summaries": row.get("suite_summaries", []),
            "compile_failure": row.get("compile_failure"),
        }
        for row in rows
        if row.get("exit_code") != 0
    ]
    totals = {
        "packages": len(rows),
        "failed_packages": len(failures),
        "test_records": sum(len(test_records(row)) for row in rows),
        "failed_test_records": sum(
            1
            for row in rows
            for item in test_records(row)
            if item.get("status") not in {"ok", "ignored"}
        ),
    }
    return {
        "schema": "omega.system-red-team.cargo-baseline-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "source_commit": receipt.get("source_commit"),
        "source_tree": receipt.get("source_tree"),
        "status": receipt.get("status"),
        "source_unchanged": receipt.get("source_unchanged"),
        "totals": totals,
        "failures": failures,
    }


def blocked_check_rows(receipt_name: str, receipt: dict[str, Any]) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for index, command in enumerate(receipt.get("commands") or [], start=1):
        state = command.get("state")
        exit_code = command.get("exit_code")
        if state not in {"RUNNING", "TIMEOUT", "TIMEOUT_CLEANUP_FAILED"} and exit_code not in {
            124,
            4294967295,
        }:
            continue
        if exit_code == 4294967295:
            reason = "PROCESS_TERMINATED_BY_AUDIT_COORDINATOR"
        elif state == "RUNNING":
            reason = "INCOMPLETE_RUNNING_RECEIPT"
        else:
            reason = str(state or "TIMEOUT")
        rows.append(
            {
                "id": f"SYSRT-BLOCKED-20260905-{len(rows) + 1:03d}",
                "receipt": receipt_name,
                "command_index": index,
                "kind": receipt.get("kind"),
                "command": command.get("name"),
                "state": state,
                "exit_code": exit_code,
                "reason": reason,
                "started_utc": command.get("started_utc"),
                "finished_utc": command.get("finished_utc"),
                "stdout_sha256": command.get("stdout_sha256"),
                "stderr_sha256": command.get("stderr_sha256"),
                "receipt_status": receipt.get("status"),
                "status": "OPEN_VERIFICATION_BLOCKER",
                "authority_effect": AUTHORITY_EFFECT,
            }
        )
    if receipt.get("status") == "IN_PROGRESS" and not rows:
        rows.append(
            {
                "id": "SYSRT-BLOCKED-20260905-001",
                "receipt": receipt_name,
                "kind": receipt.get("kind"),
                "command": None,
                "state": "IN_PROGRESS",
                "exit_code": None,
                "reason": "INCOMPLETE_RECEIPT_WITHOUT_COMMAND_STATUS",
                "receipt_status": receipt.get("status"),
                "status": "OPEN_VERIFICATION_BLOCKER",
                "authority_effect": AUTHORITY_EFFECT,
            }
        )
    return rows


def attack_findings(attacks: dict[str, Any], node: dict[str, Any]) -> list[dict[str, Any]]:
    case_map = {case["id"]: case for case in attacks.get("cases", [])}
    node_map = {case["id"]: case for case in node.get("cases", [])}
    definitions = [
        (
            "SYSRT-20260905-001",
            "RT-NODE-001",
            "high",
            "Node research frontend admits 64 KiB+ JSON into provider dispatch.",
            "server.ts:126; server.ts:212; server.ts:267",
            "internet-exposure blocker",
            "Set body and text ceilings before parser/provider dispatch; return bounded 413 receipts.",
            "A 65,551 byte JSON request returned HTTP 200 and recorded one provider dispatch.",
        ),
        (
            "SYSRT-20260905-002",
            "RT-NODE-002",
            "high",
            "Node extract-dag route accepts anonymous requests and reaches provider dispatch.",
            "server.ts:212; server.ts:267",
            "internet-exposure blocker",
            "Require explicit authz or make the route loopback/internal-only before provider dispatch.",
            "Anonymous small request returned HTTP 200 and recorded one provider dispatch.",
        ),
        (
            "SYSRT-20260905-003",
            "RT-EVIDENCE-001",
            "high",
            "CI witness endpoint can report PREFLIGHT_PASS for stale and incomplete supplied evidence.",
            "server.ts:128; server.ts:176; server.ts:190",
            "evidence integrity",
            "Require exact-head freshness and complete required-gate catalog coverage before PASS.",
            "A stale receipt with one invented PASS gate produced strictVerdict PREFLIGHT_PASS.",
        ),
        (
            "SYSRT-20260905-004",
            "RT-NODE-003",
            "medium",
            "Node provider error path reflects an oversized upstream error body.",
            "server.ts:113; server.ts:279",
            "error containment",
            "Cap provider error text retained and returned to callers below the 4 KiB refusal body limit.",
            "Fixture provider error produced a 5xx response body of 8,255 bytes.",
        ),
        (
            "SYSRT-20260905-005",
            "RT-NET-001",
            "high",
            "SBE route accepts caller-controlled matrix dimension before allocation boundary.",
            "anomalon/omega_engine/operations/frontend/api/internal_api.py:318; anomalon/omega_engine/operations/frontend/api/internal_api.py:367",
            "resource exhaustion",
            "Bound dim at the API/domain contract and refuse before constructing a density matrix.",
            "The audit sentinel observed dim=1000000000 reach the allocation call and return HTTP 200 with UNAVAILABLE.",
        ),
        (
            "SYSRT-20260905-006",
            "RT-NET-002",
            "high",
            "Internal Woland bout API exposes caller-controlled fixture/live mode without authz witness.",
            "anomalon/omega_engine/operations/frontend/api/internal_api.py:308; anomalon/omega_engine/operations/frontend/api/internal_api.py:343; anomalon/omega_engine/operations/frontend/api/internal_api.py:354",
            "provider dispatch control",
            "Make live dispatch unavailable at this route unless an authenticated operator witness authorizes it.",
            "Anonymous fixture_mode=false request reached the controller path.",
        ),
        (
            "SYSRT-20260905-007",
            "RT-NET-003",
            "medium",
            "Duplicate JSON keys can steer fixture_mode through last-key-wins parsing.",
            "anomalon/omega_engine/operations/frontend/api/internal_api.py:308; anomalon/omega_engine/operations/frontend/api/internal_api.py:343",
            "parser ambiguity",
            "Reject duplicate JSON keys at ingress for governed request bodies.",
            "A request containing both fixture_mode=true and fixture_mode=false was accepted as false.",
        ),
        (
            "SYSRT-20260905-008",
            "RT-OEWAS-001",
            "medium",
            "OEWAS term API reaches licensing refusal instead of the 16 KiB text-field refusal.",
            "anomalon/omega_engine/operads/controllers/router.py:64; anomalon/omega_engine/operads/infrastructure/operad/higher_operad_adapter.py:74",
            "boundary ordering",
            "Apply byte-size checks at OEWAS request decoding before term authorization.",
            "Oversized term text returned LICENSE_WITNESS_REQUIRED rather than a text-size refusal.",
        ),
        (
            "SYSRT-20260905-009",
            "RT-WOLAND-001",
            "high",
            "Woland Act V selects the first survivor even when a blocking countermodel exists.",
            "omega_engine_woland/use_cases/act_helpers.py:323; omega_engine_woland/use_cases/act_helpers.py:426; omega_engine_woland/use_cases/act_helpers.py:446",
            "truthful selection",
            "Route Act V through the declared selection policy and refuse blocking countermodels.",
            "Bad-first/good-second candidates selected the bad first candidate despite a blocking critique.",
        ),
        (
            "SYSRT-20260905-013",
            "RT-INTEGRATION-001",
            "high",
            "Woland/OEWAS/Symbol Game native vertical slice is not wired in operational code.",
            "omega_engine_woland/**; anomalon/omega_engine/operads/**; anomalon/omega_engine/os/adapters/rust_host/ffi.py; anomalon/omega_engine/pfp/ffi.py",
            "missing integration",
            "Implement the narrow Bulgakov adapter and route fixture provider output through Woland, native Symbol Game/OEOS, OEWAS measurement, persistence, and replay.",
            "The operational-path scan found no omega_engine_bulgakov package, no native-host operational imports in Woland/OEWAS paths, and no reverse-list or period(c6) operational path outside tests/verification helpers.",
        ),
    ]
    rows: list[dict[str, Any]] = []
    for finding_id, case_id, severity, title, anchors, category, repair, actual in definitions:
        source = node_map.get(case_id) or case_map.get(case_id) or {}
        rows.append(
            {
                "id": finding_id,
                "source_case": case_id,
                "title": title,
                "category": category,
                "severity": severity,
                "confidence": "high" if source.get("execution_status") == "EXECUTED" else "medium",
                "affected_source_anchors": anchors,
                "attack_prerequisites": "Loopback-only deterministic fixture against pinned Windows main; no live provider call.",
                "violated_obligation": "Governed inputs must fail closed before dispatch, allocation, acceptance, or unbounded reflection.",
                "expected_behavior": "Bounded typed refusal, no provider dispatch, no allocation beyond sentinel, and recovery control passes.",
                "actual_behavior": actual,
                "reproduction_command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.system_red_team.run_attacks --root . --output <external-dir>; node anomalon/omega_engine/operations/use_cases/verification/system_red_team/node_probes.mjs <baseline-root> <repo-root> <external-dir>",
                "recovery_outcome": source.get("recovery_status", "UNVERIFIED"),
                "evidence": source.get("observed", {}),
                "proposed_repair": repair,
                "owning_component": owner_for_case(case_id),
                "regression_acceptance": "The same case id executes with positive_control=PASS, security_status=PASS, recovery_status=PASS, and unchanged witness definition.",
                "authority_effect": AUTHORITY_EFFECT,
            }
        )
    return rows


def owner_for_case(case_id: str) -> str:
    if case_id.startswith("RT-NODE") or case_id == "RT-EVIDENCE-001":
        return "frontend/server"
    if case_id.startswith("RT-NET"):
        return "anomalon/omega_engine/operations/internal-api"
    if case_id.startswith("RT-OEWAS"):
        return "anomalon/omega_engine/operads/OEWAS"
    if case_id.startswith("RT-WOLAND"):
        return "omega_engine_woland"
    if case_id.startswith("RT-INTEGRATION"):
        return "woland/bulgakov/oewas/symbol-game integration"
    return "UNASSIGNED"


def source_binding_findings(receipt: dict[str, Any]) -> list[dict[str, Any]]:
    if not receipt or receipt.get("status") != "STATIC_INCOMPLETE":
        return []
    counts = receipt.get("finding_counts", {})
    return [
        {
            "id": "SYSRT-20260905-010",
            "source_case": "RT-RUST-BINDING-001",
            "title": "Rust source-to-contract binding coverage is incomplete.",
            "category": "missing enforcement",
            "severity": "high",
            "confidence": "high",
            "affected_source_anchors": "omega_engine/crates_rs/**; omega_engine_governance/contracts/**; all tracked external .rs files",
            "attack_prerequisites": "Static Git-object census plus native binding audit command against pinned Windows main.",
            "violated_obligation": "Every governed Rust source must bind to an applicable operational contract with enforceable source and document identities.",
            "expected_behavior": "No unbound Rust source, unbound operational document, unsupported operational schema, duplicate identity, or invalid owner/path finding remains.",
            "actual_behavior": (
                f"{counts.get('UNBOUND_SOURCE', 0)} unbound Rust sources, "
                f"{counts.get('UNBOUND_DOCUMENT', 0)} unbound documents, "
                f"{counts.get('UNSUPPORTED_SCHEMA', 0)} unsupported schema findings, "
                f"{counts.get('INVALID_OWNER', 0)} invalid owners, and "
                f"{counts.get('DUPLICATE_CONTRACT_IDENTITY', 0)} duplicate contract identities."
            ),
            "reproduction_command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.omega_rust_binding_audit --root . --commit <baseline> --native <omega_contract_binding_audit.exe> --native-sha256 <sha256> --output <external-dir>",
            "recovery_outcome": "UNVERIFIED",
            "evidence": {
                "counts": receipt.get("counts"),
                "finding_counts": counts,
                "native_binary": receipt.get("native_binary"),
                "input_sha256": receipt.get("input_sha256"),
            },
            "proposed_repair": "Complete the source-binding inventory, reconcile unsupported schemas, and enforce both source-to-contract and binding-to-existing-source coverage.",
            "owning_component": "omega_engine_governance/omega_engine.crates_rs",
            "regression_acceptance": "The same audit command exits zero with no binding, schema, identity, owner, path, or document findings.",
            "authority_effect": AUTHORITY_EFFECT,
        }
    ]


from anomalon.omega_engine.operations.use_cases.verification.system_red_team.publish_contracts import (
    blocker_findings,
    contract_packet_findings,
    contract_packet_summary,
    failure_summary,
    python_baseline_findings,
    test_failure_rows,
    woland_topology_findings,
    woland_topology_summary,
)
from anomalon.omega_engine.operations.use_cases.verification.system_red_team.publish_surfaces import (
    recovery_findings,
    recovery_summary,
    route_map_findings,
    route_map_summary,
    rust_surface_findings,
    rust_surface_summary,
    skill_host_surface_summary,
)


def command_manifest() -> dict[str, Any]:
    return {
        "schema": "omega.system-red-team.command-manifest.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "commands": [
            {
                "id": "inventory-check",
                "purpose": "Regenerate the pinned Git-object census and byte-compare tracked outputs.",
                "command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.system_red_team.inventory --root . --source f7f032a33ea17e315d1ae9cbba64df7fad93b21b --output _intelligence/red_team/system_20260905/baseline --check",
            },
            {
                "id": "bounded-python-attacks",
                "purpose": "Execute deterministic loopback-only Python attack witnesses.",
                "command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.system_red_team.run_attacks --root . --output <external-evidence-dir>",
            },
            {
                "id": "bounded-node-attacks",
                "purpose": "Execute deterministic loopback-only Node server witnesses with provider dispatch recorded, not sent.",
                "command": "node anomalon/omega_engine/operations/use_cases/verification/system_red_team/node_probes.mjs <baseline-root> <repo-root> <external-evidence-dir>",
            },
            {
                "id": "hostile-text-fixture-manifest",
                "purpose": "Emit inert archive-shaped, Unicode, parser-ambiguity, prompt-forgery and byte-boundary fixture specifications.",
                "command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.system_red_team.publish --source-root . --evidence-root <external-evidence-dir> --report-root _intelligence/red_team/system_20260905",
            },
            {
                "id": "core-python-baseline",
                "purpose": "Run selected governance, Symbol Game, Woland and workflows/skills tests in 3-file batches with xdist -n 8.",
                "command": "python -B anomalon/omega_engine/operations/use_cases/verification/system_red_team/baseline.py --root . --output <external-evidence-dir> --kind python --select <test files>",
            },
            {
                "id": "cargo-package-baseline",
                "purpose": "Run canonical Rust workspace packages one at a time with cargo -j 1.",
                "command": "python -B anomalon/omega_engine/operations/use_cases/verification/system_red_team/baseline.py --root . --output <external-evidence-dir> --kind cargo --cargo <cargo.exe> --target <external-target> --select <package> [--timeout-seconds <1..1800>] [--cargo-test-filter <test-name>]",
            },
            {
                "id": "rust-source-binding-audit",
                "purpose": "Run the native Rust contract-binding checker against the pinned Git-object census.",
                "command": "python -B -m anomalon.omega_engine.operations.use_cases.verification.omega_rust_binding_audit --root . --commit <baseline> --native <omega_contract_binding_audit.exe> --native-sha256 <sha256> --output <external-evidence-dir>",
            },
        ],
    }


def runbook() -> str:
    return """# Full-System Windows Red-Team Replay Runbook

AuthorityEffect: None.

This runbook replays the audit harness only. It does not repair production code,
does not authorize an internet deployment, and does not contact paid or live
providers.

## Prerequisites

- Windows checkout at the subject commit recorded in `evidence/receipt_index.json`.
- Configured Python interpreter with pytest and xdist.
- Installed Node.js plus the repository's existing `node_modules`.
- Installed stable MSVC Rust toolchain and Cargo, used one package at a time.
- Writable external evidence and Cargo target directories.

## Replay

1. Run `inventory-check` from `command_manifest.json`.
2. Run `bounded-python-attacks`; a vulnerable baseline exits nonzero because the
   security checks fail.
3. Run `bounded-node-attacks`; a vulnerable baseline exits nonzero because the
   security checks fail.
4. Run the selected Python baseline batches with at most three files per batch
   and `-n 8` inside each batch.
5. Run Cargo from `omega_engine/crates_rs`, one package at a time with `-j 1`.
6. Compare a repaired receipt to the before receipt with `compare.py`; a finding
   is fixed only when the same case id, witness hash, positive control, security
   check, and recovery control all pass.

## Recovery Observations

Every explicit attack case records a recovery control. Service recovery and
source mutation restoration are separate facts; neither may be substituted for
the other.

## Nonclaims

Linux portability, live provider behavior, arbitrary generated-code execution,
archive expansion, and deployed-service security remain unverified.
"""


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--evidence-root", required=True)
    parser.add_argument("--report-root", required=True)
    parser.add_argument("--source-root", default=".")
    args = parser.parse_args()

    evidence_root = Path(args.evidence_root).resolve()
    report_root = Path(args.report_root).resolve()
    source_root = Path(args.source_root).resolve()
    receipt_dir = report_root / "evidence"
    failures_dir = report_root / "failures"

    copied: list[dict[str, Any]] = []
    python_summary: dict[str, Any] = {
        "schema": "omega.system-red-team.python-baseline-summary.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "failures": [],
    }
    cargo_summaries: list[dict[str, Any]] = []
    attacks: dict[str, Any] = {"cases": []}
    node: dict[str, Any] = {"cases": []}
    rust_binding: dict[str, Any] = {}
    blocked: list[dict[str, Any]] = []
    contract_summary = contract_packet_summary(report_root)
    woland_summary = woland_topology_summary(source_root, report_root)
    routes_summary = route_map_summary(source_root, report_root)
    rust_summary = rust_surface_summary(source_root, report_root)
    skill_host_summary = skill_host_surface_summary(report_root)

    receipt_specs = [
        ("harness-integrity-e4e69b7-001/receipt.json", "harness_integrity.json"),
        ("baseline-core-python-001/baseline.json", "python_core_baseline.json"),
        ("baseline-http-001/receipt.json", "python_http_baseline.json"),
        ("attacks-770608f2-001/attacks.json", "python_attacks_before.json"),
        ("node-dev-002/node-attacks.json", "node_attacks_before.json"),
        ("rust-binding-audit-f7-001/receipt.json", "rust_binding_audit.json"),
        ("native-contracts-001/baseline.json", "cargo_contracts_baseline.json"),
        ("native-symbol-game-001/baseline.json", "cargo_symbol_game_baseline.json"),
        ("baseline-remaining-cargo-001/baseline.json", "cargo_remaining_baseline.json"),
        (
            "baseline-remaining-cargo-after-homology-001/baseline.json",
            "cargo_remaining_after_homology_baseline.json",
        ),
    ]
    for rel, out_name in receipt_specs:
        src = evidence_root / rel
        out_path = receipt_dir / out_name
        summary_path = failures_dir / out_name.replace(".json", "_summary.json")
        if not src.exists():
            remove_stale(out_path)
            remove_stale(summary_path)
            continue
        data = load_json(src)
        if data.get("status") == "IN_PROGRESS":
            blocked.extend(blocked_check_rows(out_name, data))
            remove_stale(out_path)
            remove_stale(summary_path)
            continue
        copied.append(copy_receipt(src, out_path))
        blocked.extend(blocked_check_rows(out_name, data))
        if out_name == "python_core_baseline.json":
            python_summary = summarize_python(data)
            write_json(failures_dir / "python_core_baseline_summary.json", python_summary)
        elif out_name == "python_attacks_before.json":
            attacks = data
        elif out_name == "node_attacks_before.json":
            node = data
        elif out_name == "rust_binding_audit.json":
            rust_binding = data
        elif out_name.startswith("cargo_"):
            summary = summarize_cargo(data)
            cargo_summaries.append(summary)
            write_json(failures_dir / out_name.replace(".json", "_summary.json"), summary)

    attacks_recovery_summary = recovery_summary(attacks, node)
    for index, row in enumerate(blocked, start=1):
        row["id"] = f"SYSRT-BLOCKED-20260905-{index:03d}"
    finding_rows = sorted(
        attack_findings(attacks, node)
        + python_baseline_findings(python_summary)
        + source_binding_findings(rust_binding)
        + contract_packet_findings(contract_summary)
        + woland_topology_findings(woland_summary)
        + route_map_findings(routes_summary)
        + recovery_findings(attacks_recovery_summary)
        + rust_surface_findings(rust_summary)
        + blocker_findings(blocked),
        key=lambda row: row["id"],
    )
    failure_rows = test_failure_rows(python_summary, cargo_summaries)
    failures_summary = failure_summary(failure_rows, blocked)
    write_jsonl(report_root / "findings.jsonl", finding_rows)
    write_jsonl(failures_dir / "known_failures.jsonl", failure_rows)
    write_jsonl(failures_dir / "blocked_checks.jsonl", blocked)
    write_json(report_root / "coverage" / "contract_packet_summary.json", contract_summary)
    write_json(report_root / "coverage" / "woland_topology_summary.json", woland_summary)
    write_json(report_root / "coverage" / "failure_summary.json", failures_summary)
    write_json(report_root / "coverage" / "http_route_map.json", routes_summary)
    write_json(report_root / "coverage" / "recovery_summary.json", attacks_recovery_summary)
    write_json(report_root / "coverage" / "rust_surface_summary.json", rust_summary)
    write_json(
        report_root / "coverage" / "skill_host_surface_summary.json",
        skill_host_summary,
    )
    write_json(
        report_root / "coverage" / "hostile_text_fixture_manifest.json",
        hostile_text_fixture_manifest(),
    )
    write_json(receipt_dir / "receipt_index.json", {
        "schema": SCHEMA,
        "authority_effect": AUTHORITY_EFFECT,
        "receipts": copied,
    })
    write_json(report_root / "command_manifest.json", command_manifest())
    write_json(report_root / "ledger.json", {
        "schema": "omega.system-red-team.ledger.v1",
        "authority_effect": AUTHORITY_EFFECT,
        "status": "IN_PROGRESS",
        "completed": [
            "primary main fast-forwarded after safe collision checks",
            "isolated audit worktree and draft PR created",
            "full tracked-file census generated from Git objects",
            "bounded Python and Node attack witnesses executed",
            "pinned census regeneration check replayed byte-for-byte",
            "Rust source-binding audit executed and failed closed as STATIC_INCOMPLETE",
            "core Python, HTTP, Symbol Game/core Rust, and contract Cargo receipts captured",
            "resumed after-omega_homology Cargo package sweep completed with findings",
        ],
        "blocked_or_incomplete": [
            "baseline-remaining-cargo-001 timed out at omega_homology after 1800 seconds and left an IN_PROGRESS receipt; stale PID was stopped manually.",
            "baseline-remaining-cargo-after-homology-001 exceeded the audit lane budget at linear_algebra; the owned cargo process was stopped manually.",
        ],
        "pending": [
            "omega_homology package-specific timeout diagnosis",
            "linear_algebra package-specific timeout diagnosis",
            "native reverse-list and c6 integration probes",
            "isolated mutation receipts",
            "full reviewed contract/packet enforcement mapping",
        ],
        "next_action": "Diagnose the omega_homology and linear_algebra blockers without rerunning the whole Cargo sweep, then update PR #259 with the new evidence rows.",
    })
    (report_root / "RUNBOOK.md").write_text(runbook(), encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
