#!/usr/bin/env python3
"""Deterministic observability and evidence helpers for omega-math-dev.

This tool does not develop proofs, change encyclopedia rigor status, certify a
packet, or mint authority.  Its only mutating operations are:

* ``recover --apply``: change mechanically resolved BLOCKED queue rows to
  QUEUED, after refusing a dirty queue file; and
* ``record``: write one immutable experiment JSON file.

All other commands are read-only.
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime as dt
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Sequence


SCHEMA_VERSION = "omega.autoresearch.experiment.v1"
QUEUE_STATES = {"QUEUED", "IN_PROGRESS", "DONE"}
READY_ENTRY_STATUSES = {"PROVED-PROSE", "MECHANIZED"}
EXPERIMENT_STATUSES = {
    "keep",
    "reject",
    "invalid",
    "inconclusive",
    "infrastructure-failure",
}
NON_INSTANTIATED_PACKETS = {
    "governance_obstruction_packet.md",
    "omega_obstruction_packet_standard.md",
    "proof_obstruction_packet.md",
    "proof_task_packet.md",
    "rust_obstruction_packet.md",
    "rust_task_packet.md",
}
HUMAN_ONLY_BLOCK_MARKERS = (
    "open mathematics",
    "fresh original proof",
    "governance",
    "axiom adoption",
    "decision on strong vs weak",
    "original by-contradiction proof",
    "needs ext:",
    "kind re-adjudication",
    "counterexample/certificate surface",
    "concrete non-tfim hamiltonian",
)
ID_RE = re.compile(r"(?:ENC-\d{4}|PL-[A-Za-z0-9-]+|ext:[a-z0-9-]+)")
BLOCKED_RE = re.compile(r"^BLOCKED@(?P<stage>[^:|\s]+):\s*(?P<reason>.+)$")
ROLLUP_RE = re.compile(
    r"^\|\s*(ENC-\d+)\s*\|\s*(.*?)\s*\|\s*"
    r"(PROVED-PROSE|MECHANIZED|DEFINED|CONDITIONAL|CONJECTURE|SKETCH|STANDARD|INTERPRETIVE|OPEN)"
    r"\s*\|\s*(NOT-STARTED|TARGETED|MECHANIZED-PARTIAL|MECHANIZED)"
    r"\s*\|\s*(.*?)\s*\|\s*(yes|no)\s*\|$"
)
OPEN_PACKET_RE = re.compile(
    r"(?:OpenResidual|Open Residual|LiftNeeded|Lift-Needed|ActiveClosureFailure|"
    r"Packet-Refinement-Needed|Oracle-Needed|OracleNeeded|\[OPEN\]|"
    r"OPEN\s*/\s*GATING|\bCONDITIONAL\b)",
    re.IGNORECASE,
)


@dataclasses.dataclass
class QueueRow:
    line_index: int
    cells: list[str]
    raw: str

    @property
    def item_id(self) -> str:
        return self.cells[0]

    @property
    def status(self) -> str:
        return self.cells[3]

    @property
    def date(self) -> str:
        return self.cells[6]

    @property
    def note(self) -> str:
        return self.cells[7]

    def render(self) -> str:
        return "| " + " | ".join(self.cells) + " |"


@dataclasses.dataclass(frozen=True)
class RollupRow:
    item_id: str
    name: str
    status: str
    lean_status: str
    lean_refs: str
    has_obligations: str


@dataclasses.dataclass(frozen=True)
class RecoveryResult:
    item_id: str
    recoverable: bool
    code: str
    evidence: str


def repo_root() -> Path:
    override = os.environ.get("OMEGA_REPO_ROOT")
    if override:
        return Path(override).resolve()
    return Path(__file__).resolve().parents[4]


def paths(root: Path) -> dict[str, Path]:
    encyclopedia = root / "omega_engine" / "research" / "encyclopedia"
    return {
        "queue": encyclopedia / "work_queue.md",
        "rollup": encyclopedia / "indexes" / "lean_obligations" / "rollup.md",
        "lean_views": encyclopedia / "indexes" / "lean_obligations",
        "packets": root
        / "omega_engine"
        / "general_theory_of_obstruction_calculus"
        / "packets",
        "experiments": encyclopedia / "experiments",
        "lakefile": root / "omega_engine" / "lean4" / "lakefile.lean",
    }


def parse_queue_text(text: str) -> tuple[list[QueueRow], list[tuple[int, str]]]:
    rows: list[QueueRow] = []
    malformed: list[tuple[int, str]] = []
    for index, line in enumerate(text.splitlines()):
        if not re.match(r"^\|\s*(?:ENC-|PL-|rip:|ext:)", line):
            continue
        # Queue notes sometimes contain mathematical bars such as ``||d1 h||_1``.
        # The first seven separators define the schema; every later bar belongs
        # to the final note cell.
        cells = [cell.strip() for cell in line.strip().strip("|").split("|", 7)]
        if len(cells) != 8:
            malformed.append((index, line))
            continue
        rows.append(QueueRow(index, cells, line))
    return rows, malformed


def read_queue(path: Path) -> tuple[str, list[QueueRow], list[tuple[int, str]]]:
    text = path.read_text(encoding="utf-8")
    rows, malformed = parse_queue_text(text)
    return text, rows, malformed


def parse_rollup_text(text: str) -> list[RollupRow]:
    rows: list[RollupRow] = []
    for line in text.splitlines():
        match = ROLLUP_RE.match(line)
        if not match:
            continue
        rows.append(RollupRow(*match.groups()))
    return rows


def read_rollup(path: Path) -> list[RollupRow]:
    return parse_rollup_text(path.read_text(encoding="utf-8"))


def status_kind(status: str) -> str:
    if status in QUEUE_STATES:
        return status
    if BLOCKED_RE.match(status):
        return "BLOCKED"
    return "MALFORMED"


def parse_date(value: str) -> dt.date | None:
    try:
        return dt.date.fromisoformat(value)
    except ValueError:
        return None


def packet_has_open_residual(path: Path) -> bool:
    if path.name in NON_INSTANTIATED_PACKETS:
        return False
    return bool(OPEN_PACKET_RE.search(path.read_text(encoding="utf-8")))


def next_items(rows: Sequence[QueueRow], limit: int = 3) -> list[str]:
    active = sorted(row.item_id for row in rows if row.status == "IN_PROGRESS")
    queued = sorted(
        (row for row in rows if row.status == "QUEUED"),
        key=lambda row: (
            -(int(row.cells[5]) if row.cells[5].isdigit() else -1),
            row.item_id,
        ),
    )
    result = [f"resume:{item}" for item in active]
    result.extend(row.item_id for row in queued)
    if len(result) < limit:
        result.append("sync-required")
    return result[:limit]


def build_dashboard(
    queue_rows: Sequence[QueueRow],
    rollup_rows: Sequence[RollupRow],
    packet_paths: Sequence[Path],
    as_of: dt.date,
) -> dict:
    blocked = [row for row in queue_rows if status_kind(row.status) == "BLOCKED"]
    blocked_by_stage: dict[str, int] = {}
    for row in blocked:
        match = BLOCKED_RE.match(row.status)
        assert match is not None
        stage = match.group("stage")
        blocked_by_stage[stage] = blocked_by_stage.get(stage, 0) + 1
    done_recent = 0
    for row in queue_rows:
        touched = parse_date(row.date)
        if (
            row.status == "DONE"
            and touched is not None
            and 0 <= (as_of - touched).days <= 6
        ):
            done_recent += 1
    mechanized = sum(row.lean_status == "MECHANIZED" for row in rollup_rows)
    fast_track = sum(
        row.lean_status == "NOT-STARTED" and row.status in READY_ENTRY_STATUSES
        for row in rollup_rows
    )
    return {
        "as_of": as_of.isoformat(),
        "total_queue_items": len(queue_rows),
        "in_progress": sum(row.status == "IN_PROGRESS" for row in queue_rows),
        "blocked": len(blocked),
        "blocked_by_stage": dict(sorted(blocked_by_stage.items())),
        "done_last_7_days": done_recent,
        "malformed_lifecycle_rows": sum(
            status_kind(row.status) == "MALFORMED" for row in queue_rows
        ),
        "lean_mechanized": mechanized,
        "lean_total": len(rollup_rows),
        "lean_fast_track_eligible": fast_track,
        "gtoc_packets_with_open_residuals": sum(
            packet_has_open_residual(path) for path in packet_paths
        ),
        "gtoc_packet_total": len(packet_paths),
        "next_3": next_items(queue_rows),
    }


def render_dashboard(data: dict) -> str:
    breakdown = (
        ", ".join(
            f"{stage}={count}" for stage, count in data["blocked_by_stage"].items()
        )
        or "none"
    )
    next_three = ", ".join(data["next_3"])
    rows = [
        ("Total queue items", str(data["total_queue_items"])),
        ("IN_PROGRESS", str(data["in_progress"])),
        ("BLOCKED", f"{data['blocked']} ({breakdown})"),
        ("Malformed lifecycle rows", str(data["malformed_lifecycle_rows"])),
        ("DONE (last 7 days)", str(data["done_last_7_days"])),
        (
            "Lean obligations: MECHANIZED",
            f"{data['lean_mechanized']} / {data['lean_total']}",
        ),
        (
            "Lean obligations: NOT-STARTED with >= PROVED-PROSE",
            str(data["lean_fast_track_eligible"]),
        ),
        (
            "GTOC packets with open residuals",
            f"{data['gtoc_packets_with_open_residuals']} / {data['gtoc_packet_total']} (textual diagnostic)",
        ),
        ("Next 3 items by priority", next_three),
    ]
    lines = ["| Metric | Value |", "|---|---:|"]
    lines.extend(f"| {name} | {value} |" for name, value in rows)
    return "\n".join(lines)


def resolved_queue_status(status: str) -> bool:
    if status == "DONE":
        return True
    prefixes = ("PROVED-PROSE", "MECHANIZED", "DISCHARGED")
    return status.startswith(prefixes)


def explicit_paths(reason: str) -> list[str]:
    candidates = re.findall(r"`([^`]+)`", reason)
    return [
        value
        for value in candidates
        if "/" in value or "\\" in value or Path(value).suffix
    ]


def check_recovery(
    row: QueueRow,
    all_rows: Sequence[QueueRow],
    rollup_rows: Sequence[RollupRow],
    root: Path,
) -> RecoveryResult:
    match = BLOCKED_RE.match(row.status)
    if match is None:
        return RecoveryResult(row.item_id, False, "not-blocked", row.status)
    reason = match.group("reason")
    lowered = reason.lower()
    for marker in HUMAN_ONLY_BLOCK_MARKERS:
        if marker in lowered:
            return RecoveryResult(
                row.item_id,
                False,
                "human-or-research-judgment",
                f"reason contains governed marker: {marker}",
            )

    queue_status = {candidate.item_id: candidate.status for candidate in all_rows}
    entry_status = {candidate.item_id: candidate.status for candidate in rollup_rows}
    dependencies = [item for item in ID_RE.findall(reason) if item != row.item_id]
    if dependencies:
        unresolved: list[str] = []
        resolved: list[str] = []
        for dependency in dependencies:
            if dependency in queue_status and resolved_queue_status(
                queue_status[dependency]
            ):
                resolved.append(f"{dependency}={queue_status[dependency]}")
            elif (
                dependency in entry_status
                and entry_status[dependency] in READY_ENTRY_STATUSES
            ):
                resolved.append(f"{dependency}={entry_status[dependency]}")
            else:
                observed = queue_status.get(
                    dependency, entry_status.get(dependency, "missing")
                )
                unresolved.append(f"{dependency}={observed}")
        if unresolved:
            return RecoveryResult(
                row.item_id,
                False,
                "dependency-unresolved",
                ", ".join(unresolved),
            )
        return RecoveryResult(
            row.item_id,
            True,
            "dependency-discharged",
            ", ".join(resolved),
        )

    referenced_paths = explicit_paths(reason)
    if referenced_paths:
        missing = [value for value in referenced_paths if not (root / value).exists()]
        if missing:
            return RecoveryResult(
                row.item_id,
                False,
                "binding-missing",
                ", ".join(missing),
            )
        return RecoveryResult(
            row.item_id,
            True,
            "binding-present",
            ", ".join(referenced_paths),
        )

    return RecoveryResult(
        row.item_id,
        False,
        "unstructured-condition",
        "free-text blocker has no mechanically checkable dependency or path",
    )


def recover_queue(
    queue_path: Path,
    rollup_path: Path,
    root: Path,
    apply: bool,
    recovery_date: dt.date,
) -> tuple[list[RecoveryResult], int]:
    original, rows, malformed = read_queue(queue_path)
    if malformed:
        raise ValueError(
            "queue contains table rows with an unexpected number of columns; refusing mutation"
        )
    rollup = read_rollup(rollup_path)
    blocked = [row for row in rows if status_kind(row.status) == "BLOCKED"]
    results = [check_recovery(row, rows, rollup, root) for row in blocked]
    recoverable = {result.item_id: result for result in results if result.recoverable}
    if apply and recoverable:
        ensure_queue_clean(root, queue_path)
        lines = original.splitlines()
        by_id = {row.item_id: row for row in rows}
        for item_id, result in recoverable.items():
            row = by_id[item_id]
            previous = row.status
            row.cells[3] = "QUEUED"
            recovery_note = (
                f"RECOVERED {recovery_date.isoformat()}: `{previous}` rechecked; "
                f"{result.code}: {result.evidence}."
            )
            row.cells[7] = f"{row.note} {recovery_note}".strip()
            lines[row.line_index] = row.render()
        suffix = "\n" if original.endswith("\n") else ""
        queue_path.write_text("\n".join(lines) + suffix, encoding="utf-8")
    return results, len(recoverable)


def ensure_queue_clean(root: Path, queue_path: Path) -> None:
    relative = queue_path.relative_to(root)
    for staged in (False, True):
        command = ["git", "diff"]
        if staged:
            command.append("--cached")
        command.extend(["--quiet", "--", str(relative)])
        result = subprocess.run(command, cwd=root, check=False)
        if result.returncode != 0:
            raise RuntimeError(
                "work_queue.md has staged or unstaged changes; refusing recover --apply"
            )


def render_recovery(results: Sequence[RecoveryResult], applied: bool) -> str:
    lines = [
        "| Item | Result | Reason code | Evidence |",
        "|---|---|---|---|",
    ]
    for result in results:
        outcome = (
            "QUEUED"
            if applied and result.recoverable
            else ("recoverable" if result.recoverable else "unresolved")
        )
        evidence = result.evidence.replace("|", "\\|")
        lines.append(f"| {result.item_id} | {outcome} | {result.code} | {evidence} |")
    return "\n".join(lines)


def normalize_paper(value: str) -> str:
    normalized = value.strip().lower().replace("paper", "")
    return normalized.strip("_- ")


def lean_target_for(paper: str, lakefile: Path) -> str | None:
    source = lakefile.read_text(encoding="utf-8")
    targets = re.findall(r"lean_lib\s+«([^»]+)»", source)
    wanted = normalize_paper(paper)
    candidates = [f"Paper{wanted}", wanted.upper()]
    for candidate in candidates:
        for target in targets:
            if target.lower() == candidate.lower():
                return target
    # GT paper libraries use descriptive suffixes (for example,
    # Paper999_GTLA). Accept only a unique suffix match; ambiguity remains a
    # hard stop that requires a verified --target override.
    prefixed = [
        target for target in targets if target.lower().startswith(f"paper{wanted}_")
    ]
    if len(prefixed) == 1:
        return prefixed[0]
    return None


def lean_candidates(view_path: Path) -> list[RollupRow]:
    return [
        row
        for row in read_rollup(view_path)
        if row.lean_status == "NOT-STARTED" and row.status in READY_ENTRY_STATUSES
    ]


def git_output(
    root: Path, args: Sequence[str], default: str | None = None
) -> str | None:
    result = subprocess.run(
        ["git", *args], cwd=root, text=True, capture_output=True, check=False
    )
    if result.returncode != 0:
        return default
    return result.stdout.strip()


def staged_diff_hash(root: Path, experiments: Path) -> str:
    relative = experiments.relative_to(root).as_posix()
    result = subprocess.run(
        [
            "git",
            "diff",
            "--cached",
            "--binary",
            "--",
            ".",
            f":(exclude){relative}/**",
        ],
        cwd=root,
        capture_output=True,
        check=True,
    )
    return hashlib.sha256(result.stdout).hexdigest()


def parse_gate(value: str) -> dict:
    parts = value.split(":", 2)
    if len(parts) < 2 or parts[1] not in {"pass", "fail", "not-run"}:
        raise ValueError("gate must be ID:pass|fail|not-run[:RECEIPT_SHA256]")
    return {
        "id": parts[0],
        "result": parts[1],
        "receipt_sha256": parts[2] if len(parts) == 3 else None,
    }


def safe_slug(value: str) -> str:
    slug = re.sub(r"[^a-z0-9]+", "-", value.lower()).strip("-")
    return slug[:80] or "item"


def build_experiment_record(
    args: argparse.Namespace, root: Path, experiments: Path
) -> dict:
    recorded_at = args.recorded_at or dt.datetime.now(dt.timezone.utc).isoformat()
    experiment_id = args.experiment_id or (
        f"mathdev-{recorded_at[:10].replace('-', '')}-{safe_slug(args.item_id)}"
    )
    diff_hash = args.diff_hash or staged_diff_hash(root, experiments)
    changed_paths = args.changed_path or (
        (git_output(root, ["diff", "--cached", "--name-only"], "") or "").splitlines()
    )
    base_commit = args.base_commit or git_output(root, ["rev-parse", "HEAD"])
    staged_tree = git_output(root, ["write-tree"])
    gates = [parse_gate(value) for value in args.gate]
    record = {
        "schema_version": SCHEMA_VERSION,
        "experiment_id": experiment_id,
        "parent_experiment_id": args.parent_experiment_id,
        "level": "L1",
        "loop_manifest_sha256": args.loop_manifest_sha256,
        "repository": {
            "base_commit": base_commit,
            "candidate_commit": None,
            "candidate_tree_before_record": staged_tree,
            "worktree_clean_before": None,
            "accepted_head_before": base_commit,
            "recording_phase": "pre-commit",
        },
        "hypothesis": {
            "id": args.item_id,
            "statement": args.hypothesis,
            "operator": "encyclopedia-status-upgrade",
            "predicted_metric_effect": {"attempted_status": args.attempted_status},
        },
        "change": {
            "allowed_paths": args.allowed_path,
            "changed_paths": changed_paths,
            "diff_sha256": diff_hash,
            "patch_artifact": None,
            "normalized_diff_fingerprint": diff_hash,
            "near_duplicate_of": args.near_duplicate_of,
        },
        "environment": {
            "toolchain": f"python {sys.version.split()[0]}",
            "target": "omega-math-dev",
            "cache_mode": "repository-local",
            "cache_id": None,
            "network": "not-recorded",
            "resource_limit": {
                "wall_seconds": args.wall_limit_seconds,
                "memory_mib": None,
                "cpus": None,
            },
        },
        "corpus": {
            "partition": "repository-item",
            "manifest_sha256": None,
            "case_ids": [args.item_id],
            "case_hashes": [],
        },
        "proposal": {
            "model": args.model,
            "run_id": args.run_id,
            "seed": args.seed,
            "token_count": args.token_count,
        },
        "protected_manifest_before": args.protected_manifest_before,
        "protected_manifest_after": args.protected_manifest_after,
        "commands": [],
        "gates": gates,
        "metrics": [],
        "sampling": {"trial": 1, "order": "single", "confidence_rule": "all-gates"},
        "status": args.status,
        "reason_code": args.reason_code,
        "cost": {
            "wall_seconds": args.wall_seconds,
            "cpu_seconds": None,
            "peak_memory_mib": None,
            "model_tokens": args.token_count,
            "currency_usd": None,
        },
        "rollback": {"performed": args.rollback_performed, "post_action_head": None},
        "artifacts_manifest_sha256": None,
        "human_replay_report": None,
        "recorded_at": recorded_at,
        "omega_math_dev": {
            "item_id": args.item_id,
            "attempted_status": args.attempted_status,
            "adversary_tier": args.adversary_tier,
            "regen_exit_code": args.regen_exit_code,
            "lean_target": args.lean_target,
            "lean_exit_code": args.lean_exit_code,
            "axiom_audit": args.axiom_audit,
        },
    }
    return record


def write_experiment_record(record: dict, experiments: Path, dry_run: bool) -> Path:
    path = experiments / f"{record['experiment_id']}.json"
    payload = json.dumps(record, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    if dry_run:
        sys.stdout.write(payload)
        return path
    experiments.mkdir(parents=True, exist_ok=True)
    if path.exists():
        raise FileExistsError(f"immutable experiment record already exists: {path}")
    path.write_text(payload, encoding="utf-8")
    return path


def cmd_dashboard(args: argparse.Namespace) -> int:
    root = repo_root()
    resolved = paths(root)
    _, queue_rows, malformed = read_queue(resolved["queue"])
    if malformed:
        raise ValueError(f"{len(malformed)} malformed queue table rows")
    rollup_rows = read_rollup(resolved["rollup"])
    packet_paths = sorted(resolved["packets"].glob("*.md"))
    as_of = dt.date.fromisoformat(args.as_of) if args.as_of else dt.date.today()
    data = build_dashboard(queue_rows, rollup_rows, packet_paths, as_of)
    if args.json:
        print(json.dumps(data, indent=2, sort_keys=True))
    else:
        print(render_dashboard(data))
    return 0


def cmd_recover(args: argparse.Namespace) -> int:
    root = repo_root()
    resolved = paths(root)
    recovery_date = dt.date.fromisoformat(args.date) if args.date else dt.date.today()
    results, recoverable = recover_queue(
        resolved["queue"], resolved["rollup"], root, args.apply, recovery_date
    )
    print(render_recovery(results, args.apply))
    print(
        f"\nrecoverable={recoverable} unresolved={len(results) - recoverable} "
        f"applied={'yes' if args.apply else 'no'}"
    )
    return 0


def cmd_lean_candidates(args: argparse.Namespace) -> int:
    root = repo_root()
    resolved = paths(root)
    paper = normalize_paper(args.paper)
    view = resolved["lean_views"] / f"paper_{paper}.md"
    if not view.exists():
        raise FileNotFoundError(
            f"no generated Lean obligation view for paper {paper}: {view}"
        )
    candidates = lean_candidates(view)
    target = args.target or lean_target_for(paper, resolved["lakefile"])
    print(f"paper={paper} target={target or 'UNRESOLVED'} eligible={len(candidates)}")
    print("| Item | Entry status | Lean status | Name |")
    print("|---|---|---|---|")
    for row in candidates:
        print(f"| {row.item_id} | {row.status} | {row.lean_status} | {row.name} |")
    if candidates and target is None:
        print(
            "\nTarget is unresolved; supply --target only after verifying lakefile.lean."
        )
        return 2
    return 0


def cmd_record(args: argparse.Namespace) -> int:
    if args.status not in EXPERIMENT_STATUSES:
        raise ValueError(f"invalid experiment status: {args.status}")
    root = repo_root()
    experiments = paths(root)["experiments"]
    record = build_experiment_record(args, root, experiments)
    path = write_experiment_record(record, experiments, args.dry_run)
    if not args.dry_run:
        print(path.relative_to(root).as_posix())
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    dashboard = sub.add_parser(
        "dashboard", help="render the joined read-only status dashboard"
    )
    dashboard.add_argument("--as-of", help="YYYY-MM-DD, for reproducible 7-day counts")
    dashboard.add_argument(
        "--json", action="store_true", help="emit machine-readable JSON"
    )
    dashboard.set_defaults(func=cmd_dashboard)

    recover = sub.add_parser("recover", help="recheck every BLOCKED row conservatively")
    recover.add_argument(
        "--apply", action="store_true", help="write mechanically recovered rows"
    )
    recover.add_argument("--date", help="YYYY-MM-DD recovery date")
    recover.set_defaults(func=cmd_recover)

    lean = sub.add_parser(
        "lean-candidates", help="list paper-scoped fast-track candidates"
    )
    lean.add_argument("paper")
    lean.add_argument("--target", help="verified lake target override")
    lean.set_defaults(func=cmd_lean_candidates)

    record = sub.add_parser(
        "record", help="write one harness-compatible experiment record"
    )
    record.add_argument("--item-id", required=True)
    record.add_argument("--hypothesis", required=True)
    record.add_argument("--attempted-status", required=True)
    record.add_argument("--status", required=True, choices=sorted(EXPERIMENT_STATUSES))
    record.add_argument("--reason-code", required=True)
    record.add_argument("--gate", action="append", default=[])
    record.add_argument("--allowed-path", action="append", default=[])
    record.add_argument("--changed-path", action="append", default=[])
    record.add_argument("--diff-hash")
    record.add_argument("--base-commit")
    record.add_argument("--experiment-id")
    record.add_argument("--parent-experiment-id")
    record.add_argument("--loop-manifest-sha256")
    record.add_argument("--near-duplicate-of")
    record.add_argument("--model", default="not-recorded")
    record.add_argument("--run-id")
    record.add_argument("--seed", type=int)
    record.add_argument("--token-count", type=int, default=0)
    record.add_argument("--wall-seconds", type=float, default=0.0)
    record.add_argument("--wall-limit-seconds", type=float)
    record.add_argument("--adversary-tier", choices=["T0", "T1", "T2", "T3"])
    record.add_argument("--regen-exit-code", type=int)
    record.add_argument("--lean-target")
    record.add_argument("--lean-exit-code", type=int)
    record.add_argument("--axiom-audit")
    record.add_argument("--protected-manifest-before")
    record.add_argument("--protected-manifest-after")
    record.add_argument("--rollback-performed", action="store_true")
    record.add_argument("--recorded-at")
    record.add_argument("--dry-run", action="store_true")
    record.set_defaults(func=cmd_record)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except (FileNotFoundError, FileExistsError, RuntimeError, ValueError) as error:
        parser.error(str(error))
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
