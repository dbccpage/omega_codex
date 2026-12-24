"""
--- yaml
title: cps_collector
file_name: cps_collector.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/observability/cps_collector.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

CPS (Call Path Spec) collector: reads JSONL trace log(s), groups by trace_id, writes one CPS per trace.
Parallel-safe: interleaved logs from multiple workers are grouped and ordered by step.
"""

from __future__ import annotations

import argparse
import glob
import io
import json
import os
import sys
import tempfile
import uuid
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Tuple

EDGE_ORDER = [
    "meta10.start",
    "meta10.decision",
    "meta9.pipeline",
    "adapter.scan.call",
    "kernel.scan.enter",
    "kernel.functor.U",
    "kernel.rule.run",
    "kernel.bus.publish",
    "adapter.scan.return",
    "app.consume",
]


@dataclass
class Row:
    """Normalized log row for one event."""

    event: str
    trace_id: str
    step: int
    ts: Optional[str]
    file: Optional[str]
    module: Optional[str]
    cls: Optional[str]
    fn: Optional[str]
    method: Optional[str]
    rule_id: Optional[str]
    event_type: Optional[str]
    verdict: Optional[str]
    by_rule: Optional[dict]
    by_severity: Optional[dict]
    raw: dict


def _iter_jsonl(paths: Iterable[str]) -> Iterable[dict]:
    """Stream JSON objects from one or more JSONL files (tolerant to malformed lines)."""
    for p in paths:
        if not os.path.isfile(p):
            continue
        with io.open(p, "r", encoding="utf-8") as f:
            for ln, line in enumerate(f, 1):
                s = line.strip()
                if not s:
                    continue
                try:
                    yield json.loads(s)
                except Exception as e:
                    sys.stderr.write(f"[cps] skip malformed {p}:{ln} ({e})\n")


def _norm(row: dict) -> Optional[Row]:
    """Build Row from raw log dict; return None if event or trace_id missing."""
    event = row.get("event")
    trace_id = row.get("trace_id")
    if not event or not trace_id:
        return None
    step = row.get("step")
    try:
        step = int(step) if step is not None else 0
    except (TypeError, ValueError):
        step = 0
    return Row(
        event=event,
        trace_id=str(trace_id),
        step=step,
        ts=row.get("ts") or row.get("@timestamp"),
        file=row.get("file"),
        module=row.get("module"),
        cls=row.get("class") or row.get("cls"),
        fn=row.get("function"),
        method=row.get("method"),
        rule_id=row.get("rule_id"),
        event_type=row.get("event_type"),
        verdict=row.get("verdict"),
        by_rule=row.get("by_rule"),
        by_severity=row.get("by_severity"),
        raw=row,
    )


def _edges(sorted_rows: List[Row]) -> List[dict]:
    """Build edges from ordered rows; dedupe identical consecutive edges."""
    edges: List[dict] = []
    prev_key: Optional[Tuple[str, str, int]] = None
    for i in range(len(sorted_rows) - 1):
        a, b = sorted_rows[i], sorted_rows[i + 1]
        key = (a.event, b.event, b.step)
        if prev_key is not None and key == prev_key:
            continue
        edges.append({
            "from": a.event,
            "to": b.event,
            "file": b.file or b.module,
            "cls": b.cls,
            "fn": b.fn or b.method,
            "rule_id": b.rule_id,
            "event_type": b.event_type,
            "step": b.step,
        })
        prev_key = key
    return edges


def _verdict_from_rows(sorted_rows: List[Row]) -> dict:
    """Extract verdict from last adapter.scan.return row."""
    v = next((r for r in reversed(sorted_rows) if r.event == "adapter.scan.return"), None)
    return {
        "value": v.verdict if v else None,
        "by_rule": v.by_rule if v else None,
        "by_severity": v.by_severity if v else None,
    }


def _wiring_ok(edges: List[dict]) -> bool:
    """True if edge 'from' sequence is full path or stub path (no kernel)."""
    from_list = [e["from"] for e in edges]
    full_prefix = EDGE_ORDER[:-1]
    stub_path = EDGE_ORDER[:4] + [EDGE_ORDER[8]]
    return from_list == full_prefix or from_list == stub_path


def _atomic_write(path: str, payload: dict) -> None:
    """Write JSON to path via temp file + rename."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w", delete=False, encoding="utf-8", dir=os.path.dirname(path), prefix=".tmp-"
    ) as w:
        json.dump(payload, w, indent=2)
        tmp = w.name
    os.replace(tmp, path)


def _validate_schema(cps_path: str, schema_path: str) -> Tuple[bool, Optional[str]]:
    """
    Validate a CPS file against a JSON schema.
    Returns (ok, error_message). If jsonschema is not available, returns (True, None).
    """
    try:
        import jsonschema  # noqa: F401
    except Exception:
        return True, None
    try:
        with open(cps_path, "r", encoding="utf-8") as f:
            cps = json.load(f)
        with open(schema_path, "r", encoding="utf-8") as f:
            schema = json.load(f)
        jsonschema.validate(instance=cps, schema=schema)
        return True, None
    except Exception as e:
        return False, str(e)


def collect_many(
    logs_glob: List[str],
    out_dir: str = ".artifacts/call_path",
    only_trace: Optional[str] = None,
    force: bool = True,
    validate_schema: Optional[str] = None,
) -> Tuple[int, List[str]]:
    """
    Process many JSONL files, group by trace_id, write one CPS per trace.
    Returns (number written, list of trace_ids written).
    """
    paths: List[str] = []
    for g in logs_glob:
        paths.extend(glob.glob(g, recursive=True))
    if not paths:
        sys.stderr.write("[cps] no input logs found\n")
        return 0, []

    groups: Dict[str, List[Row]] = defaultdict(list)
    for raw in _iter_jsonl(paths):
        r = _norm(raw)
        if r is None:
            continue
        if only_trace and r.trace_id != only_trace:
            continue
        groups[r.trace_id].append(r)

    written_ids: List[str] = []
    for trace_id, rows in groups.items():
        if not rows:
            continue
        rows.sort(key=lambda r: (r.step, r.ts or ""))
        edges = _edges(rows)
        cps = {
            "trace_id": trace_id,
            "entrypoint": "application/services/orchestrator.py::solve_problem",
            "edges": edges,
            "verdict": _verdict_from_rows(rows),
            "layer_violations": [],
            "stray_symbols": [],
            "duplicates": [],
            "wiring_ok": _wiring_ok(edges),
        }
        out_path = os.path.join(out_dir, f"{trace_id}.cps.json")
        if not force and os.path.exists(out_path):
            out_mtime = os.path.getmtime(out_path)
            if all(os.path.getmtime(p) <= out_mtime for p in paths):
                continue
        _atomic_write(out_path, cps)
        if validate_schema:
            ok, err = _validate_schema(out_path, validate_schema)
            if not ok:
                sys.stderr.write(f"[cps] schema validation failed for {out_path}: {err}\n")
        written_ids.append(trace_id)
    return len(written_ids), written_ids


def collect(jsonl_path: str, out_dir: str = ".artifacts/call_path") -> str:
    """
    Read one JSONL trace log, build CPS, write one file. Returns trace_id.
    Backward-compatible wrapper; for multiple files use collect_many().
    """
    if not os.path.isfile(jsonl_path):
        raise FileNotFoundError(f"Log file not found: {jsonl_path}")
    count, trace_ids = collect_many([jsonl_path], out_dir=out_dir, force=True)
    if count == 0:
        raise SystemExit("no rows in log")
    return trace_ids[0]


def _main(argv: Optional[list[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="CPS collector (parallel/trace-aware). Groups by trace_id, writes one CPS per trace."
    )
    ap.add_argument(
        "jsonl_path",
        nargs="?",
        default=None,
        help="Path to one JSONL trace log (optional if --logs used)",
    )
    ap.add_argument(
        "out_dir",
        nargs="?",
        default=".artifacts/call_path",
        help="Output directory for CPS file(s)",
    )
    ap.add_argument(
        "--logs",
        nargs="+",
        default=None,
        help="Glob(s) for JSONL logs (e.g. .artifacts/logs/**/*.jsonl); use instead of positional path",
    )
    ap.add_argument("--out", default=None, help="Output directory (overrides out_dir positional)")
    ap.add_argument("--only", default=None, help="Process only this trace_id")
    ap.add_argument("--no-force", action="store_true", help="Skip writing if output newer than inputs")
    ap.add_argument(
        "--validate",
        default=None,
        metavar="SCHEMA",
        help="Path to CPS JSON schema; validate each CPS after writing (exit 2 on failure)",
    )
    args = ap.parse_args(argv)
    out_dir = args.out or args.out_dir
    if args.logs:
        count, _ = collect_many(
            args.logs,
            out_dir=out_dir,
            only_trace=args.only,
            force=not args.no_force,
            validate_schema=args.validate,
        )
        if count == 0:
            sys.stderr.write("[cps] nothing written\n")
            return 1
        if args.validate:
            cps_files = glob.glob(os.path.join(out_dir, "*.cps.json"))
            errors = []
            for f in cps_files:
                ok, err = _validate_schema(f, args.validate)
                if not ok:
                    errors.append((f, err))
            if errors:
                sys.stderr.write("[cps] schema validation failed for:\n")
                for f, err in errors:
                    sys.stderr.write(f"  - {f}: {err}\n")
                return 2
        print(f"[cps] wrote {count} CPS file(s) -> {out_dir}")
        return 0
    jsonl_path = args.jsonl_path
    if not jsonl_path:
        sys.stderr.write("Usage: cps_collector.py <path/to/trace.log.jsonl> [out_dir] [--validate SCHEMA]\n")
        sys.stderr.write("   or: cps_collector.py --logs GLOB [GLOB ...] [--out DIR] [--validate SCHEMA]\n")
        return 1
    trace_id = collect(jsonl_path, out_dir=out_dir)
    if args.validate:
        out_path = str(Path(out_dir) / f"{trace_id}.cps.json")
        ok, err = _validate_schema(out_path, args.validate)
        if not ok:
            sys.stderr.write(f"[cps] schema validation failed for {out_path}: {err}\n")
            return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
