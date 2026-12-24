"""Audit hardened lambda files against the canonical schema.

Runs governance checks on lambda_registry.jsonl:
- Schema validation (required fields)
- Status validation (valid status values)
- Tier consistency
- Duplicate ID detection
- Source file existence
- Adjacency graph integrity (if available)
"""

import hashlib
import json
import re
from pathlib import Path

from courage.config import Paths

_LAMBDA_SCHEMA_REQUIRED = frozenset({"id", "name", "tier", "domain", "status", "source_file", "substrate"})
_VALID_STATUSES = frozenset({"Goo", "Crystal", "Crystallized", "Forge", "Diamond", "Mature"})
_VALID_SUBSTRATES = frozenset({"Python", "Rust", "Lean4", "Python (NumPy) -> Rust (ndarray)"})


def run(root: Path, flags: list[str]) -> None:
    """Audit hardened lambdas against the canonical schema."""
    paths = Paths(root)
    as_json = "--json" in flags

    registry_path = paths.lambda_registry
    adjacency_path = paths.adjacency_graph
    lambdas_dir = paths.hardened_lambdas_dir

    if not registry_path.exists():
        print(f"[ERROR] Registry not found: {registry_path}")
        return

    if not as_json:
        print("═══ OMEGA ENGINE — GOVERNANCE AUDIT ═══\n")

    # Load registry
    entries: list[dict] = []
    errors: list[dict] = []
    seen_ids: dict[str, int] = {}

    with open(registry_path, "r", encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, start=1):
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError as e:
                errors.append({"line": lineno, "rule": "JSON_PARSE", "message": f"Malformed JSON: {e}", "severity": "ERROR"})
                continue
            entries.append(obj)

            # Schema: required fields
            missing = _LAMBDA_SCHEMA_REQUIRED - set(obj.keys())
            if missing:
                errors.append({
                    "line": lineno,
                    "rule": "SCHEMA_MISSING_FIELD",
                    "lambda_id": obj.get("id", "?"),
                    "message": f"Missing required fields: {', '.join(sorted(missing))}",
                    "severity": "ERROR",
                })

            # Status validation
            status = obj.get("status", "")
            if status and status not in _VALID_STATUSES:
                errors.append({
                    "line": lineno,
                    "rule": "INVALID_STATUS",
                    "lambda_id": obj.get("id", "?"),
                    "message": f"Invalid status '{status}', expected one of: {', '.join(sorted(_VALID_STATUSES))}",
                    "severity": "WARN",
                })

            # Tier validation
            tier = obj.get("tier")
            if tier is not None and not isinstance(tier, int):
                errors.append({
                    "line": lineno,
                    "rule": "INVALID_TIER",
                    "lambda_id": obj.get("id", "?"),
                    "message": f"Tier must be int, got {type(tier).__name__}: {tier}",
                    "severity": "ERROR",
                })

            # Duplicate ID detection
            lid = obj.get("id", "")
            if lid in seen_ids:
                errors.append({
                    "line": lineno,
                    "rule": "DUPLICATE_ID",
                    "lambda_id": lid,
                    "message": f"Duplicate lambda ID (first seen line {seen_ids[lid]})",
                    "severity": "ERROR",
                })
            else:
                seen_ids[lid] = lineno

            # Source file existence
            source_file = obj.get("source_file", "")
            if source_file:
                src_path = lambdas_dir / source_file
                if not src_path.exists():
                    errors.append({
                        "line": lineno,
                        "rule": "MISSING_SOURCE",
                        "lambda_id": obj.get("id", "?"),
                        "message": f"Source file not found: {source_file}",
                        "severity": "WARN",
                    })

    # Content hash validation
    hashed_count = 0
    hash_mismatches = 0
    for entry in entries:
        content_hash = entry.get("content_hash")
        source_file = entry.get("source_file", "")
        if content_hash and content_hash not in (None, "pending", "null") and source_file:
            src_path = lambdas_dir / source_file
            if src_path.exists():
                hashed_count += 1
                try:
                    actual_hash = hashlib.sha256(src_path.read_bytes()).hexdigest()
                    if actual_hash != content_hash:
                        hash_mismatches += 1
                        errors.append({
                            "rule": "HASH_MISMATCH",
                            "lambda_id": entry.get("id", "?"),
                            "message": f"Content hash mismatch for {source_file}",
                            "severity": "WARN",
                        })
                except Exception:
                    pass

    # Adjacency check
    adj_issues = []
    if adjacency_path.exists():
        try:
            adj_graph = json.loads(adjacency_path.read_text(encoding="utf-8"))
            for section_key in ("LambdaUniverse", "MetaSystems", "FieldSystems"):
                section = adj_graph.get(section_key, {})
                if not isinstance(section, dict):
                    continue
                for node_name, node_data in section.items():
                    if isinstance(node_data, dict) and "edges_to" in node_data:
                        for target in node_data["edges_to"]:
                            if target not in section:
                                adj_issues.append({
                                    "rule": "ADJ_DANGLING",
                                    "message": f"Edge {node_name} -> {target} (target not defined)",
                                    "severity": "WARN",
                                })
        except Exception as e:
            adj_issues.append({"rule": "ADJ_LOAD_FAIL", "message": str(e), "severity": "ERROR"})

    # Meta9 governance checker (optional)
    meta9_report = None
    try:
        from anomalon_kernel.domain.rules.governance_checker import run_audit
        if adjacency_path.exists():
            meta9_report = run_audit(registry_path, adjacency_path)
    except Exception:
        pass

    # Build report
    error_count = sum(1 for e in errors if e.get("severity") == "ERROR")
    warn_count = sum(1 for e in errors if e.get("severity") == "WARN")

    tier_dist: dict[int, int] = {}
    status_dist: dict[str, int] = {}
    domain_dist: dict[str, int] = {}
    for e in entries:
        t = e.get("tier", -1)
        tier_dist[t] = tier_dist.get(t, 0) + 1
        s = e.get("status", "unknown")
        status_dist[s] = status_dist.get(s, 0) + 1
        d = e.get("domain", "unknown")
        domain_dist[d] = domain_dist.get(d, 0) + 1

    report = {
        "total_lambdas": len(entries),
        "errors": error_count,
        "warnings": warn_count,
        "duplicate_ids": sum(1 for e in errors if e.get("rule") == "DUPLICATE_ID"),
        "missing_sources": sum(1 for e in errors if e.get("rule") == "MISSING_SOURCE"),
        "hash_checked": hashed_count,
        "hash_mismatches": hash_mismatches,
        "adjacency_issues": len(adj_issues),
        "tier_distribution": dict(sorted(tier_dist.items())),
        "status_distribution": dict(sorted(status_dist.items())),
        "top_domains": dict(sorted(domain_dist.items(), key=lambda x: -x[1])[:15]),
        "issues": errors + adj_issues,
    }
    if meta9_report:
        report["meta9_counts"] = meta9_report.get("counts", {})

    if as_json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(f"  Registry: {registry_path}")
        print(f"  Total lambdas: {len(entries)}")
        print(f"  Errors: {error_count}  Warnings: {warn_count}")
        print(f"  Duplicate IDs: {report['duplicate_ids']}")
        print(f"  Missing source files: {report['missing_sources']}")
        print(f"  Hash-checked: {hashed_count}  Mismatches: {hash_mismatches}")
        if adj_issues:
            print(f"  Adjacency issues: {len(adj_issues)}")
        if meta9_report:
            mc = meta9_report.get("counts", {})
            print(f"  Meta9: {mc.get('ERROR', 0)} errors, {mc.get('WARN', 0)} warnings")
        print("\n  Tier distribution:")
        for t, c in sorted(tier_dist.items()):
            print(f"    Tier {t}: {c}")
        print("\n  Status distribution:")
        for s, c in sorted(status_dist.items(), key=lambda x: -x[1]):
            print(f"    {s}: {c}")
        if errors:
            top_errors = [e for e in errors if e.get("severity") == "ERROR"][:10]
            if top_errors:
                print(f"\n  Top errors ({len(top_errors)}/{error_count}):")
                for e in top_errors:
                    lid = e.get("lambda_id", "?")
                    print(f"    [{e['rule']}] {lid}: {e['message'][:80]}")
        print(f"\n{'=' * 60}")
