#!/usr/bin/env python3
"""Deterministic, read-only DAG statement search receipt for Sprint 4 S4.3 §2.

Scans all ``dag/v2/nodes/*/*.json`` statement fields against the declared
Q-cluster search query list and emits a JSON receipt summarizing node counts,
per-term hit counts, and matching node IDs.

Keyword absence does not establish a universal mathematical negative; it
records the exact outcome under the declared query set and revision.

Usage:
  python dag/documentation/sprint4_q_cluster_search.py <repo_root> [--output <receipt.json>]
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
import subprocess
import sys
from collections import Counter
from pathlib import Path

QUERY_TERMS: tuple[str, ...] = (
    "partial trace",
    "trace norm",
    "two-site",
    "sin(2Jt)",
    "sign product",
    "endpoint",
    "incident",
    "short-time",
    "leakage",
    "Tr_u",
    "quotient norm",
)


def _git_head(repo_root: Path) -> str | None:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "HEAD"],
            cwd=str(repo_root),
            text=True,
            stderr=subprocess.DEVNULL,
        )
        return out.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def scan_dag(repo_root: Path, query_terms: tuple[str, ...] = QUERY_TERMS) -> dict:
    pattern = str(repo_root / "dag" / "v2" / "nodes" / "*" / "*.json")
    files = sorted(glob.glob(pattern))
    prefix_counts: Counter[str] = Counter()
    hits_by_term: dict[str, list[str]] = {term: [] for term in query_terms}
    all_hit_ids: set[str] = set()
    read_errors: list[str] = []

    for path in files:
        try:
            with open(path, encoding="utf-8") as fh:
                node = json.load(fh)
        except (OSError, json.JSONDecodeError) as exc:
            read_errors.append(f"{os.path.relpath(path, repo_root)}: {exc}")
            continue
        node_id = str(node.get("id", ""))
        prefix = node_id.split("-", 1)[0] if "-" in node_id else "UNKNOWN"
        prefix_counts[prefix] += 1
        statement = str(node.get("statement", ""))
        stmt_lower = statement.lower()
        for term in query_terms:
            if term.lower() in stmt_lower:
                hits_by_term[term].append(node_id)
                all_hit_ids.add(node_id)

    sorted_hits = {term: sorted(ids) for term, ids in hits_by_term.items()}
    query_digest = hashlib.sha256("\n".join(query_terms).encode("utf-8")).hexdigest()

    return {
        "schema_version": "1.0.0",
        "purpose": "Sprint 4 S4.3 section 2 Q-cluster DAG statement search receipt",
        "authority_effect": "None",
        "repo_head_at_scan": _git_head(repo_root),
        "scope_note": (
            "Substring search (case-insensitive) over dag/v2/nodes/*/*.json statement fields "
            "only. Records matches under this query set; does not establish a universal "
            "mathematical negative."
        ),
        "query_terms": list(query_terms),
        "query_set_sha256": query_digest,
        "total_node_files": len(files),
        "node_counts_by_prefix": dict(sorted(prefix_counts.items())),
        "read_errors": read_errors,
        "hit_counts_by_term": {term: len(ids) for term, ids in sorted_hits.items()},
        "unique_matching_nodes": len(all_hit_ids),
        "matching_node_ids_by_term": sorted_hits,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Receipted DAG statement search for S4.3 §2.")
    parser.add_argument("repo_root", type=Path, help="Repository root containing dag/v2/nodes.")
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Optional path to write the JSON receipt.",
    )
    args = parser.parse_args(argv)

    receipt = scan_dag(args.repo_root)
    payload = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.write_text(payload, encoding="utf-8")
    else:
        sys.stdout.write(payload)
    return 1 if receipt["read_errors"] else 0


if __name__ == "__main__":
    raise SystemExit(main())

