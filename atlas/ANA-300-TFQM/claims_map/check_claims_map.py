#!/usr/bin/env python3
"""Dry-run checker for the claims_map candidate (ANA-300 pilot, Part C).

Stdlib only. Reads three TSV projections, writes one JSON report to stdout
(or --output). No database, no network, no writes besides --output.
AuthorityEffect: None -- this checks mapping *disposition completeness*
only. It does not register, verify, or promote any claim, and a clean
report says nothing about claim truth or evidence adequacy.

Semantics follow DESIGN.md sections 5-7:

  * Candidate mappings never satisfy an antijoin; only `accepted` do.
    Candidate-only claims/nodes are their own class, never pooled.
  * Cardinality: `exact` 1->1; `joint` AND (registers iff one accepted
    alternative group's ALL targets are present); `alternative` OR (any
    one target carries it); `bundle` many claims -> 1 node; `unmapped`
    explicit 1->0 disposition with a reason. Absent mapping row is NOT
    unmapped.
  * A mapping bound to a superseded claim revision is stale and does not
    disposition the claim until re-accepted at the current revision
    (section 7.4 strict form). Stale is checked only when both the ledger
    row and the mapping row carry a non-empty claim_rev_id.
  * DAG nodes without a paper claim are expected to be numerous
    (section 1.4) and are classification, not a defect count. The
    defect-shaped direction is ledger claims without a disposition.
  * Duplicate IDs are findings for adjudication, not auto-deletions.

"Undispositioned" (the --strict gate) = a unique ledger claim with no
accepted, current-revision, complete disposition (mapped_* or
explicitly_unmapped). Sub-reasons are reported per claim:
incomplete_target / stale_only / candidate_only / rejected_only /
undispositioned (no mapping row at all).

Input TSVs (header row required, tab-separated, extra columns ignored,
blank lines skipped, values stripped):

  ledger.tsv    required: paper_id, claim_id
                optional: claim_rev_id, status_local, status_class,
                          paper_pointer, statement, terms, row_digest
  mapping.tsv   required: paper_id, claim_id, shape, review_status
                optional: mapping_id, claim_rev_id, alternative_id,
                          dag_version, node_id, fidelity, unmapped_reason,
                          expected_target_count, reviewer, rationale
                shape in {exact, joint, alternative, bundle, unmapped};
                review_status in {candidate, accepted, rejected};
                node_id empty iff shape=unmapped; alternative_id groups
                joint/alternative targets (defaults to mapping_id, else a
                per-row singleton); expected_target_count, when given on
                a joint group, is the reviewed group size.
  dag_nodes.tsv required: node_id
                optional: dag_version, locator, node_kind, status_supplied
                Node identity is (dag_version, node_id); dag_version
                defaults to "" on both sides and must match exactly.

Exit codes: 0 = report produced (and, under --strict, no undispositioned
claims); 1 = --strict and >=1 undispositioned claim; 2 = input error
(unreadable file, missing required column). Row-level problems (bad
vocabulary, shape/node inconsistency, references to unknown claims/nodes)
are integrity findings inside the report, not fatal errors.
"""

from __future__ import annotations

import argparse
import csv
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

SHAPES = ("exact", "joint", "alternative", "bundle", "unmapped")
REVIEW_STATUSES = ("candidate", "accepted", "rejected")
FIDELITIES = (
    "exact", "specialization", "generalization",
    "partial", "restatement", "historical",
)
UNMAPPED_REASONS = (
    "no_dag_counterpart", "not_yet_modelled", "historical_only",
    "external", "definition_only", "not_yet_dispositioned",
)
DISPOSITIONED = (
    "mapped_exact", "mapped_joint", "mapped_alternative",
    "mapped_bundle", "explicitly_unmapped",
)
# Priority order for the mutually exclusive disposition partition.
DISPOSITION_PRIORITY = DISPOSITIONED + (
    "incomplete_target", "stale_only", "candidate_only",
    "rejected_only", "undispositioned",
)


class InputError(Exception):
    """Fatal input problem (exit 2)."""


def read_tsv(path, required_columns):
    """Read a TSV file into a list of dicts with a `_line` key (1-based)."""
    try:
        text = Path(path).read_text(encoding="utf-8")
    except OSError as exc:
        raise InputError(f"cannot read {path}: {exc}") from exc
    lines = [ln for ln in text.splitlines() if ln.strip() != ""]
    if not lines:
        raise InputError(f"{path}: empty file, header row required")
    reader = csv.DictReader(lines, delimiter="\t")
    fieldnames = [f.strip() for f in (reader.fieldnames or [])]
    missing = [c for c in required_columns if c not in fieldnames]
    if missing:
        raise InputError(
            f"{path}: missing required column(s): {', '.join(missing)} "
            f"(found: {', '.join(fieldnames) or 'none'})"
        )
    rows = []
    for i, raw in enumerate(reader, start=2):
        row = {}
        for key, value in raw.items():
            if key is None:
                continue
            row[key.strip()] = (value or "").strip()
        row["_line"] = i
        rows.append(row)
    return rows


def _claim_key(row):
    return (row.get("paper_id", ""), row.get("claim_id", ""))


def _node_key(row):
    return (row.get("dag_version", ""), row.get("node_id", ""))


def _claim_ref(key):
    return {"paper_id": key[0], "claim_id": key[1]}


def _node_ref(key):
    return {"dag_version": key[0], "node_id": key[1]}


def _duplicates(keys):
    """Sorted list of {key..., rows} for keys occurring more than once."""
    counts = Counter(keys)
    return sorted(k for k, n in counts.items() if n > 1), counts


def build_report(ledger_rows, mapping_rows, dag_rows):
    """Pure report builder over parsed TSV rows (lists of dicts)."""
    findings = []

    def finding(code, detail, **extra):
        entry = {"code": code, "detail": detail}
        entry.update(extra)
        findings.append(entry)

    # ---- ledger -----------------------------------------------------------
    ledger_claims = {}          # (paper, claim) -> first row (for revision)
    ledger_rows_by_claim = defaultdict(list)
    for row in ledger_rows:
        key = _claim_key(row)
        if not key[0] or not key[1]:
            finding("ledger_row_missing_identity",
                    "ledger row with empty paper_id or claim_id",
                    line=row.get("_line"))
            continue
        ledger_rows_by_claim[key].append(row)
        ledger_claims.setdefault(key, row)

    # ---- DAG nodes --------------------------------------------------------
    dag_nodes = {}
    dag_rows_by_node = defaultdict(list)
    for row in dag_rows:
        key = _node_key(row)
        if not key[1]:
            finding("dag_row_missing_node_id",
                    "dag_nodes row with empty node_id", line=row.get("_line"))
            continue
        dag_rows_by_node[key].append(row)
        dag_nodes.setdefault(key, row)

    # ---- mapping rows: validate, classify ---------------------------------
    valid_mappings = []
    for idx, row in enumerate(mapping_rows):
        shape = row.get("shape", "")
        status = row.get("review_status", "")
        node_id = row.get("node_id", "")
        problems = []
        if not row.get("paper_id") or not row.get("claim_id"):
            problems.append("empty paper_id or claim_id")
        if shape not in SHAPES:
            problems.append(f"shape {shape!r} not in {list(SHAPES)}")
        if status not in REVIEW_STATUSES:
            problems.append(
                f"review_status {status!r} not in {list(REVIEW_STATUSES)}")
        if shape == "unmapped" and node_id:
            problems.append("shape=unmapped but node_id is set")
        if shape in SHAPES and shape != "unmapped" and not node_id:
            problems.append(f"shape={shape} but node_id is empty")
        fidelity = row.get("fidelity", "")
        if fidelity and fidelity not in FIDELITIES:
            problems.append(f"fidelity {fidelity!r} not in {list(FIDELITIES)}")
        if shape == "exact" and fidelity and fidelity != "exact":
            problems.append("shape=exact but fidelity is not exact")
        reason = row.get("unmapped_reason", "")
        if shape == "unmapped" and not reason:
            problems.append("shape=unmapped but unmapped_reason is empty")
        if reason and reason not in UNMAPPED_REASONS:
            problems.append(
                f"unmapped_reason {reason!r} not in {list(UNMAPPED_REASONS)}")
        expected = None
        raw_expected = row.get("expected_target_count", "")
        if raw_expected:
            try:
                expected = int(raw_expected)
                if expected < 1:
                    raise ValueError
            except ValueError:
                problems.append(
                    f"expected_target_count {raw_expected!r} is not a "
                    "positive integer")
                expected = None
        if problems:
            finding("invalid_mapping_row", "; ".join(problems),
                    line=row.get("_line"),
                    mapping_id=row.get("mapping_id", ""))
            continue
        mapping = dict(row)
        mapping["_expected"] = expected
        mapping["_group"] = (
            row.get("alternative_id", "")
            or row.get("mapping_id", "")
            or f"row-{idx}"
        )
        # Stale: bound revision differs from the ledger's current revision.
        # Checked only when both sides carry a revision (see docstring).
        claim = ledger_claims.get(_claim_key(row))
        bound_rev = row.get("claim_rev_id", "")
        current_rev = claim.get("claim_rev_id", "") if claim else ""
        mapping["_stale"] = bool(
            claim is not None and bound_rev and current_rev
            and bound_rev != current_rev
        )
        mapping["_known_claim"] = claim is not None
        if claim is None:
            finding("mapping_unknown_claim",
                    "mapping references a claim absent from ledger.tsv",
                    line=row.get("_line"),
                    mapping_id=row.get("mapping_id", ""),
                    **_claim_ref(_claim_key(row)))
        if node_id and _node_key(row) not in dag_nodes:
            finding("mapping_unknown_node",
                    "mapping references a node absent from dag_nodes.tsv",
                    line=row.get("_line"),
                    mapping_id=row.get("mapping_id", ""),
                    review_status=status,
                    **_node_ref(_node_key(row)))
        valid_mappings.append(mapping)

    # Mixed shapes inside one alternative group: ambiguous AND/OR semantics.
    group_shapes = defaultdict(set)
    for m in valid_mappings:
        group_shapes[(_claim_key(m), m["_group"])].add(m["shape"])
    for (claim_key, group), shapes in sorted(group_shapes.items()):
        if len(shapes) > 1:
            finding("mixed_shape_group",
                    f"alternative group {group!r} mixes shapes "
                    f"{sorted(shapes)}; each shape evaluated separately",
                    **_claim_ref(claim_key))

    mappings_by_claim = defaultdict(list)
    for m in valid_mappings:
        mappings_by_claim[_claim_key(m)].append(m)

    # ---- per-claim disposition ---------------------------------------------
    def group_complete(shape, group_rows):
        """(complete, present_targets, referenced_targets, expected)."""
        if shape == "unmapped":
            return True, 0, 0, None
        referenced = {_node_key(m) for m in group_rows}
        present = {k for k in referenced if k in dag_nodes}
        expected_values = [m["_expected"] for m in group_rows
                           if m["_expected"] is not None]
        expected = max(expected_values) if expected_values else None
        if shape == "joint":
            # AND: every referenced target present, and the reviewed group
            # size (when declared) reached.
            complete = present == referenced and (
                expected is None or len(present) >= expected)
        else:  # exact / alternative / bundle: any present target carries it
            complete = len(present) >= 1
        return complete, len(present), len(referenced), expected

    dispositions = {}
    incomplete_groups = []
    for claim_key in sorted(ledger_claims):
        rows = mappings_by_claim.get(claim_key, [])
        accepted_current = [m for m in rows
                            if m["review_status"] == "accepted"
                            and not m["_stale"]]
        complete_shapes = set()
        has_incomplete = False
        groups = defaultdict(list)
        for m in accepted_current:
            groups[(m["_group"], m["shape"])].append(m)
        for (group, shape), group_rows in sorted(groups.items()):
            complete, present, referenced, expected = group_complete(
                shape, group_rows)
            if complete:
                complete_shapes.add(shape)
            else:
                has_incomplete = True
                incomplete_groups.append({
                    **_claim_ref(claim_key),
                    "alternative_id": group,
                    "shape": shape,
                    "present_targets": present,
                    "referenced_targets": referenced,
                    "expected_target_count": expected,
                    "missing_nodes": [
                        _node_ref(k) for k in sorted(
                            {_node_key(m) for m in group_rows} - set(dag_nodes))
                    ],
                })
        if "exact" in complete_shapes:
            disposition = "mapped_exact"
        elif "joint" in complete_shapes:
            disposition = "mapped_joint"
        elif "alternative" in complete_shapes:
            disposition = "mapped_alternative"
        elif "bundle" in complete_shapes:
            disposition = "mapped_bundle"
        elif "unmapped" in complete_shapes:
            disposition = "explicitly_unmapped"
        elif has_incomplete:
            disposition = "incomplete_target"
        elif any(m["review_status"] == "accepted" for m in rows):
            disposition = "stale_only"  # accepted exists, all stale
        elif any(m["review_status"] == "candidate" for m in rows):
            disposition = "candidate_only"
        elif any(m["review_status"] == "rejected" for m in rows):
            disposition = "rejected_only"
        else:
            disposition = "undispositioned"
        dispositions[claim_key] = disposition

    disposition_counts = Counter(dispositions.values())
    undispositioned = [
        {**_claim_ref(k), "reason": dispositions[k]}
        for k in sorted(dispositions)
        if dispositions[k] not in DISPOSITIONED
    ]

    # ---- DAG-side antijoin ---------------------------------------------------
    # A node counts as mapped only via an accepted, non-stale mapping from a
    # known claim. Candidate references never count.
    accepted_node_keys = {
        _node_key(m) for m in valid_mappings
        if m["review_status"] == "accepted" and not m["_stale"]
        and m["_known_claim"] and m.get("node_id")
    }
    candidate_node_keys = {
        _node_key(m) for m in valid_mappings
        if m["review_status"] == "candidate" and m.get("node_id")
    }
    nodes_without = sorted(set(dag_nodes) - accepted_node_keys)
    candidate_only_nodes = sorted(
        (candidate_node_keys & set(dag_nodes)) - accepted_node_keys)
    nodes_without_by_kind = Counter(
        dag_nodes[k].get("node_kind", "") or "(unspecified)"
        for k in nodes_without
    )

    # ---- duplicates ----------------------------------------------------------
    def ledger_variant(row):
        if row.get("row_digest"):
            return row["row_digest"]
        return "\x1f".join(row.get(c, "") for c in
                           ("statement", "terms", "status_local",
                            "claim_rev_id", "paper_pointer"))

    dup_ledger = []
    for key in sorted(ledger_rows_by_claim):
        rows = ledger_rows_by_claim[key]
        if len(rows) > 1:
            dup_ledger.append({
                **_claim_ref(key),
                "rows": len(rows),
                "variants": len({ledger_variant(r) for r in rows}),
            })
    papers_by_claim_id = defaultdict(set)
    for paper_id, claim_id in ledger_claims:
        papers_by_claim_id[claim_id].add(paper_id)
    dup_cross_paper = [
        {"claim_id": cid, "papers": sorted(papers)}
        for cid, papers in sorted(papers_by_claim_id.items())
        if len(papers) > 1
    ]
    dup_dag = [
        {**_node_ref(k), "rows": len(dag_rows_by_node[k])}
        for k in sorted(dag_rows_by_node) if len(dag_rows_by_node[k]) > 1
    ]
    mapping_ids = [m["mapping_id"] for m in valid_mappings
                   if m.get("mapping_id")]
    dup_mapping_ids, mapping_id_counts = _duplicates(mapping_ids)
    assertion_keys = [
        (_claim_key(m), _node_key(m), m["review_status"])
        for m in valid_mappings if m.get("node_id")
    ]
    dup_assertions, assertion_counts = _duplicates(assertion_keys)

    # ---- stale witnesses -------------------------------------------------------
    stale_mappings = [
        {
            "mapping_id": m.get("mapping_id", ""),
            **_claim_ref(_claim_key(m)),
            "bound_claim_rev_id": m.get("claim_rev_id", ""),
            "current_claim_rev_id":
                ledger_claims[_claim_key(m)].get("claim_rev_id", ""),
            "shape": m["shape"],
            "review_status": m["review_status"],
        }
        for m in valid_mappings if m["_stale"]
    ]
    stale_mappings.sort(key=lambda s: (s["paper_id"], s["claim_id"],
                                       s["mapping_id"]))

    explicitly_unmapped_by_reason = Counter(
        m["unmapped_reason"] for m in valid_mappings
        if m["review_status"] == "accepted" and not m["_stale"]
        and m["shape"] == "unmapped" and m["_known_claim"]
        and dispositions.get(_claim_key(m)) == "explicitly_unmapped"
    )

    findings.sort(key=lambda f: (f["code"], f.get("line") or 0, f["detail"]))

    return {
        "tool": "check_claims_map.py (dry run; AuthorityEffect: None)",
        "denominators": {
            "ledger_rows": len(ledger_rows),
            "ledger_unique_claims": len(ledger_claims),
            "dag_node_rows": len(dag_rows),
            "dag_unique_nodes": len(dag_nodes),
            "mapping_rows": len(mapping_rows),
            "valid_mapping_rows": len(valid_mappings),
        },
        "mapping_counts": {
            "by_review_status": dict(sorted(Counter(
                m["review_status"] for m in valid_mappings).items())),
            "by_shape": dict(sorted(Counter(
                m["shape"] for m in valid_mappings).items())),
        },
        "disposition_counts": {
            name: disposition_counts.get(name, 0)
            for name in DISPOSITION_PRIORITY
        },
        "dispositioned_claims": sum(
            disposition_counts.get(name, 0) for name in DISPOSITIONED),
        "undispositioned_claims": undispositioned,
        "undispositioned_count": len(undispositioned),
        "candidate_only_claims": [
            _claim_ref(k) for k in sorted(dispositions)
            if dispositions[k] == "candidate_only"
        ],
        "explicitly_unmapped_by_reason":
            dict(sorted(explicitly_unmapped_by_reason.items())),
        "incomplete_groups": incomplete_groups,
        "stale_mappings": stale_mappings,
        "dag_side": {
            "nodes_with_accepted_mapping":
                len(set(dag_nodes) & accepted_node_keys),
            "nodes_without_accepted_mapping": [
                _node_ref(k) for k in nodes_without
            ],
            "nodes_without_accepted_mapping_count": len(nodes_without),
            "nodes_without_by_node_kind":
                dict(sorted(nodes_without_by_kind.items())),
            "candidate_only_nodes": [
                _node_ref(k) for k in candidate_only_nodes
            ],
            "note": "DAG surplus is expected (DESIGN sec. 1.4) and is "
                    "classification, not a defect count.",
        },
        "duplicates": {
            "ledger_claim_ids": dup_ledger,
            "claim_ids_across_papers": dup_cross_paper,
            "dag_node_ids": dup_dag,
            "mapping_ids": [
                {"mapping_id": mid, "rows": mapping_id_counts[mid]}
                for mid in dup_mapping_ids
            ],
            "mapping_assertions": [
                {
                    **_claim_ref(claim_key),
                    **_node_ref(node_key),
                    "review_status": status,
                    "assertions": assertion_counts[(claim_key, node_key,
                                                     status)],
                }
                for claim_key, node_key, status in dup_assertions
            ],
        },
        "integrity_findings": findings,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Dry-run claims_map checker (see module docstring).")
    parser.add_argument("--ledger", default="ledger.tsv",
                        help="ledger TSV (default: ledger.tsv)")
    parser.add_argument("--mapping", default="mapping.tsv",
                        help="mapping TSV (default: mapping.tsv)")
    parser.add_argument("--dag-nodes", default="dag_nodes.tsv",
                        help="DAG nodes TSV (default: dag_nodes.tsv)")
    parser.add_argument("--strict", action="store_true",
                        help="exit 1 if any ledger claim is undispositioned")
    parser.add_argument("--output", default=None,
                        help="write JSON report here instead of stdout")
    parser.add_argument("--indent", type=int, default=2,
                        help="JSON indent (default: 2)")
    args = parser.parse_args(argv)

    try:
        ledger_rows = read_tsv(args.ledger, ["paper_id", "claim_id"])
        mapping_rows = read_tsv(
            args.mapping,
            ["paper_id", "claim_id", "shape", "review_status"])
        dag_rows = read_tsv(args.dag_nodes, ["node_id"])
    except InputError as exc:
        print(json.dumps({"error": str(exc)}), file=sys.stderr)
        return 2

    report = build_report(ledger_rows, mapping_rows, dag_rows)
    text = json.dumps(report, indent=args.indent, sort_keys=False) + "\n"
    if args.output:
        Path(args.output).write_text(text, encoding="utf-8")
    else:
        sys.stdout.write(text)
    if args.strict and report["undispositioned_count"] > 0:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
