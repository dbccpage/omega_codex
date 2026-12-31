#!/usr/bin/env python3
"""SQL/Python parity tests for the ONE completeness predicate.

Extracts the PARITY-marked views from claims_map.sql verbatim and
executes them in SQLite (portable subset) over fixtures identical in
intent to the Python checker fixtures. Every fixture carries an
explicit expected complete-registration set asserted against BOTH
implementations independently (agreement alone could be joint error),
plus dispositioned/mapped agreement. Round-2 adversarial fixtures:
empty unmapped group, reasonless unmapped carrier, conflicting
current revisions in both row orders, alternative over-cardinality,
blank reviewer, composite-identity collision pair (a/b,c)/(a,b/c)
which MUST complete as two distinct targets.

Fences: SQLite execution of the predicate views does NOT establish
PostgreSQL execution of claims_map.sql triggers/constraints (no local
PostgreSQL; Jeremy's DB not written). Full-file PostgreSQL syntax is
parse-checked separately with pglast when available (see
REPAIR_RECEIPT.md). One construction difference: in SQL the FK to
dag_node makes a joint target absent from the DAG unrepresentable as a
target row, so the incomplete-joint fixture omits that row (present <
expected); in Python the row references an absent node. Both must yield
incomplete, claim undispositioned, present target unmapped.
"""

import importlib.util
import sqlite3
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location(
    "check_claims_map", HERE / "check_claims_map.py")
checker = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(checker)


def parity_views_sql():
    text = (HERE / "claims_map.sql").read_text(encoding="utf-8")
    start = text.index("CREATE VIEW current_ledger_entry")
    end = text.index("-- PARITY-END")
    return text[start:end]


def sql_side(ledger, groups, targets):
    """ledger: [(claim, rev)]; groups: [(claim, alt, shape, rev,
    expected, status)]; targets: [(claim, alt, node-or-None)]."""
    db = sqlite3.connect(":memory:")
    db.executescript("""
      CREATE TABLE ledger_entry (paper_id TEXT, claim_id TEXT,
        source_document_id TEXT, ledger_commit TEXT, claim_rev_id TEXT);
      CREATE TABLE ledger_projection (paper_id TEXT,
        source_document_id TEXT, ledger_commit TEXT, is_current INTEGER);
      CREATE TABLE mapping_alternative (paper_id TEXT, claim_id TEXT,
        alternative_id TEXT, shape TEXT, claim_rev_id TEXT,
        expected_target_count INTEGER, review_status TEXT,
        reviewer TEXT);
      CREATE TABLE claim_dag_mapping (mapping_id TEXT, paper_id TEXT,
        claim_id TEXT, alternative_id TEXT, dag_version TEXT,
        node_id TEXT, unmapped_reason TEXT);
      INSERT INTO ledger_projection VALUES ('ANA-000','doc-ledger','c1',1);
    """)
    for claim, rev in ledger:
        db.execute("INSERT INTO ledger_entry VALUES "
                   "('ANA-000',?,'doc-ledger','c1',?)", (claim, rev))
    group_shape = {}
    for g in groups:
        claim, alt, shape, rev, expected, status = g[:6]
        reviewer = g[6] if len(g) > 6 else (
            "r" if status == "accepted" else None)
        group_shape[(claim, alt)] = shape
        db.execute("INSERT INTO mapping_alternative VALUES "
                   "('ANA-000',?,?,?,?,?,?,?)",
                   (claim, alt, shape, rev, expected, status, reviewer))
    for i, t in enumerate(targets):
        claim, alt, node = t[:3]
        version, node_id = node if isinstance(node, tuple) else (
            "v2" if node else None, node)
        reason = t[3] if len(t) > 3 else (
            "external" if group_shape.get((claim, alt)) == "unmapped"
            else None)
        db.execute("INSERT INTO claim_dag_mapping VALUES "
                   "(?,'ANA-000',?,?,?,?,?)",
                   (f"m{i}", claim, alt, version, node_id, reason))
    db.executescript(parity_views_sql())
    complete = {(r[0], r[1]) for r in db.execute(
        "SELECT claim_id, alternative_id FROM complete_registration")}
    dispositioned = {r[0] for r in db.execute(
        "SELECT DISTINCT claim_id FROM dispositioned_claim")}
    mapped = {(r[0], r[1]) for r in db.execute(
        "SELECT dag_version, node_id FROM mapped_node")}
    db.close()
    return complete, dispositioned, mapped


def python_side(ledger, groups, targets, dag_nodes):
    ledger_rows = [{"paper_id": "ANA-000", "claim_id": c,
                    "claim_rev_id": r, "_line": i + 2}
                   for i, (c, r) in enumerate(ledger)]
    group_by_key = {}
    for g in groups:
        c, a, shape, rev, exp, status = g[:6]
        reviewer = g[6] if len(g) > 6 else (
            "r" if status == "accepted" else "")
        group_by_key[(c, a)] = (shape, rev, exp, status, reviewer)
    mapping_rows = []
    for i, t in enumerate(targets):
        claim, alt, node = t[:3]
        shape, rev, exp, status, reviewer = group_by_key[(claim, alt)]
        version, node_id = node if isinstance(node, tuple) else (
            "v2" if node else "", node or "")
        reason = t[3] if len(t) > 3 else (
            "external" if shape == "unmapped" else "")
        mapping_rows.append({
            "mapping_id": f"m{i}", "paper_id": "ANA-000",
            "claim_id": claim, "claim_rev_id": rev,
            "alternative_id": alt, "shape": shape,
            "dag_version": version, "node_id": node_id,
            "fidelity": ("exact" if shape == "exact" else "partial")
                        if node_id else "",
            "unmapped_reason": reason or "",
            "expected_target_count": str(exp), "review_status": status,
            "reviewer": reviewer,
            "_line": i + 2})
    dag_rows = []
    for i, n in enumerate(dag_nodes):
        version, node_id = n if isinstance(n, tuple) else ("v2", n)
        dag_rows.append({"dag_version": version, "node_id": node_id,
                         "_line": i + 2})
    report = checker.build_report(ledger_rows, mapping_rows, dag_rows)
    complete = {(r["claim_id"], r["alternative_id"])
                for r in report["complete_registrations"]}
    dispositioned = {c for c, _ in ledger} - {
        u["claim_id"] for u in report["undispositioned_claims"]}
    all_nodes = {(r["dag_version"], r["node_id"]) for r in dag_rows}
    mapped = all_nodes - {
        (n["dag_version"], n["node_id"])
        for n in report["dag_side"]["nodes_without_accepted_mapping"]}
    return complete, dispositioned, mapped


# (name, ledger, groups, targets_sql, targets_python, dag_nodes,
#  expected_complete) -- expected asserted against BOTH sides.
FIXTURES = [
    ("exact complete",
     [("C1", "r1")],
     [("C1", "g1", "exact", "r1", 1, "accepted")],
     [("C1", "g1", "N1")], [("C1", "g1", "N1")], ["N1", "N2"],
     {("C1", "g1")}),
    ("incomplete joint: claim and present target unmapped",
     [("C1", "r1")],
     [("C1", "g1", "joint", "r1", 2, "accepted")],
     [("C1", "g1", "N1")],
     [("C1", "g1", "N1"), ("C1", "g1", "N2")], ["N1"],
     set()),
    ("complete joint",
     [("C1", "r1")],
     [("C1", "g1", "joint", "r1", 2, "accepted")],
     [("C1", "g1", "N1"), ("C1", "g1", "N2")],
     [("C1", "g1", "N1"), ("C1", "g1", "N2")], ["N1", "N2"],
     {("C1", "g1")}),
    ("stale revision",
     [("C1", "r2")],
     [("C1", "g1", "exact", "r1", 1, "accepted")],
     [("C1", "g1", "N1")], [("C1", "g1", "N1")], ["N1"],
     set()),
    ("candidate never completes",
     [("C1", "r1")],
     [("C1", "g1", "alternative", "r1", 1, "candidate")],
     [("C1", "g1", "N1")], [("C1", "g1", "N1")], ["N1"],
     set()),
    ("alternative one present",
     [("C1", "r1")],
     [("C1", "g1", "alternative", "r1", 2, "accepted")],
     [("C1", "g1", "N1")],
     [("C1", "g1", "N1"), ("C1", "g1", "N2")], ["N1"],
     {("C1", "g1")}),
    ("explicit unmapped",
     [("C1", "r1")],
     [("C1", "g1", "unmapped", "r1", 0, "accepted")],
     [("C1", "g1", None)], [("C1", "g1", None)], ["N1"],
     {("C1", "g1")}),
    ("mixed corpus",
     [("C1", "r1"), ("C2", "r1"), ("C3", "r1")],
     [("C1", "g1", "joint", "r1", 2, "accepted"),
      ("C2", "g2", "exact", "r1", 1, "accepted"),
      ("C3", "g3", "alternative", "r1", 1, "candidate")],
     [("C1", "g1", "N1"), ("C2", "g2", "N2"), ("C3", "g3", "N3")],
     [("C1", "g1", "N1"), ("C1", "g1", "N9"),
      ("C2", "g2", "N2"), ("C3", "g3", "N3")],
     ["N1", "N2", "N3"],
     {("C2", "g2")}),
    # --- round-2 adversarial fixtures: expected EMPTY unless noted ---
    ("empty unmapped group never completes",
     [("C1", "r1")],
     [("C1", "g1", "unmapped", "r1", 0, "accepted")],
     [], [], ["N1"],
     set()),
    ("unmapped carrier without reason never completes",
     [("C1", "r1")],
     [("C1", "g1", "unmapped", "r1", 0, "accepted")],
     [("C1", "g1", None, None)], [("C1", "g1", None, "")], ["N1"],
     set()),
    ("conflicting current revisions block (bound first)",
     [("C1", "r1"), ("C1", "r2")],
     [("C1", "g1", "exact", "r1", 1, "accepted")],
     [("C1", "g1", "N1")], [("C1", "g1", "N1")], ["N1"],
     set()),
    ("conflicting current revisions block (bound second)",
     [("C1", "r2"), ("C1", "r1")],
     [("C1", "g1", "exact", "r1", 1, "accepted")],
     [("C1", "g1", "N1")], [("C1", "g1", "N1")], ["N1"],
     set()),
    ("alternative over expected cardinality",
     [("C1", "r1")],
     [("C1", "g1", "alternative", "r1", 1, "accepted")],
     [("C1", "g1", "N1"), ("C1", "g1", "N2")],
     [("C1", "g1", "N1"), ("C1", "g1", "N2")], ["N1", "N2"],
     set()),
    ("blank reviewer never completes",
     [("C1", "r1")],
     [("C1", "g1", "exact", "r1", 1, "accepted", "   ")],
     [("C1", "g1", "N1")], [("C1", "g1", "N1")], ["N1"],
     set()),
    ("composite identity collision pair completes as two targets",
     [("C1", "r1")],
     [("C1", "g1", "joint", "r1", 2, "accepted")],
     [("C1", "g1", ("a/b", "c")), ("C1", "g1", ("a", "b/c"))],
     [("C1", "g1", ("a/b", "c")), ("C1", "g1", ("a", "b/c"))],
     [("a/b", "c"), ("a", "b/c")],
     {("C1", "g1")}),
]


class TestSqlPythonParity(unittest.TestCase):
    def test_fixtures_agree(self):
        for name, ledger, groups, t_sql, t_py, dag, expected in FIXTURES:
            with self.subTest(fixture=name):
                sql = sql_side(ledger, groups, t_sql)
                py = python_side(ledger, groups, t_py, dag)
                # Explicit expected result against each implementation,
                # not merely agreement between them.
                self.assertEqual(sql[0], expected, f"SQL {name}")
                self.assertEqual(py[0], expected, f"Python {name}")
                self.assertEqual(sql, py, name)

    def test_composite_fk_and_reviewer_check_present(self):
        # Static schema assertions (PostgreSQL execution BLOCKED: no
        # local PostgreSQL). Cross-paper provenance must be
        # unrepresentable: both document references are composite FKs
        # and no bare document_id reference remains.
        text = (HERE / "claims_map.sql").read_text(encoding="utf-8")
        self.assertEqual(
            text.count("REFERENCES paper_document (paper_id, document_id)"),
            2)
        self.assertNotIn("REFERENCES paper_document (document_id)", text)
        self.assertIn("UNIQUE (paper_id, document_id)", text)
        self.assertIn("btrim(reviewer) <> ''", text)
        self.assertNotIn("dag_version || '/' ||", text)
        self.assertNotIn("|| '/'", text)


if __name__ == "__main__":
    unittest.main()
