#!/usr/bin/env python3
"""Tests for check_claims_map.py. Synthetic fixtures only; no real ledger,
DAG, or database data. Run: python3 -m unittest test_check_claims_map -v
(from this directory) or python3 test_check_claims_map.py (from anywhere).
"""

import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location(
    "check_claims_map", HERE / "check_claims_map.py")
checker = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(checker)

LEDGER_HEADER = ["paper_id", "claim_id", "claim_rev_id", "status_local",
                 "paper_pointer", "row_digest"]
MAPPING_HEADER = ["mapping_id", "paper_id", "claim_id", "claim_rev_id",
                  "alternative_id", "shape", "dag_version", "node_id",
                  "fidelity", "unmapped_reason", "expected_target_count",
                  "review_status", "reviewer"]
DAG_HEADER = ["dag_version", "node_id", "locator", "node_kind"]


def tsv(header, rows):
    lines = ["\t".join(header)]
    for row in rows:
        lines.append("\t".join(str(row.get(col, "")) for col in header))
    return "\n".join(lines) + "\n"


def ledger_row(claim, rev="r1", paper="ANA-000", digest=None):
    return {"paper_id": paper, "claim_id": claim, "claim_rev_id": rev,
            "status_local": "OPEN", "paper_pointer": "sec-1",
            "row_digest": digest or f"digest-{paper}-{claim}-{rev}"}


def mapping_row(mid, claim, shape, node="", status="accepted", rev="r1",
                group=None, fidelity="exact", reason="", expected="",
                paper="ANA-000", dag_version="v2"):
    return {"mapping_id": mid, "paper_id": paper, "claim_id": claim,
            "claim_rev_id": rev, "alternative_id": group or mid,
            "shape": shape, "dag_version": dag_version if node else "",
            "node_id": node, "fidelity": fidelity if node else "",
            "unmapped_reason": reason,
            "expected_target_count": expected or {
                "exact": "1", "bundle": "1", "unmapped": "0"}.get(shape, "1"),
            "review_status": status,
            "reviewer": "reviewer-1" if status == "accepted" else ""}


def dag_row(node, kind="derivation", version="v2"):
    return {"dag_version": version, "node_id": node,
            "locator": f"dag/v2/nodes/{node}.json", "node_kind": kind}


class CheckerTestCase(unittest.TestCase):
    def report(self, ledger, mapping, dag):
        with tempfile.TemporaryDirectory() as tmp:
            paths = {}
            for name, header, rows in (
                    ("ledger", LEDGER_HEADER, ledger),
                    ("mapping", MAPPING_HEADER, mapping),
                    ("dag", DAG_HEADER, dag)):
                path = Path(tmp) / f"{name}.tsv"
                path.write_text(tsv(header, rows), encoding="utf-8")
                paths[name] = path
            return checker.build_report(
                checker.read_tsv(paths["ledger"], ["paper_id", "claim_id"]),
                checker.read_tsv(paths["mapping"],
                                 ["paper_id", "claim_id", "shape",
                                  "review_status"]),
                checker.read_tsv(paths["dag"], ["node_id"]),
            )

    def run_cli(self, ledger, mapping, dag, *extra_args):
        with tempfile.TemporaryDirectory() as tmp:
            paths = {}
            for name, header, rows in (
                    ("ledger", LEDGER_HEADER, ledger),
                    ("mapping", MAPPING_HEADER, mapping),
                    ("dag_nodes", DAG_HEADER, dag)):
                path = Path(tmp) / f"{name}.tsv"
                path.write_text(tsv(header, rows), encoding="utf-8")
                paths[name] = str(path)
            proc = subprocess.run(
                [sys.executable, str(HERE / "check_claims_map.py"),
                 "--ledger", paths["ledger"], "--mapping", paths["mapping"],
                 "--dag-nodes", paths["dag_nodes"], *extra_args],
                capture_output=True, text=True)
            return proc


class TestDispositions(CheckerTestCase):
    def test_exact_mapping_dispositions_claim_and_node(self):
        report = self.report(
            [ledger_row("ONE-01")],
            [mapping_row("m1", "ONE-01", "exact", node="N1")],
            [dag_row("N1"), dag_row("N2")],
        )
        self.assertEqual(report["disposition_counts"]["mapped_exact"], 1)
        self.assertEqual(report["undispositioned_count"], 0)
        self.assertEqual(
            report["dag_side"]["nodes_without_accepted_mapping"],
            [{"dag_version": "v2", "node_id": "N2"}])

    def test_joint_requires_all_targets_present(self):
        ledger = [ledger_row("DA-04")]
        mapping = [
            mapping_row("m1", "DA-04", "joint", node="N1", group="g1",
                        fidelity="partial", expected="2"),
            mapping_row("m2", "DA-04", "joint", node="N2", group="g1",
                        fidelity="partial", expected="2"),
        ]
        complete = self.report(ledger, mapping, [dag_row("N1"), dag_row("N2")])
        self.assertEqual(complete["disposition_counts"]["mapped_joint"], 1)
        self.assertEqual(complete["undispositioned_count"], 0)

        # One joint target absent from the DAG export: not mapped.
        incomplete = self.report(ledger, mapping, [dag_row("N1")])
        self.assertEqual(
            incomplete["disposition_counts"]["incomplete_target"], 1)
        self.assertEqual(incomplete["undispositioned_count"], 1)
        self.assertEqual(
            incomplete["incomplete_groups"][0]["missing_nodes"],
            [{"dag_version": "v2", "node_id": "N2"}])
        codes = {f["code"] for f in incomplete["integrity_findings"]}
        self.assertIn("mapping_unknown_node", codes)

    def test_joint_below_expected_count_is_incomplete(self):
        # All referenced targets present, but the reviewed group size is 3
        # and only 2 rows were supplied: still incomplete (AND semantics).
        report = self.report(
            [ledger_row("DA-04")],
            [mapping_row("m1", "DA-04", "joint", node="N1", group="g1",
                         fidelity="partial", expected="3"),
             mapping_row("m2", "DA-04", "joint", node="N2", group="g1",
                         fidelity="partial", expected="3")],
            [dag_row("N1"), dag_row("N2")],
        )
        self.assertEqual(report["disposition_counts"]["incomplete_target"], 1)
        self.assertEqual(
            report["incomplete_groups"][0]["expected_target_count"], 3)

    def test_alternative_requires_only_one_target(self):
        ledger = [ledger_row("ONE-02")]
        mapping = [
            mapping_row("m1", "ONE-02", "alternative", node="N1", group="g1", expected="2"),
            mapping_row("m2", "ONE-02", "alternative", node="N2", group="g1", expected="2"),
        ]
        # OR semantics: one present target carries the claim.
        report = self.report(ledger, mapping, [dag_row("N2")])
        self.assertEqual(
            report["disposition_counts"]["mapped_alternative"], 1)
        self.assertEqual(report["undispositioned_count"], 0)
        # Neither present: incomplete.
        report = self.report(ledger, mapping, [dag_row("N9")])
        self.assertEqual(report["disposition_counts"]["incomplete_target"], 1)

    def test_explicit_unmapped_is_a_disposition(self):
        report = self.report(
            [ledger_row("ONE-EXT-LATER")],
            [mapping_row("m1", "ONE-EXT-LATER", "unmapped",
                         reason="external")],
            [dag_row("N1")],
        )
        self.assertEqual(
            report["disposition_counts"]["explicitly_unmapped"], 1)
        self.assertEqual(report["undispositioned_count"], 0)
        self.assertEqual(report["explicitly_unmapped_by_reason"],
                         {"external": 1})
        # The DAG node is still unmapped from the DAG side; that direction
        # is classification, not a defect.
        self.assertEqual(
            report["dag_side"]["nodes_without_accepted_mapping_count"], 1)

    def test_candidate_mapping_does_not_disposition(self):
        # Candidate-not-accepted: never pooled with mapped, either direction.
        report = self.report(
            [ledger_row("TS-01")],
            [mapping_row("m1", "TS-01", "exact", node="N1",
                         status="candidate")],
            [dag_row("N1")],
        )
        self.assertEqual(report["disposition_counts"]["mapped_exact"], 0)
        self.assertEqual(report["disposition_counts"]["candidate_only"], 1)
        self.assertEqual(report["undispositioned_count"], 1)
        self.assertEqual(report["candidate_only_claims"],
                         [{"paper_id": "ANA-000", "claim_id": "TS-01"}])
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 0)
        self.assertEqual(report["dag_side"]["candidate_only_nodes"],
                         [{"dag_version": "v2", "node_id": "N1"}])

    def test_candidate_unmapped_does_not_disposition(self):
        report = self.report(
            [ledger_row("ONE-03")],
            [mapping_row("m1", "ONE-03", "unmapped", status="candidate",
                         reason="not_yet_modelled")],
            [],
        )
        self.assertEqual(
            report["disposition_counts"]["explicitly_unmapped"], 0)
        self.assertEqual(report["disposition_counts"]["candidate_only"], 1)

    def test_no_mapping_row_is_undispositioned_not_unmapped(self):
        report = self.report([ledger_row("ONE-04")], [], [dag_row("N1")])
        self.assertEqual(report["disposition_counts"]["undispositioned"], 1)
        self.assertEqual(
            report["disposition_counts"]["explicitly_unmapped"], 0)
        self.assertEqual(report["undispositioned_claims"],
                         [{"paper_id": "ANA-000", "claim_id": "ONE-04",
                           "reason": "undispositioned"}])

    def test_bundle_many_claims_one_node(self):
        report = self.report(
            [ledger_row("ANA001-FR-01"), ledger_row("ANA001-FRM-01")],
            [mapping_row("m1", "ANA001-FR-01", "bundle", node="N1",
                         fidelity="partial"),
             mapping_row("m2", "ANA001-FRM-01", "bundle", node="N1",
                         fidelity="partial")],
            [dag_row("N1")],
        )
        self.assertEqual(report["disposition_counts"]["mapped_bundle"], 2)
        self.assertEqual(report["disposition_counts"]["mapped_exact"], 0)
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 1)

    def test_stale_accepted_mapping_does_not_disposition(self):
        report = self.report(
            [ledger_row("ONE-05", rev="r2")],
            [mapping_row("m1", "ONE-05", "exact", node="N1", rev="r1")],
            [dag_row("N1")],
        )
        self.assertEqual(report["disposition_counts"]["stale_only"], 1)
        self.assertEqual(report["undispositioned_count"], 1)
        self.assertEqual(len(report["stale_mappings"]), 1)
        self.assertEqual(report["stale_mappings"][0]["bound_claim_rev_id"],
                         "r1")
        self.assertEqual(report["stale_mappings"][0]["current_claim_rev_id"],
                         "r2")
        # Node referenced only by a stale mapping: not counted as mapped.
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 0)

    def test_rejected_only_is_undispositioned(self):
        report = self.report(
            [ledger_row("ONE-06")],
            [mapping_row("m1", "ONE-06", "exact", node="N1",
                         status="rejected")],
            [dag_row("N1")],
        )
        self.assertEqual(report["disposition_counts"]["rejected_only"], 1)
        self.assertEqual(report["undispositioned_count"], 1)


class TestDuplicatesAndIntegrity(CheckerTestCase):
    def test_duplicate_ledger_ids_with_variants(self):
        report = self.report(
            [ledger_row("ONE-01", digest="d1"),
             ledger_row("ONE-01", digest="d2"),
             ledger_row("ONE-02", digest="d3"),
             ledger_row("ONE-02", digest="d3")],
            [],
            [],
        )
        self.assertEqual(report["denominators"]["ledger_rows"], 4)
        self.assertEqual(report["denominators"]["ledger_unique_claims"], 2)
        dups = {d["claim_id"]: d
                for d in report["duplicates"]["ledger_claim_ids"]}
        self.assertEqual(dups["ONE-01"], {"paper_id": "ANA-000",
                                          "claim_id": "ONE-01",
                                          "rows": 2, "variants": 2})
        self.assertEqual(dups["ONE-02"]["variants"], 1)

    def test_same_claim_id_across_papers_is_not_a_duplicate_claim(self):
        # Uniqueness scope is (paper, claim): TS-01 in two papers is two
        # claims until a reviewed alias says otherwise.
        report = self.report(
            [ledger_row("TS-01", paper="ANA-000"),
             ledger_row("TS-01", paper="ANA-300")],
            [mapping_row("m1", "TS-01", "exact", node="N1", paper="ANA-000")],
            [dag_row("N1")],
        )
        self.assertEqual(report["denominators"]["ledger_unique_claims"], 2)
        self.assertEqual(report["disposition_counts"]["mapped_exact"], 1)
        self.assertEqual(report["disposition_counts"]["undispositioned"], 1)
        self.assertEqual(
            report["duplicates"]["claim_ids_across_papers"],
            [{"claim_id": "TS-01", "papers": ["ANA-000", "ANA-300"]}])

    def test_duplicate_dag_nodes_and_mapping_ids(self):
        report = self.report(
            [ledger_row("ONE-01")],
            [mapping_row("m1", "ONE-01", "exact", node="N1"),
             mapping_row("m1", "ONE-01", "exact", node="N1", group="g2")],
            [dag_row("N1"), dag_row("N1")],
        )
        self.assertEqual(report["denominators"]["dag_node_rows"], 2)
        self.assertEqual(report["denominators"]["dag_unique_nodes"], 1)
        self.assertEqual(report["duplicates"]["dag_node_ids"],
                         [{"dag_version": "v2", "node_id": "N1", "rows": 2}])
        self.assertEqual(report["duplicates"]["mapping_ids"],
                         [{"mapping_id": "m1", "rows": 2}])
        self.assertEqual(len(report["duplicates"]["mapping_assertions"]), 1)

    def test_invalid_mapping_rows_are_findings_not_dispositions(self):
        bad_shape = mapping_row("m1", "ONE-01", "exact", node="N1")
        bad_shape["shape"] = "similar"
        unmapped_with_node = mapping_row(
            "m2", "ONE-01", "unmapped", node="N1", reason="external")
        unmapped_no_reason = mapping_row("m3", "ONE-01", "unmapped")
        report = self.report(
            [ledger_row("ONE-01")],
            [bad_shape, unmapped_with_node, unmapped_no_reason],
            [dag_row("N1")],
        )
        self.assertEqual(report["denominators"]["valid_mapping_rows"], 0)
        self.assertEqual(report["disposition_counts"]["undispositioned"], 1)
        codes = [f["code"] for f in report["integrity_findings"]]
        self.assertEqual(codes.count("invalid_mapping_row"), 3)

    def test_mapping_to_unknown_claim_is_a_finding(self):
        report = self.report(
            [ledger_row("ONE-01")],
            [mapping_row("m1", "ONE-99", "exact", node="N1")],
            [dag_row("N1")],
        )
        codes = {f["code"] for f in report["integrity_findings"]}
        self.assertIn("mapping_unknown_claim", codes)
        # An accepted mapping from an unknown claim does not map the node.
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 0)


class TestReportShape(CheckerTestCase):
    def test_disposition_partition_sums_to_denominator(self):
        report = self.report(
            [ledger_row("A-01"), ledger_row("A-02"), ledger_row("A-03"),
             ledger_row("A-04"), ledger_row("A-05"), ledger_row("A-06")],
            [mapping_row("m1", "A-01", "exact", node="N1"),
             mapping_row("m2", "A-02", "unmapped", reason="historical_only"),
             mapping_row("m3", "A-03", "exact", node="N2",
                         status="candidate"),
             mapping_row("m4", "A-04", "joint", node="N3", group="g4",
                         fidelity="partial", expected="2")],
            [dag_row("N1"), dag_row("N2"), dag_row("N3"), dag_row("N4")],
        )
        total = sum(report["disposition_counts"].values())
        self.assertEqual(total,
                         report["denominators"]["ledger_unique_claims"])
        self.assertEqual(report["dispositioned_claims"], 2)
        self.assertEqual(report["undispositioned_count"], 4)
        dag = report["dag_side"]
        self.assertEqual(
            dag["nodes_with_accepted_mapping"]
            + dag["nodes_without_accepted_mapping_count"],
            report["denominators"]["dag_unique_nodes"])


class TestCli(CheckerTestCase):
    def test_strict_exits_nonzero_on_undispositioned(self):
        proc = self.run_cli([ledger_row("ONE-01")], [], [dag_row("N1")],
                            "--strict")
        self.assertEqual(proc.returncode, 1)
        report = json.loads(proc.stdout)
        self.assertEqual(report["undispositioned_count"], 1)

    def test_strict_exits_zero_when_all_dispositioned(self):
        proc = self.run_cli(
            [ledger_row("ONE-01"), ledger_row("ONE-02")],
            [mapping_row("m1", "ONE-01", "exact", node="N1"),
             mapping_row("m2", "ONE-02", "unmapped",
                         reason="definition_only")],
            [dag_row("N1"), dag_row("N2")],  # DAG surplus must not fail
            "--strict")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(json.loads(proc.stdout)["undispositioned_count"], 0)

    def test_non_strict_exits_zero_despite_undispositioned(self):
        proc = self.run_cli([ledger_row("ONE-01")], [], [])
        self.assertEqual(proc.returncode, 0)
        self.assertEqual(json.loads(proc.stdout)["undispositioned_count"], 1)

    def test_candidate_only_fails_strict(self):
        proc = self.run_cli(
            [ledger_row("ONE-01")],
            [mapping_row("m1", "ONE-01", "exact", node="N1",
                         status="candidate")],
            [dag_row("N1")],
            "--strict")
        self.assertEqual(proc.returncode, 1)

    def test_missing_required_column_exits_2(self):
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp) / "ledger.tsv"
            ledger.write_text("claim_id\nONE-01\n", encoding="utf-8")
            mapping = Path(tmp) / "mapping.tsv"
            mapping.write_text(tsv(MAPPING_HEADER, []), encoding="utf-8")
            dag = Path(tmp) / "dag_nodes.tsv"
            dag.write_text(tsv(DAG_HEADER, []), encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, str(HERE / "check_claims_map.py"),
                 "--ledger", str(ledger), "--mapping", str(mapping),
                 "--dag-nodes", str(dag)],
                capture_output=True, text=True)
        self.assertEqual(proc.returncode, 2)
        self.assertIn("paper_id", proc.stderr)

    def test_missing_file_exits_2(self):
        proc = subprocess.run(
            [sys.executable, str(HERE / "check_claims_map.py"),
             "--ledger", "/nonexistent/ledger.tsv",
             "--mapping", "/nonexistent/mapping.tsv",
             "--dag-nodes", "/nonexistent/dag_nodes.tsv"],
            capture_output=True, text=True)
        self.assertEqual(proc.returncode, 2)




class TestPr1592Repairs(CheckerTestCase):
    """Adversarial fixtures for the PR #1592 review findings."""

    def test_missing_bound_revision_fails_acceptance(self):
        # P0: flipping review_status to accepted on a rev-less row must
        # not disposition the claim or map the node.
        report = self.report(
            [ledger_row("TFQM-01", rev="f22e008146df7e74")],
            [mapping_row("m1", "TFQM-01", "exact", node="N1", rev="")],
            [dag_row("N1")],
        )
        self.assertEqual(report["disposition_counts"]["mapped_exact"], 0)
        self.assertEqual(report["disposition_counts"]["rev_unbound_only"], 1)
        self.assertEqual(report["undispositioned_count"], 1)
        self.assertEqual(report["complete_registration_count"], 0)
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 0)
        codes = {f["code"] for f in report["integrity_findings"]}
        self.assertIn("missing_claim_rev_id", codes)
        self.assertEqual(len(report["unbound_mappings"]), 1)

    def test_missing_ledger_revision_fails_acceptance(self):
        report = self.report(
            [ledger_row("TFQM-01", rev="")],
            [mapping_row("m1", "TFQM-01", "exact", node="N1", rev="r1")],
            [dag_row("N1")],
        )
        self.assertEqual(report["disposition_counts"]["rev_unbound_only"], 1)
        self.assertEqual(report["complete_registration_count"], 0)
        codes = {f["code"] for f in report["integrity_findings"]}
        self.assertIn("ledger_missing_claim_rev_id", codes)

    def test_candidate_missing_revision_is_finding_not_silent(self):
        report = self.report(
            [ledger_row("TFQM-01")],
            [mapping_row("m1", "TFQM-01", "alternative", node="N1",
                         status="candidate", rev="", expected="1")],
            [dag_row("N1")],
        )
        self.assertEqual(report["disposition_counts"]["candidate_only"], 1)
        codes = {f["code"] for f in report["integrity_findings"]}
        self.assertIn("missing_claim_rev_id", codes)

    def test_incomplete_joint_maps_neither_claim_nor_present_target(self):
        # P1 findings 2+3: one of two joint targets present.
        report = self.report(
            [ledger_row("DA-04")],
            [mapping_row("m1", "DA-04", "joint", node="N1", group="g1",
                         fidelity="partial", expected="2"),
             mapping_row("m2", "DA-04", "joint", node="N2", group="g1",
                         fidelity="partial", expected="2")],
            [dag_row("N1")],
        )
        self.assertEqual(
            report["disposition_counts"]["incomplete_target"], 1)
        self.assertEqual(report["complete_registration_count"], 0)
        # Present target N1 is NOT mapped on the DAG side.
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 0)
        self.assertEqual(
            report["dag_side"]["nodes_without_accepted_mapping"],
            [{"dag_version": "v2", "node_id": "N1"}])

    def test_joint_extra_target_beyond_expected_is_inconsistent(self):
        report = self.report(
            [ledger_row("DA-04")],
            [mapping_row("m1", "DA-04", "joint", node="N1", group="g1",
                         fidelity="partial", expected="1"),
             mapping_row("m2", "DA-04", "joint", node="N2", group="g1",
                         fidelity="partial", expected="1")],
            [dag_row("N1"), dag_row("N2")],
        )
        self.assertEqual(
            report["disposition_counts"]["inconsistent_group_only"], 1)
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 0)

    def test_mixed_shape_group_rejected(self):
        report = self.report(
            [ledger_row("ONE-01")],
            [mapping_row("m1", "ONE-01", "joint", node="N1", group="g1",
                         fidelity="partial", expected="2"),
             mapping_row("m2", "ONE-01", "alternative", node="N2",
                         group="g1", fidelity="partial", expected="2")],
            [dag_row("N1"), dag_row("N2")],
        )
        self.assertEqual(
            report["disposition_counts"]["inconsistent_group_only"], 1)
        self.assertEqual(report["complete_registration_count"], 0)
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 0)
        codes = {f["code"] for f in report["integrity_findings"]}
        self.assertIn("inconsistent_alternative_group", codes)

    def test_mixed_review_status_group_rejected(self):
        report = self.report(
            [ledger_row("ONE-01")],
            [mapping_row("m1", "ONE-01", "joint", node="N1", group="g1",
                         fidelity="partial", expected="2"),
             mapping_row("m2", "ONE-01", "joint", node="N2", group="g1",
                         fidelity="partial", expected="2",
                         status="candidate")],
            [dag_row("N1"), dag_row("N2")],
        )
        self.assertEqual(report["complete_registration_count"], 0)
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 0)
        self.assertEqual(report["undispositioned_count"], 1)

    def test_mixed_expected_count_group_rejected(self):
        report = self.report(
            [ledger_row("ONE-01")],
            [mapping_row("m1", "ONE-01", "joint", node="N1", group="g1",
                         fidelity="partial", expected="2"),
             mapping_row("m2", "ONE-01", "joint", node="N2", group="g1",
                         fidelity="partial", expected="3")],
            [dag_row("N1"), dag_row("N2")],
        )
        self.assertEqual(
            report["disposition_counts"]["inconsistent_group_only"], 1)

    def test_mixed_bound_revision_group_rejected(self):
        report = self.report(
            [ledger_row("ONE-01", rev="r1")],
            [mapping_row("m1", "ONE-01", "joint", node="N1", group="g1",
                         fidelity="partial", expected="2", rev="r1"),
             mapping_row("m2", "ONE-01", "joint", node="N2", group="g1",
                         fidelity="partial", expected="2", rev="r0")],
            [dag_row("N1"), dag_row("N2")],
        )
        self.assertEqual(report["complete_registration_count"], 0)
        self.assertEqual(report["undispositioned_count"], 1)

    def test_missing_expected_count_group_rejected(self):
        row = mapping_row("m1", "ONE-01", "joint", node="N1", group="g1",
                          fidelity="partial", expected="2")
        row["expected_target_count"] = ""
        report = self.report([ledger_row("ONE-01")], [row], [dag_row("N1")])
        self.assertEqual(
            report["disposition_counts"]["inconsistent_group_only"], 1)

    def test_complete_joint_maps_claim_and_all_targets(self):
        report = self.report(
            [ledger_row("DA-04")],
            [mapping_row("m1", "DA-04", "joint", node="N1", group="g1",
                         fidelity="partial", expected="2"),
             mapping_row("m2", "DA-04", "joint", node="N2", group="g1",
                         fidelity="partial", expected="2")],
            [dag_row("N1"), dag_row("N2"), dag_row("N3")],
        )
        self.assertEqual(report["disposition_counts"]["mapped_joint"], 1)
        self.assertEqual(report["complete_registration_count"], 1)
        self.assertEqual(report["dag_side"]["nodes_with_accepted_mapping"], 2)

class TestRound2RegistrationIntegrity(CheckerTestCase):
    """PR #1592 round-2 review: each defect reproduced before repair."""

    def test_conflicting_current_revisions_block_both_orders(self):
        for ledger in ([ledger_row("C1", rev="r1"),
                        ledger_row("C1", rev="r2")],
                       [ledger_row("C1", rev="r2"),
                        ledger_row("C1", rev="r1")]):
            report = self.report(
                ledger,
                [mapping_row("m1", "C1", "exact", node="N1", rev="r1")],
                [dag_row("N1")])
            self.assertEqual(report["complete_registration_count"], 0)
            self.assertEqual(
                report["disposition_counts"]["ambiguous_revision_only"], 1)
            self.assertEqual(len(report["ambiguous_mappings"]), 1)
            self.assertEqual(
                report["ambiguous_mappings"][0]["current_claim_rev_ids"],
                ["r1", "r2"])
            self.assertIn(
                "conflicting_current_ledger_revisions",
                {f["code"] for f in report["integrity_findings"]})

    def test_blank_reviewer_accepted_never_completes(self):
        row = mapping_row("m1", "C1", "exact", node="N1")
        row["reviewer"] = "   "
        report = self.report([ledger_row("C1")], [row], [dag_row("N1")])
        self.assertEqual(report["complete_registration_count"], 0)
        self.assertEqual(
            report["disposition_counts"]["inconsistent_group_only"], 1)

    def test_alternative_over_expected_cardinality_rejected(self):
        report = self.report(
            [ledger_row("C1")],
            [mapping_row("m1", "C1", "alternative", node="N1", group="g1",
                         fidelity="partial", expected="1"),
             mapping_row("m2", "C1", "alternative", node="N2", group="g1",
                         fidelity="partial", expected="1")],
            [dag_row("N1"), dag_row("N2")])
        self.assertEqual(report["complete_registration_count"], 0)
        self.assertEqual(report["undispositioned_count"], 1)

    def test_composite_identity_collision_pair_is_two_targets(self):
        # ('a/b','c') vs ('a','b/c'): concatenated identities collide,
        # composite identities do not; joint expected=2 completes.
        report = self.report(
            [ledger_row("C1")],
            [mapping_row("m1", "C1", "joint", node="c", group="g1",
                         fidelity="partial", expected="2",
                         dag_version="a/b"),
             mapping_row("m2", "C1", "joint", node="b/c", group="g1",
                         fidelity="partial", expected="2",
                         dag_version="a")],
            [dag_row("c", version="a/b"), dag_row("b/c", version="a")])
        self.assertEqual(report["complete_registration_count"], 1)
        self.assertEqual(report["disposition_counts"]["mapped_joint"], 1)
        self.assertEqual(
            report["dag_side"]["nodes_with_accepted_mapping"], 2)


if __name__ == "__main__":
    unittest.main()
