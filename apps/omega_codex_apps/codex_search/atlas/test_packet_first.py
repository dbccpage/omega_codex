import json
import sqlite3
from contextlib import closing
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import omega_memory as memory


class PacketFirstTests(unittest.TestCase):
    def test_dense_input_counts_towards_the_packet_budget(self):
        self.assertGreaterEqual(memory.estimate_tokens("a" * 20000), 5000)

    def test_queue_precedence(self):
        state = {"missing_registered_rust_paths": ["missing.rs"], "lean_source_present": True,
                 "lean_receipt_present": False, "gated_execution_summary": "RECORDED_UNDER_PYTHON",
                 "lean_receipt_verified": False, "rust_current_receipt": False}
        card = {"effective_status": "PRICED_OPEN", "bucket": "OWED", "evidence_state": state}
        self.assertEqual(memory.work_queue(card)[0], "Q4")
        card.update(effective_status="DERIVED", bucket="DERIVED")
        self.assertEqual(memory.work_queue(card), ("Q1", "missing_registered_rust_paths"))
        state["missing_registered_rust_paths"] = []
        self.assertEqual(memory.work_queue(card), ("Q1", "lean_source_without_receipt"))
        state["lean_receipt_present"] = True
        self.assertEqual(memory.work_queue(card)[0], "Q2")
        state["gated_execution_summary"] = "NONE"
        self.assertEqual(memory.work_queue(card)[0], "Q3")
        state.update(lean_receipt_verified=True, rust_current_receipt=True)
        self.assertIsNone(memory.work_queue(card))

    def test_two_revisions_of_a_shared_dossier(self):
        atlas = Path(__file__).resolve().parent
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def run(*args):
                return subprocess.check_output(args, cwd=root, text=True, encoding="utf-8")
            def write(path, content):
                dest = root / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text(content, encoding="utf-8", newline="\n")
            def commit(message, *paths):
                run("git", "add", "--", *paths)
                run("git", "commit", "-qm", message)
                return run("git", "rev-parse", "HEAD").strip()
            def index():
                run(sys.executable, str(atlas / "export_vertex_ai_markdown.py"), "--repo-root", str(root),
                    "--output-dir", str(root / "export"))
                memory.cmd_build_db(root / "export", db)

            run("git", "init", "-q")
            run("git", "config", "core.autocrlf", "false")
            run("git", "config", "user.name", "Fixture")
            run("git", "config", "user.email", "fixture@example.org")
            path = "dag/derivations/06_wdp/shared.md"
            hist = "dag/derivations/tfqm/original.md"
            db = root / "index.sqlite3"
            def node(rid, terms, detail):
                return {"id": rid, "code": rid, "title": rid, "statement": "Fixture statement.",
                        "bucket": "OWED" if rid.startswith("OWE") else "DERIVED", "status_detail": detail,
                        "layer": "fixture", "holds_on": terms, "defines_terms": [], "artifacts": {"doc_refs": [path]}}
            nodes = [node("OWE-51", ["a", "b"], "OPEN_PROOF_OBLIGATION"),
                     node("DER-52", ["a", "b", "c"], "DERIVED"),
                     node("DER-53", ["c"], "DERIVED"), node("OWE-01", [], "SUPPLIED_HOST_TERMS")]
            nodes[-1]["defines_terms"] = ["a", "b", "c"]
            edges = [{"from": rid, "to": "OWE-51", "kind": "derives"} for rid in ("DER-52", "DER-53")]
            # A nested nodes array and repeated statements must not redirect a citation.
            dag_path = "dag/derivation_dag.json"
            write(dag_path, json.dumps({"metadata": {"nodes": [{"statement": "decoy"}]},
                                        "nodes": nodes, "edges": edges}, indent=2))
            source = (
                "# OWE-51: Triangle bridge\n\n"
                "**Statement** The global extension is open.\n"
                "**Holds On (Terms)** a and b.\n"
                "**Discharges / Extends** DER-52 supplies a finite case.\n"
                "**Counterexamples / Excluded Scope** countermodel: An odd triangle has no joint assignment. "
                "obstructs: Pairwise agreement alone cannot close the obligation.\n"
                "**Lean / Rust / Receipt Pointers** See DER-52.\n\n"
                "~~~text\ncountermodel: an example inside code\n~~~\n"
                "$$\ncountermodel: an example inside display math\n$$\n"
                "> obstructs: an example in a quotation\n"
                "\n# DER-52: Local triangle\nA different claim.\n"
            )
            write(path, source)
            write(hist, "# OWE-51: Historical copy\ncountermodel: historical marker\n")
            first = commit("sources", "dag")
            index()
            card = memory.cmd_get_result(db, "OWE-51")["result_card"]
            self.assertEqual([x["kind"] for x in card["negative_witnesses"]], ["countermodel", "obstructs"])
            for witness in card["negative_witnesses"]:
                span = memory.cmd_fetch_source(root, path, first, *witness["line_span"])
                self.assertIn(witness["text"], span["text"])
                self.assertEqual(witness["source_blob_sha256"], span["source_blob_sha256"])
            orphan = memory.cmd_get_result(db, "OWE-01")["result_card"]
            dag_span = next(s for s in orphan["source_spans"] if s["kind"] == "dag_statement")
            line = memory.cmd_fetch_source(root, dag_path, first, *dag_span["line_span"])
            self.assertIn('"statement": "Fixture statement."', line["text"])
            self.assertEqual(line["source_blob_sha256"], dag_span["source_blob_sha256"])
            self.assertGreater(dag_span["line_span"][0], memory.cmd_get_result(db, "DER-53")["result_card"]["source_spans"][0]["line_span"][0])
            self.assertFalse(memory.cmd_get_result(db, "DER-52")["result_card"]["negative_witnesses"])
            self.assertEqual(len(memory.cmd_check_card(db, "OWE-51", path, first, root)["fields"]), 5)
            with self.assertRaises(ValueError):
                memory.cmd_check_card(db, "DER-52", path, first, root)
            with self.assertRaises(ValueError):
                memory.cmd_check_card(db, "OWE-51", hist, first, root)
            packet = memory.cmd_build_packet(db, "OWE-51")
            target = next(c for c in packet["included_result_cards"] if c["result_id"] == "OWE-51")
            self.assertEqual(packet["token_budget"], 3000)
            self.assertLessEqual(packet["estimated_tokens_used"], 3000)
            self.assertEqual(memory.packet_wire_size(packet), packet["estimated_tokens_used"])
            self.assertEqual(target["source_spans"][0]["kind"], "canonical_card")
            self.assertEqual(target["negative_witnesses"], card["negative_witnesses"])
            cluster = memory.term_cluster(db, "OWE-51", 2, first, [])
            self.assertEqual([n["result_id"] for n in cluster["nodes"]], ["OWE-51", "DER-52"])
            self.assertEqual(cluster["shared_terms"], ["a", "b"])
            with self.assertRaises(ValueError):
                memory.term_cluster(db, "OWE-51", 1, first, ["c"])
            queues = memory.cmd_work_queue(db, first, None, 10)
            self.assertEqual(queues["queues"]["Q4"]["items"], [{"result_id": "OWE-51", "reason": "OPEN"}])
            self.assertEqual(queues["queues"]["Q3"]["count"], 2)

            write("unrelated.txt", "Outside the corpus.\n")
            second = commit("unrelated", "unrelated.txt")
            index()
            same = memory.cmd_embedding_delta(db, first, second, 10)
            self.assertEqual(same["new"], 0)
            self.assertGreater(same["reused"], 0)
            write(path, "# Added context\nAn earlier section.\n\n" + source.replace("An odd triangle", "A signed triangle"))
            third = commit("edit one section", path)
            index()
            changed = memory.cmd_embedding_delta(db, second, third, 1)
            self.assertGreater(changed["new"], 0)
            self.assertGreater(changed["reused"], 0)
            self.assertEqual(changed["omitted_new"], changed["new"] - 1)
            self.assertEqual(len(changed["items"]), 1)
            with closing(sqlite3.connect(db)) as connection:
                for table in ("sections", "chunks"):
                    rows = connection.execute(
                        f"SELECT line_start, embedding_text_sha256, record_sha256 FROM {table} "
                        "WHERE snapshot_revision IN (?, ?) AND source_path = ? AND asserted_claims_json = ? "
                        "ORDER BY line_start", (second, third, path, json.dumps(["DER-52"])),
                    ).fetchall()
                    self.assertEqual(len(rows), 2)
                    self.assertEqual(rows[0][0] + 3, rows[1][0])
                    self.assertEqual(rows[0][1], rows[1][1])
                    self.assertNotEqual(rows[0][2], rows[1][2])
            before = memory.cmd_fetch_source(root, path, first, 6, 6)
            self.assertIn("An odd triangle", before["text"])
            with self.assertRaises(ValueError):
                memory.cmd_fetch_source(root, path, third, 7, 6)
