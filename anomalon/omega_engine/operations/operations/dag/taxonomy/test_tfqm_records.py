"""Falsification cases for TFQM ledger coordinates, imported identities and document moves."""
import csv
import io
import json
import unittest

import yaml

from apps.codex_search.atlas.domain.rop import Ok
from anomalon.omega_engine.operations.operations.dag.taxonomy.source_crosswalk import ATLAS, SourceTree, run
from anomalon.omega_engine.operations.operations.dag.taxonomy.test_source_crosswalk import digest, native, selection
from anomalon.omega_engine.operations.operations.dag.taxonomy.tfqm_records import IMPORTS, LANDING, LAYOUT
from anomalon.omega_engine.operations.operations.dag.v2_tools.migrate_v1_to_v2 import node_rel_path


ID = "TFQ-0324"
SOURCE, UPSTREAM, EDITION = "a" * 40, "b" * 40, "e" * 40
DOC = "dag/derivations/03_finite/record.md"
HELD = LANDING + DOC.removeprefix("dag/")
LEDGER = "atlas/atlas_claim_ledger.md"
OLD_LEDGER = "atlas/archive/tfqm/atlas_claim_ledger.md"
ANCHOR = "tfqrec-tfq-0324"


def table(rows):
    buf = io.StringIO()
    writer = csv.DictWriter(buf, list(rows[0]), delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue().encode()


def row(prefix="", directory="../"):
    return (f'| <a id="{prefix}{ANCHOR}"></a>`{ID}` | `A02-006` | `FINITE` | `SOURCE_RECORD` | '
            f'[`{ID}`](#{prefix}tfq-0324) | [`{DOC}`]({directory}{HELD}) |\n')


class Repo:
    def __init__(self, raw):
        self.raw = raw

    def resolve_commit(self, revision):
        return Ok(revision)

    def list_tree_blobs(self, revision, paths):
        if revision != SOURCE or paths != (OLD_LEDGER,):
            raise AssertionError("Read an unpinned historical ledger")
        return Ok({OLD_LEDGER: ("100644", "x", len(self.raw))})

    def read_blob(self, revision, path):
        return Ok(self.raw)


class RecordTests(unittest.TestCase):
    def setUp(self):
        self.record = {"record_id": ID, "stage": "FINITE", "local_id": "A02-006", "ledger_status": "SOURCE_RECORD",
                       "anchor": "tfqm-" + ANCHOR, "archive_line": 1, "ledger_line": 1, "linked_nodes": [ID], "file": DOC}
        self.section = {"source_revision": SOURCE, "source_ledger": OLD_LEDGER, "integrated_ledger": LEDGER,
                        "derivation_records": [self.record], "part_i_nodes": [{"claim_id": ID, "anchor": "tfqm-tfq-0324"}]}
        self.map = {"revision": EDITION, "sources": {"ledger": LEDGER},
                    "claims": [{"claim_id": ID, "dag": [{"dag_id": ID, "relation": "same_id"}]}],
                    "dag_to_ledger": {ID: {"primary": [ID]}}, "tfqm_source_claims": self.section}
        parent = native(ID)
        self.files = {LEDGER: row("tfqm-").encode(), HELD: b"preserved document", LAYOUT:
                      b"previous_path\tcurrent_path\tprevious_git_blob\tkind\n",
                      "dag/v2/" + node_rel_path(ID): json.dumps(parent).encode()}
        self.payload = {"id": ID, "stage": "FINITE", "record_status": "SOURCE_RECORD", "local_id": "A02-006",
                        "existing_derivation_dag_ids": [ID], "lean4": ["lean4/Absent.lean::example"],
                        "rust": ["code/rust/tests/absent.rs::example", "external:sha256:foreign::example"],
                        "summary": "imported statement", "obligation": "finite only"}
        self.node = {"id": ID, "stage": "FINITE", "status": "CONDITIONAL", "statement": "imported node"}
        self.repo = Repo(row().encode())

    def tree(self):
        entries = [{"type": kind, "source_revision": UPSTREAM, "id": ID, "stage": "FINITE", "status": status,
                    "full_source_record": json.dumps(payload)} for kind, status, payload in
                   (("record", "SOURCE_RECORD", self.payload), ("node", "CONDITIONAL", self.node))]
        self.files.update({ATLAS: yaml.safe_dump(self.map).encode(), IMPORTS: table(entries)})
        return SourceTree(EDITION, {p: digest(raw).encode() for p, raw in self.files.items()}, self.files.__getitem__)

    def trace(self, **kwargs):
        return run(self.tree(), selection(tfqm_record=ID, **kwargs), repo=self.repo)

    def test_homonymous_master_claim_and_imported_source_node_never_select_each_other(self):
        imported, ok = self.trace(postgres=True)
        self.assertFalse(ok)
        self.assertEqual(imported["nodes"], [])
        self.assertEqual(imported["database"]["status"], "no_native_nodes")
        record = imported["tfqm_record"]
        self.assertEqual([n["id"] for n in record["imported_nodes"]], [ID])
        self.assertEqual(record["source_ledger"]["revision"], SOURCE)
        self.assertEqual(record["reconstruction"]["source_revision"], UPSTREAM)
        self.assertEqual(record["derivation_document"]["current_path"], HELD)
        self.assertEqual(record["source_homes"]["status"], "register_unavailable")
        self.assertEqual([(loc["status"], loc.get("role")) for loc in record["source_locators"]],
                         [("missing", "source"), ("missing", "test_source"), ("external_reference", None)])
        master, ok = run(self.tree(), selection(atlas_claim=ID))
        self.assertTrue(ok)
        self.assertEqual([node["dag_id"] for node in master["nodes"]], [ID])
        self.assertNotIn("tfqm_record", master)

    def test_known_node_requires_its_link_but_unresolved_node_uses_plain_code(self):
        linked = f"[`{ID}`](#tfqm-tfq-0324)".encode()
        bare = f"`{ID}`".encode()
        self.files[LEDGER] = self.files[LEDGER].replace(linked, bare)
        with self.assertRaisesRegex(ValueError, "linked-node anchor"):
            self.trace()
        self.section["part_i_nodes"] = []
        self.repo = Repo(row().replace(f"[`{ID}`](#tfq-0324)", f"`{ID}`").encode())
        self.trace()
        self.files[LEDGER] = self.files[LEDGER].replace(b" | " + bare + b" |", b" | [" + bare + b"](#) |")
        with self.assertRaisesRegex(ValueError, "linked-node anchor"):
            self.trace()

    def test_lf_physical_line_is_distinct_from_verified_legacy_index(self):
        self.files[LEDGER] = b"old\x0bseparator\n" + self.files[LEDGER]
        self.record["ledger_line"] = 3
        result, _ = self.trace()
        ledger = result["tfqm_record"]["integrated_ledger"]
        self.assertEqual((ledger["recorded_line"], ledger["line"], ledger["status"]), (3, 2, "line_drift"))
        self.record["ledger_line"] = 4
        with self.assertRaisesRegex(ValueError, "Wrong recorded line"):
            self.trace()

    def test_source_archive_line_is_verified_at_its_own_commit(self):
        self.record["archive_line"] = 2
        with self.assertRaisesRegex(ValueError, "Wrong recorded line"):
            self.trace()
        result, _ = run(self.tree(), selection(tfqm_record=ID))
        self.assertEqual(result["tfqm_record"]["source_ledger"]["status"], "historical_blob_unavailable")

    def test_original_citation_cannot_point_to_another_revision_or_document(self):
        prefix = "https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/"
        for url in (prefix + SOURCE + "/" + DOC, prefix + UPSTREAM + "/dag/other/record.md"):
            with self.subTest(url=url):
                self.repo = Repo(row().replace("../" + HELD, url).encode())
                with self.assertRaisesRegex(ValueError, "derivation (revision|citation)"):
                    self.trace()

    def test_present_omega_document_is_compared_with_its_cited_git_edition(self):
        pinned = "c" * 40
        original = b"source edition"
        href = "https://github.com/dbccpage/omega_codex/blob/" + pinned + "/" + DOC
        class CitedDocRepo(Repo):
            def list_tree_blobs(self, revision, paths):
                if revision == pinned and paths == (DOC,):
                    return Ok({DOC: ("100644", digest(original), len(original))})
                return super().list_tree_blobs(revision, paths)
        self.repo = CitedDocRepo(row().replace("../" + HELD, href).encode())
        self.files[LEDGER] = row("tfqm-").replace("../" + HELD, href).encode()
        for data, expected in ((original, "matches"), (b"new edition", "changed")):
            with self.subTest(expected=expected):
                self.files[DOC] = data
                result, _ = self.trace()
                doc = result["tfqm_record"]["derivation_document"]
                self.assertEqual((doc["status"], doc["current_path"]), ("present", DOC))
                self.assertEqual((doc["cited_revision"], doc["cited_git_blob"]), (pinned, digest(original)))
                self.assertEqual(doc["cited_edition_status"], expected)
        result, _ = run(self.tree(), selection(tfqm_record=ID))
        self.assertEqual(result["tfqm_record"]["derivation_document"]["cited_edition_status"], "historical_blob_unavailable")

    def test_aliases_and_filename_matches_do_not_establish_a_derivation(self):
        good = self.files[LEDGER]
        for old, new, error in ((b"#tfqm-tfq-0324", b"#unrelated", "linked-node anchor"),
                                (b"../dag/derivations/tfqm/", b"../other/", "does not resolve"),
                                (b"`A02-006`", b"`other`", "row disagrees")):
            with self.subTest(old=old):
                self.files[LEDGER] = good.replace(old, new)
                with self.assertRaisesRegex(ValueError, error):
                    self.trace()
        self.files[LEDGER] = good + good
        with self.assertRaisesRegex(ValueError, "ambiguous ledger anchor"):
            self.trace()

    def test_moved_or_changed_derivation_document_uses_the_explicit_layout_row(self):
        new = "dag/derivations/study/new_name.md"
        self.files[new] = self.files.pop(HELD)
        oid = digest(self.files[new])
        self.files[LAYOUT] = table([{"previous_path": HELD, "current_path": new,
                                    "previous_git_blob": oid, "kind": "relocated"}])
        for raw, status in ((b"preserved document", "relocated"), (b"edited edition", "changed")):
            with self.subTest(status=status):
                self.files[new] = raw
                result, _ = self.trace()
                doc = result["tfqm_record"]["derivation_document"]
                self.assertEqual((doc["current_path"], doc["status"]), (new, status))
                self.assertEqual(doc["layout"][0]["previous_git_blob"], oid)
        del self.files[new]
        result, _ = self.trace()
        self.assertEqual(result["tfqm_record"]["derivation_document"]["status"], "missing")

    def test_imported_graph_disagreement_cannot_be_repaired_from_native_id(self):
        self.payload["existing_derivation_dag_ids"] = ["OTHER"]
        with self.assertRaisesRegex(ValueError, "structured TFQM record disagree"):
            self.trace()


if __name__ == "__main__":
    unittest.main()
