"""Controls for the read-only native DAG projection comparison."""
import hashlib
import json
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import Mock

try:
    from anomalon.omega_engine_operations.operations.dag.taxonomy import check_source_database as audit
except ImportError:
    import check_source_database as audit


class SourceDatabaseTests(unittest.TestCase):
    def setUp(self):
        self.revision = "a" * 40
        self.digest = hashlib.sha256(b"A finite statement").hexdigest()
        self.subject = {"role": "primary", "key": "sets", "system": "MSC2020",
                        "code": "03E", "label": "Set theory", "review_slug": "finite-sets"}
        self.review = {"topic_review": "statement-reviewed", "slug": "finite-sets",
                       "rationale": "Classifies a finite-set statement.", "status": "CURRENT",
                       "reviewed_statement_sha256": self.digest}
        self.stored = {"topic_review": self.review["topic_review"], "descriptive_slug": self.review["slug"],
                       "rationale": self.review["rationale"], "matching_subject_source": "",
                       "reviewed_against": "", "review_comparison": "",
                       "primary_subject": {k: self.subject[k] for k in audit.SUBJECT_FIELDS},
                       "secondary_subjects": []}
        proof_path = "fm/lean/Math/Finite.lean"
        self.files = {proof_path: b"theorem finite_example : True := True.intro",
                      "dag/derivations/lean_receipt_relocations.json": b"{}"}
        self.tree = SimpleNamespace(revision=self.revision, paths=self.files, locator_paths=self.files, read=self.files.__getitem__,
                                    sha256=lambda path: hashlib.sha256(self.files[path]).hexdigest())
        self.proof_digest = self.tree.sha256(proof_path)
        self.proof = {"kind": "lean_decl", "role": "primary_lean_proof",
                      "file": proof_path, "source_sha256": self.proof_digest}
        self.check = {"kind": "rust_check", "role": "rust_check",
                      "file": "code/rust/math/check.rs", "bound_sha256": "2" * 64}
        self.nodes = {"DER-1": {"dag_id": "DER-1", "statement_sha256": self.digest,
                                "subjects": [self.subject], "taxonomy_review": self.review,
                                "artifacts": [self.proof, self.check]}}
        self.result = {"revision": self.revision, "nodes_checked": 0, "differences": []}
        self.publication = (True, "3" * 64, "4" * 64, "4" * 64)
        self.claims = [("DER-1", "A finite statement", self.digest, "sets", "03E", "finite-sets", self.stored, True)]
        self.subjects = [("DER-1", "primary", "sets", "MSC2020", "03E", "Set theory")]
        self.locators = [
            ("DER-1", 0, "lean_decl", "primary_lean_proof", dict(self.proof), self.proof_digest, "PRESENT"),
            ("DER-1", 1, "rust_check", "rust_check", dict(self.check), "2" * 64, "UNVERIFIED_EXTERNAL"),
        ]

    def compare(self):
        cursor = Mock()
        cursor.fetchone.return_value = self.publication
        conn = Mock()
        conn.execute.side_effect = [cursor, self.claims, self.subjects, self.locators]
        result = audit._compare(conn, self.nodes, self.result, self.tree)
        for call in conn.execute.call_args_list:
            self.assertEqual(call.args[1][0], self.revision)
            self.assertTrue(call.args[0].lstrip().startswith("SELECT"))
        return result

    def test_sealed_same_revision_and_source_only_rust_check(self):
        self.assertEqual(self.compare()["status"], "matched")

    def test_distinct_unpublished_states(self):
        for row, expected in ((None, "snapshot_missing"), ((False, None, None, None), "snapshot_unpublished"),
                              ((True, None, None, None), "snapshot_unsealed")):
            with self.subTest(expected):
                self.publication = row
                result = self.compare()
                self.assertEqual((result["status"], result["nodes_checked"]), (expected, 0))

    def test_missing_claim_is_visible(self):
        self.claims = []
        result = self.compare()
        self.assertEqual(result["status"], "mismatch")
        self.assertEqual(result["differences"], [{"dag_id": "DER-1", "field": "claim_version"}])

    def test_anchor_statement_digest_primary_and_reviewed_labels_are_independent(self):
        self.publication = (True, "3" * 64, "4" * 64, "5" * 64)
        self.claims = [("DER-1", "Changed", "0" * 64, "other", "03E", "stale", self.stored, True)]
        self.subjects = [("DER-1", "primary", "sets", "MSC2020", "03E", "Incorrect label")]
        result = self.compare()
        self.assertEqual(result["status"], "mismatch")
        self.assertEqual({d["field"] for d in result["differences"]},
                         {"studio_snapshot_anchor", "statement", "statement_sha256", "primary_subject",
                          "subjects", "subjects.review_slug", "taxonomy_review.slug", "taxonomy_review.statement_binding"})

    def test_reviewed_catalogue_record_can_have_no_assigned_subject(self):
        review = {"topic_review": "reviewed-catalogue-record", "slug": "finite-record",
                  "rationale": "The record lists two finite sets.", "status": "CURRENT",
                  "reviewed_statement_sha256": self.digest}
        stored = {"topic_review": review["topic_review"], "descriptive_slug": review["slug"],
                  "rationale": review["rationale"], "matching_subject_source": "",
                  "reviewed_against": "", "review_comparison": "", "primary_subject": None, "secondary_subjects": []}
        self.nodes["DER-1"].update(subjects=[], taxonomy_review=review)
        self.subjects = []
        self.claims = [("DER-1", "A finite statement", self.digest, "", "", review["slug"], stored, True)]
        self.assertEqual(self.compare()["status"], "matched")
        stored.update(topic_review="wrong", rationale="unrelated", reviewed_against="DER-2")
        review["reviewed_statement_sha256"] = "0" * 64
        self.assertEqual({d["field"] for d in self.compare()["differences"]},
                         {"taxonomy_review.topic_review", "taxonomy_review.rationale",
                          "taxonomy_review.comparison", "taxonomy_review.statement_binding"})

    def test_inherited_discharge_projects_source_identity_with_a_different_explanation(self):
        review = {"topic_review": "identical-claim-text", "slug": "finite-sets",
                  "rationale": "Inherited subject classification from discharged source DER-2.",
                  "matching_source": "DER-2"}
        stored = {**self.stored, "topic_review": review["topic_review"], "descriptive_slug": review["slug"],
                  "rationale": "The recovered claim text matches the statement of DER-2. The DAG records its discharge.",
                  "matching_subject_source": "DER-2", "reviewed_against": "", "review_comparison": ""}
        self.nodes["DER-1"]["taxonomy_review"] = review
        self.claims[0] = (*self.claims[0][:-2], stored, True)
        self.assertEqual(self.compare()["status"], "matched")
        stored["matching_subject_source"] = "DER-3"
        self.assertEqual(self.compare()["differences"], [{"dag_id": "DER-1", "field": "taxonomy_review.matching_source"}])

    def test_embedded_primary_and_secondary_identities_with_unchanged_normalized_rows(self):
        first = {"role": "secondary", "key": "category", "system": "MSC2020", "code": "18", "label": "Category theory"}
        second = {**first, "key": "local-category", "system": "LOCAL", "code": "CT"}
        self.nodes["DER-1"]["subjects"].extend([first, second])
        self.subjects.extend(("DER-1", *(s[k] for k in audit.SUBJECT_FIELDS)) for s in (first, second))
        primary = self.stored["primary_subject"]
        self.stored["secondary_subjects"] = [first, second]
        self.assertEqual(self.compare()["status"], "matched")
        for field, value in (
            ("primary_subject", {**primary, "key": "other-sets"}),
            ("secondary_subjects", [{**first, "code": "18A"}, second]),
            ("secondary_subjects", [{**first, "role": "primary"}, second]),
            ("secondary_subjects", [second, first]),
            ("secondary_subjects", [first, first]),
            ("secondary_subjects", []),
        ):
            with self.subTest(field=field, value=value):
                self.stored.update(primary_subject=primary, secondary_subjects=[first, second])
                self.stored[field] = value
                self.assertEqual(self.compare()["differences"], [{"dag_id": "DER-1", "field": f"subject_taxonomy.{field}"}])

    def test_card_json_has_an_independent_copy_of_subject_taxonomy(self):
        self.claims[0] = (*self.claims[0][:-1], False)
        self.assertEqual(self.compare()["differences"], [{"dag_id": "DER-1", "field": "card_json.subject_taxonomy"}])

    def test_pinned_git_tree_and_current_subject_references(self):
        with self.assertRaisesRegex(ValueError, "Git tree"):
            audit.check_database("0" * 40, self.nodes.values(), tree=self.tree)
        self.subject.update(review_slug="unrelated", statement_sha256="0" * 64)
        self.assertEqual({d["field"] for d in self.compare()["differences"]},
                         {"subjects.review_slug", "subjects.statement_binding"})

    def test_absent_review_allows_metadata_hints_and_rejects_published_review_fields(self):
        self.nodes["DER-1"].update(subjects=[], taxonomy_review=None)
        self.subjects = []
        self.stored.update(primary_subject=None, topic_review="one-metadata-match", descriptive_slug="", rationale="")
        self.claims[0] = ("DER-1", "A finite statement", self.digest, "", "", "", self.stored, True)
        self.assertEqual(self.compare()["status"], "matched")
        for key, value in (("topic_review", "statement-reviewed"), ("matching_subject_source", "DER-2")):
            with self.subTest(field=key):
                original = self.stored[key]
                self.stored[key] = value
                self.assertEqual(self.compare()["differences"], [{"dag_id": "DER-1", "field": "taxonomy_review.absence"}])
                self.stored[key] = original
        self.claims[0] = ("DER-1", "A finite statement", self.digest, None, None, None, None, True)
        self.assertEqual(self.compare()["status"], "matched")

    def test_changed_payload_missing_and_extra_ordinals(self):
        self.locators = [
            ("DER-1", 0, "lean_decl", "other", {**self.proof, "file": "elsewhere/Finite.lean"},
             "0" * 64, "MISSING"),
            ("DER-1", 3, *self.locators[1][2:]),
        ]
        result = self.compare()
        changed, missing, extra = result["differences"]
        self.assertEqual(changed["different_fields"], ["role", "locator_payload", "content_sha256", "health_status"])
        self.assertEqual((missing["ordinal"], missing["reason"]), (1, "missing"))
        self.assertEqual((extra["ordinal"], extra["reason"]), (3, "extra"))

    def test_rust_receipt_digest_is_distinct_from_source_digest(self):
        receipt = "dag/receipts/check.json"
        self.files[receipt] = b"finite receipt"
        self.check.update(receipt_path=receipt, source_sha256="7" * 64, bound_sha256=self.tree.sha256(receipt))
        self.locators[1] = ("DER-1", 1, "rust_check", "rust_check", dict(self.check), self.tree.sha256(receipt), "PRESENT")
        self.assertEqual(self.compare()["status"], "matched")

    def test_locator_missing_present_and_relocated_use_the_committed_tree(self):
        old = self.proof["file"]
        data = self.files.pop(old)
        self.locators[0] = (*self.locators[0][:-1], "MISSING")
        self.assertEqual(self.compare()["status"], "matched")
        self.locators[0] = (*self.locators[0][:-1], "PRESENT")
        self.assertEqual(self.compare()["differences"][0]["different_fields"], ["health_status"])
        # The publisher resolves chains in the Lean receipt map before checking
        # whether the final path is present, even if the original path still exists.
        self.files.update({
            "dag/derivations/lean_receipt_relocations.json": json.dumps({
                old: "middle/Finite.lean", "middle/Finite.lean": "live/Finite.lean",
            }).encode(),
            "live/Finite.lean": data,
            old: b"superseded bytes",
        })
        self.assertEqual(self.compare()["status"], "matched")
        self.files["live/Finite.lean"] = b"changed destination"
        self.assertEqual(self.compare()["differences"][0]["different_fields"], ["git_content_sha256"])

    def test_rust_check_receipt_can_be_missing_with_an_existing_implementation(self):
        self.files[self.check["file"]] = b"fn main() {}"
        self.check["receipt_path"] = "dag/receipts/absent.json"
        self.locators[1] = ("DER-1", 1, "rust_check", "rust_check", dict(self.check), "2" * 64, "MISSING")
        self.assertEqual(self.compare()["status"], "matched")
        self.locators[1] = (*self.locators[1][:-1], "PRESENT")
        self.assertEqual(self.compare()["differences"][0]["different_fields"], ["health_status"])

    def test_symlink_is_a_published_locator_but_cannot_supply_source_or_digest(self):
        from apps.codex_search.atlas.infrastructure.git_adapter import SubprocessGitRepository
        from anomalon.omega_engine_operations.operations.dag.taxonomy.source_crosswalk import SourceTree

        with TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args, data=None):
                return subprocess.check_output(["git", "-C", str(root), *args], input=data).strip()

            git("init", "-q")
            for name, raw in self.files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
            git("add", ".")
            # Write a real mode-120000 Git entry without requiring native symlink privileges.
            alias = "fm/lean/Math/Alias.lean"
            link_text = b"Finite.lean"
            oid = git("hash-object", "-w", "--stdin", data=link_text).decode()
            git("update-index", "--add", "--cacheinfo", f"120000,{oid},{alias}")
            git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "--no-gpg-sign", "-qm", "Locator fixture")
            revision = git("rev-parse", "HEAD").decode()
            repo = SubprocessGitRepository(root)
            with repo.open_snapshot_blobs(revision) as opened:
                all_paths, read = opened.unwrap()
                self.assertIn(alias, all_paths)
                self.assertEqual(read(alias), link_text)
            nonregular = set()
            with repo.open_snapshot_blobs(revision, regular_only=True, nonregular_paths=nonregular) as opened:
                self.tree = SourceTree(revision, *opened.unwrap(), nonregular_paths=nonregular)
                self.assertEqual(nonregular, {alias})
                self.assertNotIn(alias, self.tree.paths)
                with self.assertRaises(KeyError):
                    self.tree.read(alias)
                self.revision = self.result["revision"] = revision
                regular = self.proof["file"]
                for path, digest, health, differences in (
                    (alias, None, "PRESENT", []),
                    (alias, None, "MISSING", ["health_status"]),
                    (alias, hashlib.sha256(link_text).hexdigest(), "PRESENT", ["nonregular_git_target"]),
                    (alias, self.proof_digest, "PRESENT", ["nonregular_git_target"]),
                    (regular, self.proof_digest, "PRESENT", []),
                    (regular, "0" * 64, "PRESENT", ["git_content_sha256"]),
                    ("absent.lean", None, "MISSING", []),
                ):
                    with self.subTest(path=path, digest=digest, health=health):
                        locator = {"kind": "local_disk", "role": "document_reference", "path": path}
                        if digest:
                            locator["content_sha256"] = digest
                        self.nodes["DER-1"]["artifacts"] = [locator]
                        self.locators = [("DER-1", 0, "local_disk", "document_reference", locator, digest, health)]
                        result = self.compare()
                        self.assertEqual(result["status"], "mismatch" if differences else "matched")
                        if differences:
                            self.assertEqual(result["differences"][0]["different_fields"], differences)


if __name__ == "__main__":
    unittest.main()
