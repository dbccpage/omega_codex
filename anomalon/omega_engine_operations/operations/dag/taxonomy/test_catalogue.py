"""Check ID identity, artifact semantics, and classification review boundaries."""

import csv
import io
import json
import unittest
from pathlib import Path
from unittest.mock import patch

try:
    from anomalon.omega_engine_operations.operations.dag.taxonomy import catalogue
except ImportError:
    import catalogue


def rows(data):
    return list(csv.DictReader(io.StringIO(data), delimiter="\t"))


class TestCatalogue(unittest.TestCase):
    def setUp(self):
        self.node = {
            "id": "OWE-08",
            "title": "Two finite traces",
            "code": "VISIBLE-TRACE",
            "bucket": "OWED",
            "status_detail": "OPEN_PROOF_OBLIGATION",
            "layer": "6_OWED_BRIDGES",
            "statement": "The alternatives agree.",
            "artifacts": {"lean_module": "WitnessedDifference.VisibleTraces"},
        }
        self.vocabulary = {"trace": {"title_pattern": r"\btraces?\b"}}
        self.review = {
            "code": self.node["code"],
            "statement_sha256": catalogue.sha256(self.node["statement"]),
            "primary": "trace",
            "secondary": [],
            "role": "open-obligation",
            "slug": "trace-ambiguity",
            "rationale": "Two alternatives agree on the observed trace.",
        }

    def test_metadata_hints_preserve_blank_primary_and_exact_status(self):
        result, counts = catalogue.render_topics(
            {"OWE-08": self.node}, self.vocabulary, {}
        )
        row = rows(result)[0]
        self.assertEqual(counts["one-metadata-match"], 1)
        self.assertEqual(row["title_matches"], "trace")
        self.assertEqual(row["code_matches"], "trace")
        self.assertEqual(row["lean_module_stem_matches"], "trace")
        self.assertEqual(row["primary"], "")
        self.assertEqual(row["status_detail"], "OPEN_PROOF_OBLIGATION")

    def test_review_binds_to_exact_statement(self):
        args = {"OWE-08": self.node}, self.vocabulary, {"OWE-08": self.review}
        result, counts = catalogue.render_topics(*args)
        self.assertEqual(counts["statement-reviewed"], 1)
        self.assertEqual(rows(result)[0]["primary"], "trace")
        self.node["statement"] = "The alternatives disagree."
        with self.assertRaisesRegex(ValueError, "Reviewed claim changed.*OWE-08"):
            catalogue.render_topics(*args)

    def test_typo_in_id_fails_instead_of_silently_dropping_review(self):
        with self.assertRaisesRegex(ValueError, "absent DAG IDs"):
            catalogue.render_topics(
                {"OWE-08": self.node}, self.vocabulary, {"OWE-8": self.review}
            )

    def test_duplicate_ids_are_explicit_errors(self):
        with self.assertRaisesRegex(ValueError, "Duplicate id"):
            catalogue.keyed([self.node, self.node], "id")

    def test_same_artifact_can_be_a_source_and_check_and_shared(self):
        source = "code/rust/src/observer.rs"
        doc = "dag/derivations/example/README.md"
        nodes = {
            "OWE-08": {"artifacts": {"rust_modules": [source], "doc_refs": [doc + "#term"]}},
            "DER-16040": {"artifacts": {"rust_modules": [source], "rust_checks": [source],
                                       "doc_refs": [doc]}},
        }
        index, _, estate, _, folders, _ = catalogue.render_files(nodes, {source, doc})
        links = {(row["path"], row["artifact_role"]): row for row in rows(index)}
        self.assertEqual(links[source, "rust_source"]["dag_ids"], "DER-16040,OWE-08")
        self.assertEqual(links[source, "rust_check"]["dag_ids"], "DER-16040")
        self.assertEqual(links[doc, "document_reference"]["resolution"], "tracked")
        self.assertEqual(rows(estate)[0]["referencing_dag_ids"], "DER-16040,OWE-08")
        self.assertEqual(rows(folders)[0]["referenced_files_below"], "1")

    def test_reference_without_exact_tracked_match_stays_visible(self):
        refs = {"lean4/Example.lean"}
        self.assertEqual(catalogue.resolve_reference("lean4/example.lean", refs)[1], "missing-from-tree")
        self.assertEqual(catalogue.resolve_reference("../Example.lean", refs)[1], "unrecognized-reference")
        self.assertEqual(catalogue.resolve_reference("https://example.org/Example.lean", refs)[1], "external")

    def test_imported_namespace_distinguishes_string_match_and_uuid(self):
        records = [
            {"id": "TFQ-0001", "uuid": "source-1"},
            {"id": "TFQ-0002", "uuid": "source-2"},
            {"id": "TFQ-0003", "uuid": "source-3"},
        ]
        imported = {"tfqm": {"repository": "source/repo", "revision": "HEAD",
                             "graph": {"nodes": records}}}
        canonical = {
            "TFQ-0001": {"uuid": "source-1"},
            "TFQ-0002": {"uuid": "another"},
        }
        table = rows(catalogue.render_source_ids(imported, canonical, {}))
        self.assertEqual(
            [row["id_relationship"] for row in table],
            ["same-id-and-uuid", "same-id-only", "source-only"],
        )

    def test_verified_move_has_registered_and_current_paths(self):
        old = "atlas/readout.md"
        new = "dag/derivations/readout.md"
        audit = [{"registered_path": old, "current_path": new, "identical_git_blob": "same"}]
        self.assertEqual(catalogue.verified_relocations(audit, {new: "other"}), {})
        moves = catalogue.verified_relocations(audit, {new: "same"})
        node = {"DER-16040": {"artifacts": {"doc_refs": [old]}}}
        index, _, estate, _, _, _ = catalogue.render_files(node, {new}, moves)
        self.assertEqual(rows(index)[0]["path"], old)
        self.assertEqual(rows(index)[0]["current_path"], new)
        self.assertEqual(rows(estate)[0]["dag_registration"], "verified-relocation")

    def test_catalogue_record_has_no_primary_subject(self):
        review = dict(self.review, role="catalogue-record", primary="")
        args = {"OWE-08": self.node}, self.vocabulary, {"OWE-08": review}
        result, counts = catalogue.render_topics(*args)
        self.assertEqual(counts["reviewed-catalogue-record"], 1)
        self.assertEqual(rows(result)[0]["status_detail"], "OPEN_PROOF_OBLIGATION")
        review["primary"] = "trace"
        with self.assertRaisesRegex(ValueError, "Subject applicability"):
            catalogue.render_topics(*args)

    def test_identical_intake_uses_topics_and_preserves_obligation_role(self):
        source = dict(self.node, id="DER-42", bucket="DERIVED", statement="A ∧ B.")
        target = dict(
            self.node,
            status_detail="DISCHARGED_PROOF_OBLIGATION",
            statement="Discharged by DER-42. Recovered claim (low value): A ∧ B Read in source.",
        )
        nodes = {"DER-42": source, "OWE-08": target}
        review = {"DER-42": dict(self.review, role="theorem",
                                  statement_sha256=catalogue.sha256(source["statement"]))}
        edge = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to",
                "note": "Discharges the recovered claim."}
        inherited = catalogue.add_identical_obligation_topics(nodes, [edge], review)
        result, counts = catalogue.render_topics(nodes, self.vocabulary, inherited)
        item = next(row for row in rows(result) if row["dag_id"] == "OWE-08")
        self.assertEqual(counts["identical-claim-text"], 1)
        self.assertEqual(item["status_detail"], "DISCHARGED_PROOF_OBLIGATION")
        self.assertEqual(item["claim_role"], "obligation-record")
        self.assertEqual(item["role_basis"], "dag-status")
        self.assertEqual(item["matching_subject_source"], "DER-42")
        for control in (
            dict(target, statement=target["statement"].replace("∧", "∨")),
            dict(target, statement=target["statement"].replace("DER-42", "DER-43")),
            dict(target, status_detail="OPEN_PROOF_OBLIGATION"),
        ):
            with self.subTest(control=control):
                changed = {"DER-42": source, "OWE-08": control}
                self.assertNotIn("OWE-08", catalogue.add_identical_obligation_topics(changed, [edge], review))
        for wrong_edge in (
            dict(edge, kind="motivates_bridge"),
            dict(edge, note="See also."),
            dict(edge, note="Discharges no obligation."),
            dict(edge, note="DER-42 discharges OWE-99999."),
            dict(edge, note="Discharges OWE-08 if an additional theorem is later proved."),
            dict(edge, note="Discharges OWE-08 across a restricted subset."),
            dict(edge, note="DER-42 discharges unknown_theorem."),
            dict(edge, note="Neither result discharges the other. Discharged by DER-42."),
        ):
            with self.subTest(wrong_edge=wrong_edge):
                self.assertNotIn("OWE-08", catalogue.add_identical_obligation_topics(nodes, [wrong_edge], review))

        inherited_records = {
            "OWE-08": {
                "dag_id": "OWE-08",
                "source_id": "DER-42",
                "statement_sha256": catalogue.sha256(target["statement"]),
                "source_statement_sha256": catalogue.sha256(source["statement"]),
                "edge_note_sha256": catalogue.sha256(edge["note"]),
            }
        }
        checked = catalogue.check_inherited_discharges(nodes, [edge], review, inherited_records)
        self.assertEqual(checked["OWE-08"]["matching_source"], "DER-42")
        for mutated_note in (
            "Discharges OWE-08.",
            "Discharges no obligation.",
            "DER-42 discharges OWE-99999.",
            "Discharges OWE-08 if an additional theorem is later proved.",
        ):
            with self.subTest(mutated_note=mutated_note):
                with self.assertRaisesRegex(ValueError, "Inherited discharge changed for OWE-08: DER-42"):
                    catalogue.check_inherited_discharges(
                        nodes, [dict(edge, note=mutated_note)], review, inherited_records
                    )
        with self.assertRaisesRegex(ValueError, "Unrecorded inherited discharge for OWE-08: DER-42"):
            catalogue.check_inherited_discharges(nodes, [edge], review, {})

    def test_identical_registered_statement_before_intake(self):
        source = dict(self.node, id="DER-42", bucket="DERIVED", statement="A ∧ B.")
        target = dict(
            self.node,
            status_detail="DISCHARGED_PROOF_OBLIGATION",
            statement="Discharged by DER-42. A ∧ B. Historical intake: Recovered claim: A.",
        )
        nodes = {"DER-42": source, "OWE-08": target}
        review = {"DER-42": dict(self.review, role="theorem",
                                 statement_sha256=catalogue.sha256(source["statement"]))}
        edge = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to",
                "note": "Discharges the historical claim on the stated terms."}
        inherited = catalogue.add_identical_obligation_topics(nodes, [edge], review)
        self.assertEqual(inherited["OWE-08"]["matching_source"], "DER-42")

        source["artifacts"] = dict(
            lean_file="lean4/Example.lean", lean_module="Example", lean_theorems=["prove_a_b"]
        )
        named = dict(edge, note="DER-42 supplies prove_a_b.")
        inherited = catalogue.add_identical_obligation_topics(nodes, [named], review)
        self.assertEqual(inherited["OWE-08"]["matching_source"], "DER-42")
        unnamed = dict(named, note="DER-42 supplies unrelated_theorem.")
        self.assertNotIn("OWE-08", catalogue.add_identical_obligation_topics(nodes, [unnamed], review))

        target["statement"] = "Discharged by DER-42. A. Historical intake: Recovered claim: A ∧ B."
        rejected = catalogue.add_identical_obligation_topics(nodes, [edge], review)
        self.assertNotIn("OWE-08", rejected)

    def test_legacy_intake_reuses_a_copy_only_after_discharge(self):
        source = dict(self.node, id="DER-42", bucket="DERIVED", statement="A ∧ B.")
        target = dict(
            self.node,
            status_detail="DISCHARGED_PROOF_OBLIGATION",
            statement="DER-42. A ∧ B. Recovered claim: A.",
        )
        nodes = {"DER-42": source, "OWE-08": target}
        review = {"DER-42": self.review}
        edge = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to",
                "note": "Discharges the historical statement on its named terms."}
        inherited = catalogue.add_identical_obligation_topics(nodes, [edge], review)
        self.assertEqual(inherited["OWE-08"]["matching_source"], "DER-42")
        counter = dict(edge, note="Registers a checked counterexample to the historical statement.")
        self.assertNotIn("OWE-08", catalogue.add_identical_obligation_topics(nodes, [counter], review))

    def test_counterexample_comparison_keeps_obligation_priced(self):
        source = dict(self.node, id="DER-42", bucket="DERIVED", statement="Concrete witness.")
        target = dict(self.node, status_detail="PRICED_PROOF_OBLIGATION")
        nodes = {"DER-42": source, "OWE-08": target}
        edge = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to",
                "note": "Registers a checked counterexample to the historical statement."}
        review = {"OWE-08": dict(self.review, comparison={
            "dag_id": "DER-42", "statement_sha256": catalogue.sha256(source["statement"]),
            "basis": "priced-obligation-counterexample",
        })}
        counts = catalogue.check_review_comparisons(nodes, [edge], review)
        self.assertEqual(counts["priced-obligation-counterexample"], 1)
        target["status_detail"] = "DISCHARGED_PROOF_OBLIGATION"
        with self.assertRaisesRegex(ValueError, "Checked counterexample changed"):
            catalogue.check_review_comparisons(nodes, [edge], review)

    def test_copied_edge_note_and_target_discharge_name_agree(self):
        source = dict(self.node, id="DER-42", bucket="DERIVED", statement="A ∧ B.")
        target = dict(self.node, statement="Discharged by DER-42. Recovered claim: A.")
        nodes = {"DER-42": source, "OWE-08": target}
        edge = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to", "note": "A ∧ B."}
        self.assertEqual(catalogue.recorded_discharge_pairs(nodes, [edge]), {("DER-42", "OWE-08")})
        target["statement"] = target["statement"].replace("DER-42", "DER-43")
        self.assertEqual(catalogue.recorded_discharge_pairs(nodes, [edge]), set())

    def test_receipt_check_and_historical_correction_are_distinct_comparisons(self):
        source = dict(self.node, id="DER-42", bucket="DERIVED", statement="Concrete witness.",
                      artifacts={"receipt_json": "receipt.json"})
        target = dict(self.node, status_detail="DISCHARGED_PROOF_OBLIGATION",
                      statement="Discharged by DER-42. Recovered claim: A.")
        nodes = {"DER-42": source, "OWE-08": target}
        checked = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to",
                   "note": "DER-42 checks the recovered assertion on the terms in its linked receipt."}
        corrected = dict(checked, note="DER-42 corrects the historical assertion with a pinned-source counterexample.")
        comparison = {"dag_id": "DER-42", "statement_sha256": catalogue.sha256(source["statement"]),
                      "basis": "recorded-correction"}
        reviewed = {"OWE-08": dict(self.review, comparison=comparison)}
        self.assertEqual(catalogue.recorded_discharge_pairs(nodes, [checked]), {("DER-42", "OWE-08")})
        self.assertEqual(catalogue.recorded_discharge_pairs(nodes, [corrected]), set())
        self.assertEqual(catalogue.check_review_comparisons(nodes, [corrected], reviewed)["recorded-correction"], 1)
        with self.assertRaisesRegex(ValueError, "Recorded correction changed"):
            catalogue.check_review_comparisons(nodes, [checked], reviewed)
        source["artifacts"] = {}
        self.assertEqual(catalogue.recorded_discharge_pairs(nodes, [checked]), set())
        with self.assertRaisesRegex(ValueError, "Recorded correction changed"):
            catalogue.check_review_comparisons(nodes, [corrected], reviewed)

    def test_finite_resolution_requires_the_same_registered_claim(self):
        source = dict(self.node, id="DER-42", bucket="DERIVED", statement="A ∧ B.")
        target = dict(self.node, status_detail="DISCHARGED_PROOF_OBLIGATION",
                      statement="Discharged by DER-42. A ∧ B. Historical obligation: Recovered claim: A.")
        nodes = {"DER-42": source, "OWE-08": target}
        edge = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to",
                "note": "Establishes the finite or conditional statement on the documented input terms."}
        review = {"DER-42": self.review}
        included = catalogue.add_identical_obligation_topics(nodes, [edge], review)
        self.assertEqual(included["OWE-08"]["matching_source"], "DER-42")
        target["statement"] = target["statement"].replace("∧", "∨")
        self.assertNotIn("OWE-08", catalogue.add_identical_obligation_topics(nodes, [edge], review))

    def test_asset_roles_stay_independent_of_directory_and_topic(self):
        paths = {
            "atlas/papers/a/OldProof.lean",
            "experiments/a/trial.json",
            "education/c/lesson.md",
            "code/rust/src/stdlib/Cargo.toml",
            "lean4/Math/Family.lean",
        }
        nodes = {"OWE-08": {"artifacts": {"doc_refs": ["education/c/lesson.md"]}}}
        index, _, estate, _, _, folders = catalogue.render_files(
            nodes, paths, reviewed={"OWE-08": self.review}
        )
        by_path = {row["path"]: row for row in rows(estate)}
        self.assertEqual(set(by_path), paths)
        self.assertEqual(rows(index)[0]["artifact_role"], "document_reference")
        self.assertEqual(by_path["education/c/lesson.md"]["linked_reviewed_subjects"], "trace")
        self.assertEqual(by_path["atlas/papers/a/OldProof.lean"]["name_style"], "")
        self.assertEqual(by_path["lean4/Math/Family.lean"]["name_style"], "pascal-case")
        education = next(row for row in rows(folders) if row["path"] == "education")
        self.assertEqual(education["linked_reviewed_subjects"], "trace")
        self.assertEqual(education["referenced_files_below"], "1")

    def test_tfqm_stage_context_is_separate_from_reviewed_subject(self):
        source_node = {"id": "SRC-1", "stage": "FINITE_QM", "statement": "A finite test."}
        sources = {"tfqm": {"repository": "source/repo", "revision": "pinned",
                            "graph": {"stages": ["FINITE_QM"], "nodes": [source_node]}}}
        records = {"tfqm": [{"stage": "FINITE_QM", "topics": ["trace"], "rationale": "Declared stage."}]}
        context = catalogue.source_stage_registry(sources, self.vocabulary, records)
        source = rows(catalogue.render_source_ids(sources, {}, self.vocabulary, context))[0]
        self.assertEqual(source["source_stage_context"], "trace")
        self.assertEqual(source["statement_excerpt"], "A finite test.")
        case = dict(self.node, id="TFQ-1", stage="FINITE_QM", title="Uninformative title",
                    code="UNTAGGED", artifacts={})
        result, _ = catalogue.render_topics(
            {"TFQ-1": case}, self.vocabulary, {}, stage_topics=context["tfqm"],
        )
        item = rows(result)[0]
        self.assertEqual(item["source_stage_context"], "trace")
        self.assertEqual(item["primary"], "")
        self.assertEqual(item["topic_review"], "no-metadata-match")
        records["tfqm"][0]["topics"] = ["absent-vocabulary"]
        with self.assertRaisesRegex(ValueError, "Invalid subjects"):
            catalogue.source_stage_registry(sources, self.vocabulary, records)

    def test_lean_source_binding_tracks_paths_and_digests_without_checking_proofs(self):
        source = "lean4/Some.lean"
        receipt = "dag/derivations/some.json"
        proof_bytes = b"theorem sample : True := trivial\n"
        saved_digest = catalogue.sha256(proof_bytes.decode())
        inventory = [{"module": "Some", "source": source, "receipt": receipt}]
        nodes = {"DER-42": {"artifacts": {"lean_file": source, "receipt_json": receipt}}}
        tracked = {source: "source-blob", receipt: "receipt-blob"}
        blobs = {"source-blob": proof_bytes,
                 "receipt-blob": ('{"source":"lean4/Some.lean","source_sha256":"' + saved_digest + '"}').encode()}
        data, counts = catalogue.render_lean_source_bindings(inventory, nodes, tracked, blobs)
        self.assertEqual(counts["source-path-and-digest-match"], 1)
        self.assertEqual(rows(data)[0]["referencing_dag_ids"], "DER-42")
        blobs["source-blob"] += b"\n"
        _, counts = catalogue.render_lean_source_bindings(inventory, nodes, tracked, blobs)
        self.assertEqual(counts["source-digest-mismatch"], 1)
        blobs["receipt-blob"] = json.dumps({"source": None, "source_sha256": saved_digest}).encode()
        _, counts = catalogue.render_lean_source_bindings(inventory, nodes, tracked, blobs)
        self.assertEqual(counts["source-path-mismatch"], 1)
        _, counts = catalogue.render_lean_source_bindings(inventory, nodes, {}, {})
        self.assertEqual(counts["missing-source-or-receipt"], 1)

    def test_lean_estate_covers_both_roots_and_uses_root_relative_naming(self):
        tracked = {"fm/lean/Math/Thing.lean", "lean4/Legacy/Good.lean",
                   "fm/lean/Math/mixed_case.lean", "fm/lean/README.md"}
        estate, _, _, folders = catalogue.render_estate(tracked, {}, set(), {})
        entries = {r["path"]: r for r in rows(estate)}
        self.assertEqual(set(entries), tracked)
        self.assertEqual({r["estate"] for r in entries.values()}, {"lean"})
        self.assertEqual(entries["fm/lean/Math/Thing.lean"]["name_style"], "pascal-case")
        self.assertEqual(entries["lean4/Legacy/Good.lean"]["name_style"], "pascal-case")
        self.assertEqual(entries["fm/lean/Math/mixed_case.lean"]["name_style"], "mixed-or-other")
        self.assertEqual(entries["fm/lean/README.md"]["name_style"], "")
        self.assertEqual({r["path"]: r["tracked_files_below"] for r in rows(folders)},
                         {"fm/lean": "3", "fm/lean/Math": "2", "lean4": "1", "lean4/Legacy": "1"})

    def test_symlink_digest_and_gitlink_are_excluded_from_proof_sources_in_both_git_modes(self):
        link, executable, submodule = "fm/lean/Link.lean", "fm/lean/Real.lean", "fm/lean/Sub.lean"
        receipt = "dag/derivations/receipt.json"
        metadata = [("120000", "blob", "link-oid", link), ("100755", "blob", "src-oid", executable),
                    ("160000", "commit", "sub-oid", submodule), ("100644", "blob", "rec-oid", receipt)]
        target_name = b"Real.lean"
        blobs = {"src-oid": b"theorem t : True := trivial", "link-oid": target_name,
                 "rec-oid": json.dumps({"source": link, "source_sha256": catalogue.sha256(target_name.decode())}).encode()}
        for rev in ("HEAD", None):
            with self.subTest(rev=rev):
                entries = "".join((f"{mode} {kind} {oid}" if rev else f"{mode} {oid} 0")
                                  + f"\t{name}\0" for mode, kind, oid, name in metadata).encode()
                with patch.object(catalogue, "git", side_effect=[b"{}", entries] if rev else [entries]), \
                     patch.object(Path, "read_text", return_value="{}"):
                    _, tracked, _, regular = catalogue._load_graph_sources(rev)
                self.assertEqual(set(tracked), {link, executable, submodule, receipt})
                self.assertEqual(regular, {executable: "src-oid", receipt: "rec-oid"})
                inventory = [{"module": "Link", "source": link, "receipt": receipt}]
                table, counts = catalogue.render_lean_source_bindings(inventory, {}, regular, blobs)
                self.assertEqual(counts, {"missing-source-or-receipt": 1})
                self.assertEqual(rows(table)[0]["source_sha256_in_git"], "")
                estate, _, _, _ = catalogue.render_estate(set(tracked), {}, set(), {})
                self.assertIn(link, {r["path"] for r in rows(estate)})

    def test_relocated_receipt_requires_exact_bytes_and_same_node_and_source(self):
        old, new = "lean4/Test.lean", "fm/lean/Math/Test.lean"
        receipt = "dag/derivations/test.json"
        paths = {new: "src", receipt: "rec", "dag/derivations/lean_receipt_relocations.json": "route"}
        proof = b"theorem test : True := trivial"
        data = {"src": proof, "rec": json.dumps({"source": old, "source_sha256": catalogue.sha256(proof.decode())}).encode(),
                "route": json.dumps({old: new}).encode()}
        tree = catalogue._CatalogueSourceTree(paths, data)
        placements = catalogue.ContractBindings(tree)
        inventory = [{"module": "Test", "source": old, "receipt": receipt}]
        nodes = {"DER-1": {"artifacts": {"lean_file": old, "receipt_json": receipt}},
                 "DER-2": {"artifacts": {"lean_file": old, "receipt_json": "another-receipt.json"}}}
        for pin_status, artifact_status, estate_status in (
                ("relocated-source-and-digest-match", "verified-relocation", "verified-relocation"),
                ("source-digest-mismatch", "source-digest-mismatch", "no-direct-reference")):
            with self.subTest(pin_status=pin_status):
                table, counts, routes = catalogue._lean_binding_index(inventory, nodes, tree, placements)
                self.assertEqual(counts[pin_status], 1)
                row, = rows(table)
                self.assertEqual((row["registered_source"], row["current_source"], row["source_in_receipt"]),
                                 (old, new, old))
                self.assertEqual(routes, {("DER-1", old): (new, artifact_status)})
                # Even an identical-file relocation for another artifact cannot witness this node's proof.
                refs, _, estate, _, _, _ = catalogue.render_files(nodes, set(paths), {old: new}, lean_placements=routes)
                self.assertEqual({(r["dag_ids"], r["resolution"]) for r in rows(refs) if r["path"] == old},
                                 {("DER-1", artifact_status), ("DER-2", "missing-from-tree")})
                self.assertEqual(next(r for r in rows(estate) if r["path"] == new)["dag_registration"], estate_status)
                data["src"] += b"!"

    def test_subject_view_keeps_subject_roles_and_implementation_roles_separate(self):
        source = "lean4/Some.lean"
        body = "code/rust/src/observer.rs"
        check = "code/rust/tests/observer.rs"
        node = dict(self.node, artifacts={"lean_file": source, "rust_modules": [body], "rust_checks": [check]})
        vocabulary = {
            "trace": {"system": "MSC2020", "code": "68Q45", "label": "Formal languages and automata"},
            "logic": {"system": "MSC2020", "code": "03B", "label": "General logic"},
        }
        review = dict(self.review, secondary=["logic"])
        table = rows(catalogue.render_subject_claims({"OWE-08": node}, vocabulary, {"OWE-08": review}))
        by_key = {row["subject_key"]: row for row in table}
        self.assertEqual(by_key["trace"]["subject_role"], "primary")
        self.assertEqual(by_key["logic"]["subject_role"], "secondary")
        self.assertEqual(by_key["trace"]["descriptive_derivation_stem"], "owe_08_trace_ambiguity")
        self.assertEqual(by_key["trace"]["lean_sources"], source)
        self.assertEqual(by_key["trace"]["rust_sources"], body)
        self.assertEqual(by_key["trace"]["rust_checks"], check)
        self.assertEqual(by_key["trace"]["status_detail"], "OPEN_PROOF_OBLIGATION")

    def test_recorded_discharge_comparison_requires_both_status_and_edge(self):
        source = dict(self.node, id="DER-14801", statement="A bundled reconstruction.", bucket="DERIVED")
        target = dict(self.node, id="OWE-18", status_detail="DISCHARGED_PROOF_OBLIGATION")
        edge = {"from": "DER-14801", "to": "OWE-18", "kind": "extends_to",
                "note": "Discharges the original obligation."}
        compared = {
            "dag_id": "DER-14801",
            "statement_sha256": catalogue.sha256(source["statement"]),
            "edge_note_sha256": catalogue.sha256(edge["note"]),
            "basis": "recorded-discharge",
        }
        nodes = {"DER-14801": source, "OWE-18": target}
        reviews = {"OWE-18": dict(self.review, comparison=compared)}
        result = catalogue.check_review_comparisons(nodes, [edge], reviews)
        self.assertEqual(result["recorded-discharge"], 1)
        table, counts = catalogue.render_topics(nodes, self.vocabulary, reviews)
        row = next(row for row in rows(table) if row["dag_id"] == "OWE-18")
        self.assertEqual(row["reviewed_against"], "DER-14801")
        self.assertEqual(row["review_comparison"], "recorded-discharge")
        self.assertEqual(row["matching_subject_source"], "")
        self.assertEqual(counts["statement-reviewed"], 1)
        with self.assertRaisesRegex(ValueError, "Recorded discharge changed"):
            catalogue.check_review_comparisons(nodes, [dict(edge, kind="motivates_bridge")], reviews)
        # Changing the edge note without renewing edge_note_sha256 must fail even when still affirmative.
        terminal_edge = dict(edge, note="Discharges OWE-18.")
        with self.assertRaisesRegex(ValueError, "Recorded discharge changed"):
            catalogue.check_review_comparisons(nodes, [terminal_edge], reviews)
        terminal_reviews = {"OWE-18": dict(self.review, comparison=dict(
            compared, edge_note_sha256=catalogue.sha256(terminal_edge["note"])
        ))}
        self.assertEqual(
            catalogue.check_review_comparisons(nodes, [terminal_edge], terminal_reviews)["recorded-discharge"], 1
        )
        # Denials, conditional promises, mismatched IDs, and non-discharge prose must fail
        # is_affirmative_discharge_note, recorded_discharge_pairs, and check_review_comparisons
        # (even if edge_note_sha256 matches).
        target["statement"] = "Discharged constructively by DER-14801 (SomeModule). Original obligation."
        for bad_note in (
            "Discharges no obligation.",
            "DER-14801 discharges OWE-99999.",
            "Discharges OWE-18 if an additional theorem is later proved.",
            "Discharges OWE-18 unless a counterexample exists.",
            "Discharges the target on its recorded terms if X holds.",
            "Constructively discharges OWE-18 if later proved, retiring foo_terms on R4.",
            "Constructively discharges OWE-99999 via closureEval, retiring foo_terms on R4.",
            "DER-14801 discharges unknown_theorem.",
            "A scoped check. Discharged by DER-14801.",
            "Neither result discharges the other. Discharged by DER-14801.",
            "Neither result discharges the other.",
            "DER-14801 never discharges OWE-18.",
            "If an additional theorem is proved, DER-14801 discharges OWE-18.",
            "See also.",
            "Discharged by DER-43.",
            "Discharges OWE-99.",
            (
                "the box-and-cocycle weak duality for the L1 gauge objective sits beside "
                "this LP inequality-form weak duality; cited, not imported, and neither discharges the other."
            ),
        ):
            with self.subTest(bad_note=bad_note):
                self.assertFalse(catalogue.is_affirmative_discharge_note("DER-14801", "OWE-18", bad_note))
                bad_edge = dict(edge, note=bad_note)
                self.assertEqual(catalogue.recorded_discharge_pairs(nodes, [bad_edge]), set())
                bad_reviews = {"OWE-18": dict(self.review, comparison=dict(
                    compared, edge_note_sha256=catalogue.sha256(bad_note)
                ))}
                with self.assertRaisesRegex(ValueError, "Recorded discharge changed"):
                    catalogue.check_review_comparisons(nodes, [bad_edge], bad_reviews)
        source["statement"] = "A different reconstruction."
        with self.assertRaisesRegex(ValueError, "Compared statement changed"):
            catalogue.check_review_comparisons(nodes, [edge], reviews)

    def test_live_inherited_edge_mutations_fail_closed(self):
        graph = json.loads((Path(catalogue.ROOT) / "dag/derivation_dag.json").read_text(encoding="utf-8"))
        nodes = catalogue.keyed(graph["nodes"], "id")
        reviews = catalogue.keyed(
            json.loads((Path(catalogue.HERE) / "reviews.json").read_text(encoding="utf-8")), "dag_id"
        )
        inherited_records = catalogue.keyed(
            json.loads((Path(catalogue.HERE) / "inherited_discharges.json").read_text(encoding="utf-8")),
            "dag_id",
        )
        for bad_note in (
            "Discharges no obligation.",
            "DER-33665 discharges OWE-99999.",
            "Discharges OWE-3665 if an additional theorem is later proved.",
        ):
            with self.subTest(bad_note=bad_note):
                self.assertFalse(
                    catalogue.is_affirmative_discharge_note("DER-33665", "OWE-3665", bad_note)
                )
                mutated_edges = [
                    dict(edge, note=bad_note)
                    if (edge["kind"] == "extends_to"
                        and edge["from"] == "DER-33665"
                        and edge["to"] == "OWE-3665")
                    else edge
                    for edge in graph["edges"]
                ]
                extended = catalogue.add_identical_obligation_topics(nodes, mutated_edges, reviews)
                self.assertNotIn("OWE-3665", extended)
                with self.assertRaisesRegex(
                    ValueError, "Inherited discharge changed for OWE-3665: DER-33665"
                ):
                    catalogue.check_inherited_discharges(
                        nodes, mutated_edges, reviews, inherited_records
                    )

    def test_named_contract_discharge_requires_registered_theorems_and_target_link(self):
        artifact = {"lean_file": "lean4/Some.lean", "lean_module": "Some",
                    "lean_theorems": ["first", "second"]}
        source = dict(self.node, id="DER-42", statement="Scoped result.",
                      bucket="DERIVED", artifacts=artifact)
        target = dict(self.node, status_detail="DISCHARGED_PROOF_OBLIGATION",
                      statement="Original obligation. Discharged by DER-42.")
        edge = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to",
                "note": "DER-42 supplies first, second."}
        comparison = {"dag_id": "DER-42", "statement_sha256": catalogue.sha256(source["statement"]),
                      "edge_note_sha256": catalogue.sha256(edge["note"]),
                      "basis": "recorded-discharge"}
        nodes = {"DER-42": source, "OWE-08": target}
        reviews = {"OWE-08": dict(self.review, comparison=comparison)}
        self.assertEqual(catalogue.check_review_comparisons(nodes, [edge], reviews)["recorded-discharge"], 1)
        absent_edge = dict(edge, note="DER-42 supplies first, absent.")
        absent_reviews = {"OWE-08": dict(self.review, comparison=dict(
            comparison, edge_note_sha256=catalogue.sha256(absent_edge["note"])
        ))}
        with self.assertRaisesRegex(ValueError, "Recorded discharge changed"):
            catalogue.check_review_comparisons(nodes, [absent_edge], absent_reviews)
        target["statement"] = "Original obligation. Discharged by DER-43."
        with self.assertRaisesRegex(ValueError, "Recorded discharge changed"):
            catalogue.check_review_comparisons(nodes, [edge], reviews)

    def test_shared_lean_comparison_requires_all_registered_declarations(self):
        artifact = {"lean_file": "lean4/Some.lean", "lean_module": "Some",
                    "lean_theorems": ["first", "second"]}
        source = dict(self.node, id="DER-42", statement="The full package.", artifacts=artifact)
        target = dict(self.node, id="TFQ-1", artifacts=dict(artifact, lean_theorems=["second", "first"]))
        nodes = {"DER-42": source, "TFQ-1": target}
        comparison = {"dag_id": "DER-42", "statement_sha256": catalogue.sha256(source["statement"]),
                      "basis": "shared-lean-declarations"}
        review = {"TFQ-1": dict(self.review, comparison=comparison)}
        self.assertEqual(catalogue.check_review_comparisons(nodes, [], review)["shared-lean-declarations"], 1)
        target["artifacts"]["lean_theorems"] = ["first"]
        with self.assertRaisesRegex(ValueError, "Shared Lean registration changed"):
            catalogue.check_review_comparisons(nodes, [], review)

    def test_original_host_replay_preserves_the_open_obligation(self):
        source = dict(self.node, id="DER-42", statement="Original-host replay.", bucket="DERIVED")
        target = dict(self.node, status_detail="OPEN_PROOF_OBLIGATION")
        edge = {"from": "DER-42", "to": "OWE-08", "kind": "extends_to",
                "note": "Registers the kernel replay on the original classical terms. The native obligation retains its stricter dependency policy."}
        compared = {"dag_id": "DER-42", "statement_sha256": catalogue.sha256(source["statement"]),
                    "basis": "original-host-replay"}
        nodes = {"DER-42": source, "OWE-08": target}
        reviews = {"OWE-08": dict(self.review, comparison=compared)}
        for note in (
            edge["note"],
            "Original-host proof registered at DER-42. Native Lean discharge remains open.",
            "Original-host Lean proof registered at DER-42. Native Lean discharge remains open.",
        ):
            with self.subTest(note=note):
                result = catalogue.check_review_comparisons(nodes, [dict(edge, note=note)], reviews)
                self.assertEqual(result["original-host-replay"], 1)
        for note in (
            "Discharges the original obligation.",
            "Original-host Lean proof registered at DER-43. Native Lean discharge remains open.",
        ):
            with self.subTest(note=note):
                with self.assertRaisesRegex(ValueError, "Original-host replay changed"):
                    catalogue.check_review_comparisons(nodes, [dict(edge, note=note)], reviews)
        target["status_detail"] = "DISCHARGED_PROOF_OBLIGATION"
        with self.assertRaisesRegex(ValueError, "Original-host replay changed"):
            catalogue.check_review_comparisons(nodes, [edge], reviews)

    def test_generated_tables_equal_live_inputs(self):
        for name, contents in catalogue.catalogue_outputs(None).items():
            with self.subTest(name=name):
                indexed = (Path(catalogue.HERE) / name).read_text(encoding="utf-8")
                self.assertTrue(indexed == contents, f"Regenerate {name}")


if __name__ == "__main__":
    unittest.main()
