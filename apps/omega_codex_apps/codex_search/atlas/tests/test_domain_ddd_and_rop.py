"""Unit tests for ROP Result/Refusal monad and DDD Value Objects / Aggregates."""

from __future__ import annotations

import hashlib
import unittest

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import (
    ClaimId,
    ExportSummary,
    LineSpan,
    ResultCard,
    Sha256Digest,
    SnapshotRevision,
    SubjectClassification,
    Terms,
    TokenBudget,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result, sequence, traverse
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    parse_atlas_relocations_tsv,
    parse_subject_taxonomy,
    resolve_evidence_state,
)


class RopMonadTests(unittest.TestCase):
    def test_ok_err_isinstance_and_combinators(self) -> None:
        ok = Ok(10)
        err: Result[int, Refusal] = Err(Refusal(AtlasErrorCode.INVALID_LIMIT, "negative limit"))
        self.assertIsInstance(ok, Result)
        self.assertIsInstance(err, Result)
        self.assertTrue(ok.is_ok and not ok.is_err)
        self.assertTrue(err.is_err and not err.is_ok)

        self.assertEqual(ok.map(lambda x: x + 5).unwrap(), 15)
        self.assertEqual(ok.bind(lambda x: Ok(x * 2)).unwrap(), 20)
        self.assertEqual(err.map(lambda x: x + 5), err)
        self.assertEqual(err.unwrap_or(99), 99)
        self.assertEqual(err.recover(lambda _: Ok(42)).unwrap(), 42)
        with self.assertRaises(ValueError):
            ok.unwrap_err()
        with self.assertRaises(ValueError):
            err.unwrap()

    def test_sequence_and_traverse_short_circuit(self) -> None:
        self.assertEqual(sequence([Ok(1), Ok(2), Ok(3)]), Ok((1, 2, 3)))
        refusal = Refusal(AtlasErrorCode.VALIDATION_ERROR, "boom")
        self.assertEqual(sequence([Ok(1), Err(refusal), Ok(3)]), Err(refusal))
        self.assertEqual(traverse(["DER-1", "OWE-2"], ClaimId.parse).map(lambda items: [i.raw for i in items]), Ok(["DER-01", "OWE-02"]))

    def test_refusal_equality_hash_and_nfc(self) -> None:
        r1 = Refusal(AtlasErrorCode.INVALID_REVISION, "  bad rev  ", locus="snapshot", details=(("b", "2"), ("a", "1")))
        r2 = Refusal("INVALID_REVISION", "bad rev", locus="snapshot", details=(("a", "1"), ("b", "2")))
        self.assertEqual(r1, r2)
        self.assertEqual(hash(r1), hash(r2))
        self.assertEqual(r1.to_dict()["details"], {"a": "1", "b": "2"})


class DomainValueObjectTests(unittest.TestCase):
    def test_claim_id_normalization_and_refusal(self) -> None:
        self.assertEqual(ClaimId.parse("der_5").unwrap().raw, "DER-05")
        self.assertEqual(ClaimId.parse("OWE-20").unwrap().raw, "OWE-20")
        self.assertEqual(ClaimId.parse("tfq-1").unwrap().raw, "TFQ-1")
        bad = ClaimId.parse("NOT-A-CLAIM")
        self.assertTrue(bad.is_err)
        self.assertEqual(bad.unwrap_err().code, AtlasErrorCode.INVALID_IDENTIFIER)

    def test_snapshot_revision_rejects_sql_wildcards(self) -> None:
        self.assertEqual(SnapshotRevision.parse("deadbeef").unwrap().value, "deadbeef")
        for bad in ("%", "____", "aaaa%", "ab", "xyz1234"):
            res = SnapshotRevision.parse(bad)
            self.assertTrue(res.is_err)
            self.assertEqual(res.unwrap_err().code, AtlasErrorCode.INVALID_REVISION)

    def test_line_span_and_token_budget_reject_booleans_and_out_of_bounds(self) -> None:
        self.assertTrue(LineSpan.create(5, 4).is_err)
        self.assertTrue(LineSpan.create(1, 10, total_lines=8).is_err)
        self.assertEqual(LineSpan.create(2, 6, total_lines=8).unwrap().as_list(), [2, 6])

        self.assertTrue(TokenBudget.create(True).is_err)
        self.assertTrue(TokenBudget.create(0).is_err)
        self.assertTrue(TokenBudget.create(4001, max_budget=4000).is_err)
        self.assertEqual(TokenBudget.create(3000, max_budget=4000).unwrap().limit, 3000)

    def test_terms_and_export_summary_validation(self) -> None:
        t = Terms.from_iterable(["a", "b", "a", "c"])
        self.assertEqual(t.to_list(), ["a", "b", "c"])
        self.assertTrue(t.contains_all(["a", "c"]))

        digest = Sha256Digest.of_bytes(b"payload").value
        summary = {
            "snapshot_revision": "abcd1234",
            "declared_input_scope": "test",
            "total_result_cards": 1,
            "total_exported_sections": 2,
            "total_exported_chunks": 3,
            "manifest_rows": 4,
            "result_cards_jsonl_sha256": digest,
            "sections_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
            "chunks_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
            "manifest_jsonl_sha256": hashlib.sha256(b"").hexdigest(),
        }
        self.assertTrue(ExportSummary.from_dict(summary).is_ok)
        bad_bool = {**summary, "total_result_cards": True}
        self.assertEqual(ExportSummary.from_dict(bad_bool).unwrap_err().code, AtlasErrorCode.EXPORT_ROW_COUNT_MISMATCH)

    def test_result_card_queue_and_warnings(self) -> None:
        card = ResultCard.from_dict(
            {
                "result_id": "DER-99",
                "code": "DER-99",
                "bucket": "DERIVED",
                "status_detail": "DERIVED",
                "effective_status": "ESTABLISHED",
                "holds_on": ["t1"],
                "defines_terms": [],
                "evidence_state": {
                    "lean_source_present": True,
                    "lean_receipt_present": False,
                    "lean_receipt_verified": False,
                    "rust_check_registered": False,
                    "rust_current_receipt": False,
                    "missing_registered_rust_paths": [],
                    "gated_execution_summary": "NONE",
                },
            }
        )
        self.assertEqual(card.classify_work_queue().as_tuple(), ("Q1", "lean_source_without_receipt"))
        self.assertTrue(any("neither a verified Lean 4 receipt" in w for w in card.missing_evidence_warnings()))

    def test_subject_taxonomy_parsing_matching_and_relocations(self) -> None:
        vocab = [
            {"key": "automata", "system": "MSC2020", "code": "68Q45", "label": "Formal languages and automata"},
            {"key": "quantum-channels", "system": "PhySH", "code": "Quantum channels", "label": "Quantum channels"},
        ]
        tsv = (
            "dag_id\ttitle\tbucket\tstatus_detail\tdag_layer\tsource_stage\tsource_stage_context\t"
            "supplies_terms_edges_out\tclaim_role\trole_basis\ttopic_review\tprimary\tsecondary\t"
            "title_matches\tcode_matches\tlean_module_stem_matches\tdescriptive_slug\tmatching_subject_source\t"
            "reviewed_against\treview_comparison\trationale\n"
            "DER-39\tBehavioral Quotient\tDERIVED\tLEAN4_AND_RUST_VERIFIED\t4_TEST\t\t\t0\t"
            "characterization\tstatement-review\tstatement-reviewed\tautomata\tquantum-channels\t"
            "automata\t\t\tbehavioral-quotient\t\t\t\tQuotient state characterization.\n"
        )
        parsed = parse_subject_taxonomy(tsv, vocab)
        self.assertIn("DER-39", parsed)
        tax = parsed["DER-39"]
        self.assertIsInstance(tax, SubjectClassification)
        self.assertEqual(tax.primary_subject.code, "68Q45")
        self.assertEqual(tax.secondary_subjects[0].key, "quantum-channels")
        self.assertTrue(tax.matches_subject("68Q45"))
        self.assertTrue(tax.matches_subject("68Q"))
        self.assertTrue(tax.matches_subject("MSC2020 68Q45"))
        self.assertTrue(tax.matches_subject("quantum-channels"))
        self.assertTrue(tax.matches_subject("behavioral-quotient"))
        self.assertFalse(tax.matches_subject("03B35"))
        self.assertIn("68Q45", tax.fts_text())
        self.assertIn("MSC2020 68Q45", tax.compact_dict()["primary"])

        reloc_tsv = (
            "registered_path\tcurrent_path\tmove_commit\tidentical_git_blob\n"
            "atlas/der_16200.md\tdag/derivations/08_spine/atlas_summaries/der_16200.md\tabc\t" + ("a" * 40) + "\n"
            "atlas/tampered.md\tdag/derivations/08_spine/atlas_summaries/tampered.md\tabc\t" + ("b" * 40) + "\n"
            "atlas/blank_hash.md\tdag/derivations/08_spine/atlas_summaries/blank_hash.md\tabc\t\n"
            "atlas/bad_hex.md\tdag/derivations/08_spine/atlas_summaries/bad_hex.md\tabc\tnot-a-valid-40-hex-oid\n"
        )
        tracked = {
            "dag/derivations/08_spine/atlas_summaries/der_16200.md",
            "dag/derivations/08_spine/atlas_summaries/tampered.md",
            "dag/derivations/08_spine/atlas_summaries/blank_hash.md",
            "dag/derivations/08_spine/atlas_summaries/bad_hex.md",
        }
        oids = {
            "dag/derivations/08_spine/atlas_summaries/der_16200.md": "a" * 40,
            "dag/derivations/08_spine/atlas_summaries/tampered.md": "c" * 40,
            "dag/derivations/08_spine/atlas_summaries/blank_hash.md": "d" * 40,
            "dag/derivations/08_spine/atlas_summaries/bad_hex.md": "e" * 40,
        }
        relocs = parse_atlas_relocations_tsv(reloc_tsv, tracked_set=tracked, git_blob_oid_hex=oids.__getitem__)
        self.assertEqual(relocs, {"atlas/der_16200.md": "dag/derivations/08_spine/atlas_summaries/der_16200.md"})

        no_hash_col_tsv = (
            "registered_path\tcurrent_path\tmove_commit\n"
            "atlas/der_16200.md\tdag/derivations/08_spine/atlas_summaries/der_16200.md\tabc\n"
        )
        self.assertEqual(
            parse_atlas_relocations_tsv(no_hash_col_tsv, tracked_set=tracked, git_blob_oid_hex=oids.__getitem__),
            {},
        )

        ev = resolve_evidence_state(
            nid="DER-16200",
            nodes_by_id={
                "DER-16200": {
                    "artifacts": {
                        "doc_refs": [
                            "atlas/der_16200.md",
                            "atlas/tampered.md",
                            "atlas/blank_hash.md",
                            "atlas/bad_hex.md",
                        ]
                    }
                }
            },
            audit_by_id={},
            in_edges={},
            tracked_set=tracked,
            reloc_map=relocs,
            git_json_loader=lambda _: None,
            source_digest=lambda _: "",
        )
        self.assertTrue(ev.prose_referenced)
        self.assertEqual(ev.existing_doc_refs, ("dag/derivations/08_spine/atlas_summaries/der_16200.md",))


if __name__ == "__main__":
    unittest.main()
