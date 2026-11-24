"""Unit tests for ROP Result/Refusal monad and DDD Value Objects / Aggregates."""

from __future__ import annotations

import hashlib
import unittest

from apps.codex_search.atlas.domain.models import (
    ClaimId,
    ExportSummary,
    LineSpan,
    ResultCard,
    Sha256Digest,
    SnapshotRevision,
    Terms,
    TokenBudget,
)
from apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result, sequence, traverse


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


if __name__ == "__main__":
    unittest.main()
