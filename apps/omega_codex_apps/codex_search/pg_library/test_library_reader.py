"""Tests for the read-only omega_library reader.

The pure tests need no database. The live tests run against LOCAL_POSTGRES_URI
and are skipped with a stated reason when no URI or no psycopg is available.
"""

from __future__ import annotations

import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models.identifiers import packet_wire_size
from omega_engine_applications.omega_codex_apps.codex_search.pg_library import library_reader as lr


def _hit(span_id: str, book: int, **lanes: float) -> lr.Hit:
    return lr.Hit(
        span_id=span_id,
        book=book,
        title=f"Work {book}",
        filename=f"F00-R00-S00-B{book:06d}_work.md",
        call_number=f"00.00.00.{book:06d}",
        line_start=1,
        line_end=9,
        lanes=dict(lanes),
    )


def _body(n_words: int, tag: str = "w") -> str:
    return " ".join(f"{tag}{i}" for i in range(n_words))


class FuseRrfTests(unittest.TestCase):
    def test_span_in_both_lanes_outranks_single_lane_spans(self) -> None:
        lanes = {
            "semantic": [_hit("1:0", 1, semantic_distance=0.1), _hit("2:0", 2, semantic_distance=0.2)],
            "lexical": [_hit("3:0", 3, lexical_score=0.9), _hit("2:0", 2, lexical_score=0.5)],
        }
        fused = lr.fuse_rrf(lanes, limit=10)
        self.assertEqual(fused[0].span_id, "2:0")
        self.assertAlmostEqual(fused[0].rrf, 1 / 62 + 1 / 62)
        self.assertEqual(fused[0].lanes["semantic_rank"], 2.0)
        self.assertEqual(fused[0].lanes["lexical_rank"], 2.0)
        self.assertIn("semantic_distance", fused[0].lanes)
        self.assertIn("lexical_score", fused[0].lanes)

    def test_ties_break_on_span_id_and_limit_applies(self) -> None:
        lanes = {"semantic": [_hit("9:0", 9)], "lexical": [_hit("1:0", 1)]}
        fused = lr.fuse_rrf(lanes, limit=1)
        self.assertEqual([h.span_id for h in fused], ["1:0"])

    def test_empty_lanes_give_empty_result(self) -> None:
        self.assertEqual(lr.fuse_rrf({"semantic": [], "lexical": []}, limit=5), [])


class AssemblePacketTests(unittest.TestCase):
    def test_packet_never_exceeds_budget_and_reports_wire_size(self) -> None:
        hits = [_hit(f"{b}:0", b) for b in range(1, 11)]
        bodies = {h.span_id: _body(320, f"b{h.book}x") for h in hits}
        for budget in (400, 1000, 3000, 8000):
            packet = lr.assemble_packet("q", hits, bodies, token_budget=budget)
            self.assertLessEqual(packet["estimated_tokens_used"], budget)
            self.assertEqual(packet["estimated_tokens_used"], packet_wire_size(packet))
            accounted = len(packet["passages"]) + packet["omitted_count"]
            self.assertEqual(accounted, len(hits))

    def test_large_budget_keeps_every_passage_whole_in_rank_order(self) -> None:
        hits = [_hit("1:0", 1), _hit("2:0", 2)]
        bodies = {"1:0": _body(50, "a"), "2:0": _body(50, "b")}
        packet = lr.assemble_packet("q", hits, bodies, token_budget=8000)
        self.assertEqual([p["span_id"] for p in packet["passages"]], ["1:0", "2:0"])
        self.assertEqual([p["rank"] for p in packet["passages"]], [1, 2])
        self.assertFalse(any(p["truncated"] for p in packet["passages"]))
        self.assertEqual(packet["passages"][0]["text"], bodies["1:0"])
        self.assertEqual(packet["omitted_count"], 0)
        self.assertEqual(packet["authority_effect"], "None")

    def test_tight_budget_truncates_to_a_word_prefix(self) -> None:
        hits = [_hit("1:0", 1)]
        body = _body(2000, "t")
        packet = lr.assemble_packet("q", hits, {"1:0": body}, token_budget=600)
        self.assertEqual(len(packet["passages"]), 1)
        passage = packet["passages"][0]
        self.assertTrue(passage["truncated"])
        prefix = passage["text"].removesuffix(" …")
        self.assertTrue(body.startswith(prefix))
        self.assertGreaterEqual(len(prefix.split()), lr.MIN_EXCERPT_WORDS)

    def test_per_book_cap_and_missing_body_are_named_omissions(self) -> None:
        hits = [_hit("1:0", 1), _hit("1:1", 1), _hit("1:2", 1), _hit("2:0", 2)]
        bodies = {"1:0": "a b c", "1:1": "d e f", "1:2": "g h i"}
        packet = lr.assemble_packet("q", hits, bodies, token_budget=3000, max_spans_per_book=2)
        self.assertEqual([p["span_id"] for p in packet["passages"]], ["1:0", "1:1"])
        reasons = {o["span_id"]: o["reason"] for o in packet["omitted"]}
        self.assertEqual(reasons, {"1:2": "per_book_cap", "2:0": "body_missing"})
        self.assertEqual(packet["omitted_count"], 2)

    def test_budget_outside_range_is_refused(self) -> None:
        for bad in (0, lr.MIN_TOKEN_BUDGET - 1, lr.MAX_TOKEN_BUDGET + 1):
            with self.assertRaises(lr.LibraryReaderError):
                lr.assemble_packet("q", [], {}, token_budget=bad)
        with self.assertRaises(lr.LibraryReaderError):
            lr.assemble_packet("q", [], {}, token_budget=True)  # bool is not an int budget

    def test_empty_hits_give_header_only_packet(self) -> None:
        packet = lr.assemble_packet("q", [], {}, token_budget=lr.MIN_TOKEN_BUDGET)
        self.assertEqual(packet["passages"], [])
        self.assertEqual(packet["omitted_count"], 0)
        self.assertLessEqual(packet["estimated_tokens_used"], lr.MIN_TOKEN_BUDGET)

    def test_packet_is_json_serializable_with_unicode(self) -> None:
        hits = [_hit("1:0", 1)]
        packet = lr.assemble_packet("Λ lift", hits, {"1:0": "∞-topoi Λ ⊗ ∂"}, token_budget=1000)
        round_trip = json.loads(json.dumps(packet, ensure_ascii=False))
        self.assertEqual(round_trip["passages"][0]["text"], "∞-topoi Λ ⊗ ∂")


class InputValidationTests(unittest.TestCase):
    def test_floor_codes_are_normalized_and_validated(self) -> None:
        self.assertEqual(lr._normalize_floors(["4", "04", "2"]), ["02", "04"])
        self.assertIsNone(lr._normalize_floors(None))
        self.assertIsNone(lr._normalize_floors(["", "  "]))
        for bad in (["x"], ["123"], ["4; DROP"]):
            with self.assertRaises(lr.LibraryReaderError):
                lr._normalize_floors(bad)

    def test_search_refuses_empty_query_before_connecting(self) -> None:
        with self.assertRaises(lr.LibraryReaderError):
            lr.search("   ", uri="postgresql://unused@127.0.0.1:1/none")
        with self.assertRaises(lr.LibraryReaderError):
            lr.search("q", lexical=False, semantic=False, uri="postgresql://unused@127.0.0.1:1/none")
        with self.assertRaises(lr.LibraryReaderError):
            lr.search("q", limit=0, uri="postgresql://unused@127.0.0.1:1/none")


class UriResolutionTests(unittest.TestCase):
    def test_worktree_git_file_points_to_main_checkout_env(self) -> None:
        with TemporaryDirectory() as tmp:
            main = Path(tmp) / "main"
            worktree = Path(tmp) / "wt"
            (main / ".git" / "worktrees" / "wt").mkdir(parents=True)
            worktree.mkdir()
            (worktree / ".git").write_text(
                f"gitdir: {(main / '.git' / 'worktrees' / 'wt').as_posix()}\n", encoding="utf-8"
            )
            candidates = lr._env_candidates(worktree)
            self.assertIn(worktree / ".env", candidates)
            self.assertIn(main / ".env", candidates)

    def test_explicit_uri_wins(self) -> None:
        self.assertEqual(lr.resolve_uri("  postgresql://x@h/db "), "postgresql://x@h/db")


def _live_uri() -> str | None:
    try:
        import psycopg  # noqa: F401
    except ImportError:
        return None
    try:
        return lr.resolve_uri()
    except lr.LibraryReaderError:
        return None


LIVE_URI = _live_uri()


@unittest.skipUnless(LIVE_URI, "LOCAL_POSTGRES_URI not resolvable or psycopg missing")
class LiveReadOnlyTests(unittest.TestCase):
    def test_session_refuses_writes(self) -> None:
        import psycopg

        with lr.connect_read_only(LIVE_URI) as conn:
            with self.assertRaises(psycopg.errors.ReadOnlySqlTransaction):
                conn.execute("CREATE TEMP TABLE reader_write_probe (x int)")

    def test_census_matches_catalog_model(self) -> None:
        out = lr.census(uri=LIVE_URI)
        self.assertEqual(out["model"], lr.PINNED_MODEL)
        self.assertGreater(out["works"], 0)
        self.assertLessEqual(out["embeddings"], out["texts"])

    def test_lexical_packet_cites_spans_that_read_back_exactly(self) -> None:
        with lr.connect_read_only(LIVE_URI) as conn:
            found = lr.search("operad", limit=3, candidate_pool=10, semantic=False, conn=conn)
            self.assertTrue(found["hits"], "lexical lane returned nothing for 'operad'")
            bodies = lr.fetch_bodies(conn, [h.span_id for h in found["hits"]])
        packet = lr.assemble_packet("operad", found["hits"], bodies, token_budget=8000)
        first = packet["passages"][0]
        read = lr.read_span(first["span_id"], neighbors=1, uri=LIVE_URI)
        anchor = [s for s in read["spans"] if s["span_id"] == first["span_id"]]
        self.assertEqual(len(anchor), 1)
        self.assertEqual(anchor[0]["text"], first["text"])
        self.assertEqual(read["work"]["lib_id"], first["lib_id"])
        self.assertIn("operad", first["text"].lower())

    def test_unknown_span_and_work_are_typed_refusals(self) -> None:
        with self.assertRaises(lr.LibraryReaderError):
            lr.read_span("0:0", uri=LIVE_URI)
        with self.assertRaises(lr.LibraryReaderError):
            lr.get_work("no-such-work-name.md", uri=LIVE_URI)


if __name__ == "__main__":
    unittest.main()
