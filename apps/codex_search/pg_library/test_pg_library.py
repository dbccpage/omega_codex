"""Tests for PostgreSQL 19 Pattern-2 (`halfvec` + binary HNSW + GIN FTS) `omega_library`."""

from __future__ import annotations

import os
import secrets
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import MagicMock, patch

from dotenv import load_dotenv

from apps.codex_search.pg_library import cli as pg_cli
from apps.codex_search.pg_library import ingest as pg_lib

REPO_ROOT = Path(__file__).resolve().parents[3]


def _load_local_pg_uri() -> str:
    env_path = REPO_ROOT / ".env"
    if env_path.is_file():
        load_dotenv(env_path, override=False)
    for key in ("OMEGA_TEST_LOCAL_POSTGRES_URI", "LOCAL_POSTGRES_URI"):
        val = os.environ.get(key, "").strip()
        if val:
            return val
    return ""


class PgLibraryUnitTests(unittest.TestCase):
    def test_normalize_pg_uri_encodes_unescaped_password_chars_idempotently(self) -> None:
        raw = "postgresql://postgres:p@ss?w/ord#1@127.0.0.1:5432/omega_codex"
        enc = pg_lib.normalize_pg_uri(raw)
        self.assertEqual(enc, "postgresql://postgres:p%40ss%3Fw%2Ford%231@127.0.0.1:5432/omega_codex")
        self.assertEqual(pg_lib.normalize_pg_uri(enc), enc)

        with_query_at = "postgresql://postgres:pw123@127.0.0.1:5432/omega_codex?application_name=agent@example.com"
        self.assertEqual(pg_lib.normalize_pg_uri(with_query_at), with_query_at)
        try:
            from psycopg.conninfo import conninfo_to_dict

            parsed = conninfo_to_dict(pg_lib.normalize_pg_uri(with_query_at))
            self.assertEqual(parsed["host"], "127.0.0.1")
            self.assertEqual(parsed["dbname"], "omega_codex")
            self.assertEqual(parsed["application_name"], "agent@example.com")
        except ImportError:
            pass

    def test_nvidia_and_openai_adapters_batch_size_token_cap_and_payload(self) -> None:
        seen_calls: list[dict[str, object]] = []

        class _FakeClient:
            def __init__(self, **kwargs: object) -> None:
                self.init_kwargs = kwargs
                self.embeddings = self

            def create(self, **kwargs: object) -> SimpleNamespace:
                seen_calls.append({"init": self.init_kwargs, "req": kwargs})
                items = kwargs["input"]
                return SimpleNamespace(
                    data=[SimpleNamespace(index=i, embedding=[0.01] * 384) for i in range(len(items))]  # type: ignore[arg-type]
                )

        fake_openai_mod = SimpleNamespace(OpenAI=_FakeClient)
        with patch.dict("sys.modules", {"openai": fake_openai_mod}):
            with self.assertRaisesRegex(ValueError, "incompatible"):
                pg_lib.embed_texts_with_provider(
                    ["hello"],
                    provider="nvidia",
                    model_name="text-embedding-3-small",
                    api_key="nvapi-test",
                )

            # Batch by count (batch_size=2 over 5 texts -> 3 API calls: 2, 2, 1)
            vecs, _ = pg_lib.embed_texts_with_provider(
                ["a", "b", "c", "d", "e"],
                provider="nvidia",
                batch_size=2,
                api_key="nvapi-test",
                input_type="query",
            )
            self.assertEqual(len(vecs), 5)
            self.assertEqual(len(seen_calls), 3)
            first_init = seen_calls[0]["init"]
            first_req = seen_calls[0]["req"]
            self.assertEqual(first_init["base_url"], pg_lib.DEFAULT_NVIDIA_BASE_URL)  # type: ignore[index]
            self.assertEqual(first_req["model"], pg_lib.DEFAULT_NVIDIA_MODEL)  # type: ignore[index]
            self.assertEqual(first_req["input"], ["a", "b"])  # type: ignore[index]
            self.assertEqual(first_req["extra_body"], {"input_type": "query", "truncate": "END"})  # type: ignore[index]

            # Batch by aggregate token cap even when batch_size is huge
            seen_calls.clear()
            with patch.object(pg_lib, "API_BATCH_MAX_EST_TOKENS", 10), patch.object(
                pg_lib, "API_ITEM_MAX_EST_TOKENS", 100
            ):
                vecs2, _ = pg_lib.embed_texts_with_provider(
                    ["x" * 21, "y" * 21, "z" * 21],
                    provider="openai",
                    batch_size=100,
                    api_key="sk-test",
                )
            self.assertEqual(len(vecs2), 3)
            self.assertEqual(len(seen_calls), 3)

    def test_cli_search_parser_accepts_model_and_reset_embeddings(self) -> None:
        parser = pg_cli.build_parser()
        emb_args = parser.parse_args(["embed-backfill", "--provider", "nvidia", "--reset-embeddings"])
        self.assertEqual(emb_args.provider, "nvidia")
        self.assertTrue(emb_args.reset_embeddings)

        src_args = parser.parse_args(["search", "quotient", "--model", "BAAI/bge-small-en-v1.5"])
        self.assertEqual(src_args.model, "BAAI/bge-small-en-v1.5")
        self.assertIsNone(src_args.provider)

        mock_embed = MagicMock(return_value=([[0.1] * 384], None))
        with (
            patch.object(pg_cli, "get_embedding_config", return_value={"provider": "nvidia", "model_name": pg_lib.DEFAULT_NVIDIA_MODEL}),
            patch.object(pg_cli, "embed_texts_with_provider", mock_embed),
        ):
            with self.assertRaisesRegex(ValueError, "Configured omega_library model"):
                pg_cli.main(["--postgres-uri", "postgresql://u:p@localhost/db", "search", "q", "--provider", "openai"])
            mock_embed.assert_not_called()

    def test_classify_source_bytes_quarantines_html_signin_and_invalid_pdf(self) -> None:
        self.assertEqual(
            pg_lib.classify_source_bytes(".md", b"<!doctype html><html>accounts.google.com/v3/signin</html>")[0],
            "quarantined_html_signin",
        )
        self.assertEqual(
            pg_lib.classify_source_bytes(".pdf", b"Not a PDF header")[0],
            "quarantined_invalid_pdf",
        )
        self.assertEqual(pg_lib.classify_source_bytes(".md", b"   \n ")[0], "quarantined_empty")
        self.assertEqual(pg_lib.classify_source_bytes(".md", b"# Valid Theorem\nProof body.")[0], "indexed")
        self.assertEqual(pg_lib.classify_source_bytes(".pdf", b"%PDF-1.7\n...")[0], "indexed")

    def test_chunk_text_words_produces_deterministic_overlapping_windows(self) -> None:
        words = " ".join(f"w{i}" for i in range(700))
        chunks = pg_lib.chunk_text_words(words, chunk_words=320, overlap_words=24)
        self.assertEqual(len(chunks), 3)
        self.assertEqual(len(chunks[0].split()), 320)
        self.assertEqual(chunks[0].split()[-24:], chunks[1].split()[:24])


class PgLibraryIntegrationTests(unittest.TestCase):
    def test_isolated_ingest_quarantine_halfvec_backfill_binary_hnsw_and_explain(self) -> None:
        admin_uri = _load_local_pg_uri()
        if not admin_uri:
            self.skipTest("LOCAL_POSTGRES_URI is not configured")

        try:
            import psycopg
            from psycopg import sql
            from psycopg.conninfo import conninfo_to_dict, make_conninfo
        except ImportError:
            uv_bin = shutil.which("uv")
            if uv_bin is None:
                self.skipTest("psycopg and uv not available")
            cmd = [
                uv_bin,
                "run",
                "--offline",
                "--python",
                "3.12",
                "--with",
                "psycopg[binary]",
                "--with",
                "python-dotenv",
                "python",
                "-m",
                "unittest",
                "apps.codex_search.pg_library.test_pg_library",
                "-v",
            ]
            proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=True)
            self.assertIn("OK", proc.stderr + proc.stdout)
            return

        norm_admin = pg_lib.normalize_pg_uri(admin_uri)
        temp_db = f"omega_lib_test_{secrets.token_hex(6)}"
        with psycopg.connect(norm_admin, autocommit=True) as admin_conn:
            admin_conn.execute(sql.SQL("CREATE DATABASE {}").format(sql.Identifier(temp_db)))
        params = conninfo_to_dict(norm_admin)
        params["dbname"] = temp_db
        test_uri = make_conninfo(**params)

        try:
            with tempfile.TemporaryDirectory(prefix="omega_lib_src_") as tmp_dir:
                src = Path(tmp_dir)
                (src / "good_quotient.md").write_text(
                    "# Quotient Readout Theorem\n"
                    "Relational quotient equivalence and cochain obstruction in finite quantum theory.",
                    encoding="utf-8",
                )
                (src / "good_topology.md").write_text(
                    "#Coboundary Expander\nBounded degree expanders in combinatorial topology.",
                    encoding="utf-8",
                )
                (src / "bad_signin.md").write_text(
                    "<!doctype html><html><head><base href=\"https://accounts.google.com/v3/signin/\"></head></html>",
                    encoding="utf-8",
                )
                (src / "bad_pdf.pdf").write_bytes(b"<html>403 forbidden</html>")
                (src / "corrupt_header_pdf.pdf").write_bytes(b"%PDF-1.7\n%corrupt_truncated_body_without_xref")

                ing = pg_lib.ingest_directory(
                    test_uri,
                    src,
                    corpus="literature",
                    section="unit_test",
                    commit_every_docs=1,
                    apply_schema_first=True,
                )
                self.assertEqual(ing["indexed_docs"], 2)
                self.assertEqual(
                    ing["quarantined_counts"],
                    {
                        "quarantined_html_signin": 1,
                        "quarantined_invalid_pdf": 1,
                        "quarantined_extraction_error": 1,
                    },
                )
                self.assertEqual(ing["chunks_inserted"], 2)

                # Quarantine record can be superseded by a valid indexed doc with the same doc_sha256
                sup_bytes = b"# Recovered Valid Document\nTheorem body recovered cleanly."
                sup_sha = pg_lib._sha256_text.__globals__["hashlib"].sha256(sup_bytes).hexdigest()
                with psycopg.connect(test_uri, autocommit=True) as conn:
                    conn.execute(
                        """
                        INSERT INTO omega_library.documents (
                            doc_sha256, corpus, section, source_dir, rel_path, orig_ext, title,
                            byte_size, word_count, chunk_count, status, quarantine_reason
                        ) VALUES (%s, 'literature', 'unit_test', %s, 'recovered.md', '.md', 'recovered', %s, 0, 0, 'quarantined_empty', 'stale')
                        """,
                        (sup_sha, str(src), len(sup_bytes)),
                    )
                (src / "recovered.md").write_bytes(sup_bytes)
                ing2 = pg_lib.ingest_directory(
                    test_uri,
                    src,
                    corpus="literature",
                    section="unit_test",
                    commit_every_docs=1,
                    apply_schema_first=False,
                )
                self.assertEqual(ing2["indexed_docs"], 1)
                with psycopg.connect(test_uri, autocommit=True) as conn:
                    sup_row = conn.execute(
                        "SELECT status, chunk_count FROM omega_library.documents WHERE doc_sha256 = %s",
                        (sup_sha,),
                    ).fetchone()
                    self.assertEqual(sup_row, ("indexed", 1))

                # Mock embed_texts_with_provider so we test SQL/halfvec/binary HNSW end-to-end offline
                def fake_embed(texts: list[str], **kwargs: object) -> tuple[list[list[float]], object]:
                    del kwargs
                    vecs: list[list[float]] = []
                    for t in texts:
                        v = [-0.1] * 384
                        if "Quotient" in t:
                            v[0] = 0.95
                            v[1] = 0.4
                        else:
                            v[0] = -0.5
                            v[2] = 0.9
                        vecs.append(v)
                    return vecs, None

                with patch.object(pg_lib, "embed_texts_with_provider", side_effect=fake_embed):
                    emb_res = pg_lib.backfill_embeddings(test_uri, provider="fastembed-dml", build_hnsw=True)
                self.assertEqual(emb_res["unique_hashes_embedded"], 3)
                self.assertEqual(emb_res["model_name"], "BAAI/bge-small-en-v1.5")
                self.assertIsNotNone(emb_res["hnsw_index"])

                # Switching models without reset_embeddings is refused
                with self.assertRaisesRegex(ValueError, "reset_embeddings"):
                    pg_lib.backfill_embeddings(test_uri, provider="openai", api_key="sk-test")

                # Switching with reset_embeddings=True clears old vectors and updates config
                with patch.object(pg_lib, "embed_texts_with_provider", side_effect=fake_embed):
                    reset_res = pg_lib.backfill_embeddings(
                        test_uri,
                        provider="openai",
                        model_name="text-embedding-3-small",
                        api_key="sk-test",
                        build_hnsw=True,
                        reset_embeddings=True,
                    )
                self.assertTrue(reset_res["reset_embeddings"])
                self.assertEqual(reset_res["model_name"], "text-embedding-3-small")
                cfg = pg_lib.get_embedding_config(test_uri)
                self.assertIsNotNone(cfg)
                self.assertEqual(cfg["model_name"], "text-embedding-3-small")  # type: ignore[index]

                stats = pg_lib.get_library_stats(test_uri)
                self.assertEqual(stats["chunks_total"], 3)
                self.assertEqual(stats["chunks_embedded"], 3)

                # Confirm EXPLAIN uses idx_lib_chunks_bq_hnsw on PG19 + pgvector 0.8.7
                qvec = [-0.1] * 384
                qvec[0] = 0.95
                qvec[1] = 0.4
                qvec_lit = pg_lib._format_halfvec(qvec)
                with psycopg.connect(test_uri, autocommit=False) as conn, conn.transaction():
                    conn.execute("SET LOCAL enable_seqscan = off")
                    plan = "\n".join(
                        r[0]
                        for r in conn.execute(
                            """
                            EXPLAIN SELECT chunk_id
                              FROM omega_library.chunks
                             WHERE embedding IS NOT NULL
                             ORDER BY binary_quantize(embedding)::bit(384) <~> binary_quantize(%s::halfvec(384))
                             LIMIT 5
                            """,
                            (qvec_lit,),
                        ).fetchall()
                    )
                    self.assertIn("idx_lib_chunks_bq_hnsw", plan)

                # Lexical, vector-only, and hybrid RRF Pattern-2 queries
                lex_hits = pg_lib.search_chunks(test_uri, "Quotient Readout", query_embedding=None, limit=5)
                self.assertEqual(len(lex_hits), 1)
                self.assertEqual(lex_hits[0]["rel_path"], "good_quotient.md")

                vec_hits = pg_lib.search_chunks(
                    test_uri,
                    "unmatchedtoken_xyz",
                    query_embedding=qvec,
                    section="unit_test",
                    limit=5,
                )
                self.assertGreaterEqual(len(vec_hits), 1)
                self.assertEqual(vec_hits[0]["rel_path"], "good_quotient.md")
                self.assertLess(vec_hits[0]["cosine_dist"], 0.01)
        finally:
            with psycopg.connect(norm_admin, autocommit=True) as admin_conn:
                admin_conn.execute(sql.SQL("DROP DATABASE IF EXISTS {} WITH (FORCE)").format(sql.Identifier(temp_db)))


if __name__ == "__main__":
    unittest.main()
