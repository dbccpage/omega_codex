"""Tests for PostgreSQL 19 Pattern-2 (`halfvec` + binary HNSW + GIN FTS) `omega_library_old`."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import os
import secrets
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from typing import Self
from unittest.mock import MagicMock, patch

from dotenv import load_dotenv

from omega_engine_applications.omega_codex_apps.codex_search.pg_library import cli as pg_cli
from omega_engine_applications.omega_codex_apps.codex_search.pg_library import ingest as pg_lib
from omega_engine_applications.omega_codex_apps.codex_search.pg_library import openai_import as pg_oai

REPO_ROOT = Path(__file__).resolve().parents[4]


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
        cred_free_query_at = "postgresql://localhost/db?application_name=agent@example.com"
        cred_free_path_at = "postgresql://localhost/db@example"
        for candidate in (with_query_at, cred_free_query_at, cred_free_path_at):
            self.assertEqual(pg_lib.normalize_pg_uri(candidate), candidate)
            with patch.dict("sys.modules", {"psycopg": None}):
                self.assertEqual(pg_lib.normalize_pg_uri(candidate), candidate)

        try:
            from psycopg.conninfo import conninfo_to_dict

            p1 = conninfo_to_dict(pg_lib.normalize_pg_uri(with_query_at))
            self.assertEqual((p1["host"], p1["dbname"], p1["application_name"]), ("127.0.0.1", "omega_codex", "agent@example.com"))
            p2 = conninfo_to_dict(pg_lib.normalize_pg_uri(cred_free_query_at))
            self.assertEqual((p2["host"], p2["dbname"], p2["application_name"]), ("localhost", "db", "agent@example.com"))
            p3 = conninfo_to_dict(pg_lib.normalize_pg_uri(cred_free_path_at))
            self.assertEqual((p3["host"], p3["dbname"]), ("localhost", "db@example"))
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
            self.assertEqual(first_req["model"], "nvidia/nemotron-3.5-embed-1b")  # type: ignore[index]
            self.assertEqual(first_req["input"], ["a", "b"])  # type: ignore[index]
            self.assertEqual(first_req["extra_body"], {"input_type": "query", "truncate": "END"})  # type: ignore[index]

            # Explicit 8b model override works with NVIDIA provider
            seen_calls.clear()
            vecs_8b, _ = pg_lib.embed_texts_with_provider(
                ["quotient"],
                provider="nvidia",
                model_name="nvidia/nemotron-3.5-embed-8b",
                api_key="nvapi-test",
                input_type="passage",
            )
            self.assertEqual(len(vecs_8b), 1)
            self.assertEqual(seen_calls[0]["req"]["model"], "nvidia/nemotron-3.5-embed-8b")  # type: ignore[index]

            # Deterministic token-budget batching independent of optional tiktoken
            seen_calls.clear()
            with (
                patch.object(pg_lib, "API_BATCH_MAX_EST_TOKENS", 10),
                patch.object(pg_lib, "API_ITEM_MAX_EST_TOKENS", 100),
                patch.object(pg_lib, "_estimate_api_tokens", side_effect=lambda t, **_: (max(1, len(t) // 3), True)),
            ):
                vecs2, _ = pg_lib.embed_texts_with_provider(
                    ["x" * 21, "y" * 21, "z" * 21],
                    provider="openai",
                    batch_size=100,
                    api_key="sk-test",
                )
            self.assertEqual(len(vecs2), 3)
            self.assertEqual(len(seen_calls), 3)

            # Byte-bound fallback path (when tiktoken is absent or provider='nvidia'):
            # 1) 64 numeric-array chunks split cleanly below 150k UTF-8 bytes
            # 2) Valid 320-DOI chunk (10,559 bytes) is split by chunk_text_words AND accepted directly by embedder
            numeric_chunks = [
                " ".join([f"[{i},1,2,3,4,5,6,7]"] + ["[0,1,2,3,4,5,6,7]"] * 319)
                for i in range(64)
            ]
            doi_chunk = " ".join(f"https://doi.org/10.1000/{i:08d}" for i in range(320))
            split_doi = pg_lib.chunk_text_words(doi_chunk)
            self.assertGreaterEqual(len(split_doi), 2)
            self.assertTrue(all(len(c.encode("utf-8")) <= pg_lib.API_ITEM_MAX_EST_TOKENS for c in split_doi))

            pg_lib._TIKTOKEN_ENCODERS.clear()
            seen_calls.clear()
            with patch.dict("sys.modules", {"tiktoken": None}):
                num_vecs, _ = pg_lib.embed_texts_with_provider(
                    numeric_chunks,
                    provider="openai",
                    batch_size=64,
                    api_key="sk-test",
                )
                self.assertEqual(len(num_vecs), 64)
                self.assertGreaterEqual(len(seen_calls), 3)
                for call in seen_calls:
                    batch_inputs = call["req"]["input"]  # type: ignore[index]
                    self.assertLessEqual(sum(len(s.encode("utf-8")) for s in batch_inputs), pg_lib.API_BATCH_MAX_EST_TOKENS)

                seen_calls.clear()
                doi_oai_vecs, _ = pg_lib.embed_texts_with_provider(
                    [doi_chunk],
                    provider="openai",
                    api_key="sk-test",
                )
                self.assertEqual(len(doi_oai_vecs), 1)
                doi_nv_vecs, _ = pg_lib.embed_texts_with_provider(
                    [doi_chunk],
                    provider="nvidia",
                    api_key="nvapi-test",
                )
                self.assertEqual(len(doi_nv_vecs), 1)
                self.assertEqual(len(seen_calls), 2)

    def test_openai_batching_with_real_tiktoken(self) -> None:
        if importlib.util.find_spec("tiktoken") is None:
            self.skipTest("tiktoken is not installed")
        import tiktoken

        enc = tiktoken.get_encoding("cl100k_base")
        seen_calls: list[list[str]] = []

        class _FakeClient:
            def __init__(self, **kwargs: object) -> None:
                del kwargs
                self.embeddings = self

            def create(self, **kwargs: object) -> SimpleNamespace:
                items = list(kwargs["input"])  # type: ignore[arg-type]
                seen_calls.append(items)
                return SimpleNamespace(
                    data=[SimpleNamespace(index=i, embedding=[0.01] * 384) for i in range(len(items))]
                )

        pg_lib._TIKTOKEN_ENCODERS.clear()
        numeric_chunks = [
            " ".join([f"[{i},1,2,3,4,5,6,7]"] + ["[0,1,2,3,4,5,6,7]"] * 319)
            for i in range(64)
        ]
        doi_chunk = " ".join(f"https://doi.org/10.1000/{i:08d}" for i in range(320))
        with patch.dict("sys.modules", {"openai": SimpleNamespace(OpenAI=_FakeClient)}):
            vecs, _ = pg_lib.embed_texts_with_provider(
                numeric_chunks,
                provider="openai",
                batch_size=64,
                api_key="sk-test",
            )
            self.assertEqual(len(vecs), 64)
            self.assertGreaterEqual(len(seen_calls), 3)
            self.assertEqual(sum(len(b) for b in seen_calls), 64)
            for batch in seen_calls:
                tok_total = sum(len(enc.encode(s, disallowed_special=())) for s in batch)
                self.assertLessEqual(tok_total, pg_lib.API_BATCH_MAX_EST_TOKENS)
                self.assertLess(tok_total, 300_000)

            seen_calls.clear()
            doi_vecs, _ = pg_lib.embed_texts_with_provider(
                [doi_chunk],
                provider="openai",
                api_key="sk-test",
            )
            self.assertEqual(len(doi_vecs), 1)
            self.assertEqual(len(seen_calls), 1)

    def test_cli_import_openai_stores_exit_codes(self) -> None:
        with (
            patch.object(pg_cli, "import_openai_vector_stores", return_value={"status": "OK", "totals": {"failed": 0}}),
            patch("builtins.print"),
        ):
            rc_ok = pg_cli.main(["--postgres-uri", "postgresql://u:p@localhost/db", "import-openai-stores", "--stores", "vs_1"])
            self.assertEqual(rc_ok, 0)

        with (
            patch.object(
                pg_cli,
                "import_openai_vector_stores",
                return_value={"status": "PARTIAL_WITH_FAILURES", "totals": {"failed": 1, "imported_new_docs": 0}},
            ),
            patch("builtins.print"),
        ):
            rc_fail = pg_cli.main(["--postgres-uri", "postgresql://u:p@localhost/db", "import-openai-stores", "--stores", "vs_1"])
            self.assertEqual(rc_fail, 1)

        # Stdlib HTTPS fallback when `openai` SDK is not installed
        seen_http: list[dict[str, object]] = []

        def fake_http(base_url: str, api_key: str, payload: dict[str, object], **kwargs: object) -> list[dict[str, object]]:
            del kwargs
            seen_http.append({"url": base_url, "key": api_key, "payload": payload})
            items = payload["input"]
            return [{"index": i, "embedding": [0.02] * 384} for i in range(len(items))]  # type: ignore[arg-type]

        with (
            patch.dict("sys.modules", {"openai": None}),
            patch.object(pg_lib, "_post_embeddings_http", side_effect=fake_http),
        ):
            fb_vecs, _ = pg_lib.embed_texts_with_provider(
                ["alpha", "beta"],
                provider="nvidia",
                model_name="nvidia/nemotron-3.5-embed-8b",
                api_key="nvapi-fallback",
                input_type="query",
            )
        self.assertEqual(len(fb_vecs), 2)
        self.assertEqual(seen_http[0]["url"], pg_lib.DEFAULT_NVIDIA_BASE_URL)
        self.assertEqual(seen_http[0]["payload"]["model"], "nvidia/nemotron-3.5-embed-8b")  # type: ignore[index]
        self.assertEqual(seen_http[0]["payload"]["input_type"], "query")  # type: ignore[index]
        self.assertEqual(seen_http[0]["payload"]["dimensions"], 384)  # type: ignore[index]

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
            with self.assertRaisesRegex(ValueError, "Configured omega_library_old model"):
                pg_cli.main(["--postgres-uri", "postgresql://u:p@localhost/db", "search", "q", "--provider", "openai"])
            mock_embed.assert_not_called()

    def test_cli_dispatches_all_commands_with_zero_exit_code(self) -> None:
        uri = "postgresql://u:p@127.0.0.1:5432/db"
        mock_init = MagicMock(return_value=None)
        mock_ingest = MagicMock(return_value={"status": "OK", "indexed_docs": 1})
        mock_backfill = MagicMock(return_value={"status": "OK", "embedded_unique_hashes": 1})
        mock_hnsw = MagicMock(return_value={"status": "OK"})
        mock_search = MagicMock(return_value=[{"chunk_id": "c1"}])
        mock_stats = MagicMock(return_value={"documents": []})
        invocations = [
            (["--postgres-uri", uri, "init-schema"], mock_init),
            (["--postgres-uri", uri, "ingest-dir", "--dir", "."], mock_ingest),
            (["--postgres-uri", uri, "embed-backfill"], mock_backfill),
            (["--postgres-uri", uri, "build-hnsw"], mock_hnsw),
            (["--postgres-uri", uri, "search", "metric", "--lexical-only"], mock_search),
            (["--postgres-uri", uri, "stats"], mock_stats),
        ]
        with (
            patch.object(pg_cli, "apply_library_schema", mock_init),
            patch.object(pg_cli, "ingest_directory", mock_ingest),
            patch.object(pg_cli, "backfill_embeddings", mock_backfill),
            patch.object(pg_cli, "build_binary_hnsw_index", mock_hnsw),
            patch.object(pg_cli, "search_chunks", mock_search),
            patch.object(pg_cli, "get_library_stats", mock_stats),
        ):
            for argv, expected_mock in invocations:
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = pg_cli.main(argv)
                self.assertEqual(rc, 0, msg=f"CLI command {argv!r} did not exit cleanly")
                parsed = json.loads(buf.getvalue())
                self.assertIsInstance(parsed, dict)
                expected_mock.assert_called_once()

    def test_fetch_vector_store_file_content_paginates_next_page(self) -> None:
        responses = iter(
            [
                {"data": [{"text": "page one"}], "has_more": True, "next_page": "tok2"},
                {"data": [{"text": "page two"}], "has_more": False, "next_page": None},
            ]
        )
        seen_paths: list[str] = []

        def fake_get(path: str, api_key: str) -> dict[str, object]:
            del api_key
            seen_paths.append(path)
            return next(responses)

        with patch.object(pg_oai, "openai_get_json", side_effect=fake_get):
            text, pages = pg_oai.fetch_vector_store_file_content("sk-test", "vs_1", "file-1")
        self.assertEqual(text, "page one\n\npage two")
        self.assertEqual(pages, 2)
        self.assertEqual(
            seen_paths,
            [
                "/vector_stores/vs_1/files/file-1/content",
                "/vector_stores/vs_1/files/file-1/content?page=tok2",
            ],
        )

    def test_cli_parser_accepts_import_openai_stores(self) -> None:
        parser = pg_cli.build_parser()
        args = parser.parse_args(["import-openai-stores", "--stores", "vs_a", "vs_b", "--workers", "4", "--max-files", "5"])
        self.assertEqual(args.cmd, "import-openai-stores")
        self.assertEqual(args.stores, ["vs_a", "vs_b"])
        self.assertEqual(args.workers, 4)
        self.assertEqual(args.max_files, 5)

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

    def test_backfill_refreshes_when_concurrent_worker_replaces_oversized_chunk(self) -> None:
        oversized_item = "[" + ",".join(str(i) for i in range(13)) + "]"
        oversized_text = " ".join([oversized_item] * 320)
        old_hash = pg_lib._sha256_text(oversized_text)
        c1_text = "valid child one"
        c2_text = "valid child two"
        pending_batches = [
            [(old_hash, oversized_text)],
            [(pg_lib._sha256_text(c1_text), c1_text), (pg_lib._sha256_text(c2_text), c2_text)],
            [],
        ]
        pending_state = {"idx": 0}
        sent_batches: list[list[str]] = []

        class _FakeResult:
            def __init__(self, one: object = None, many: list[tuple[object, ...]] | None = None) -> None:
                self._one = one
                self._many = many or []

            def fetchone(self) -> object:
                return self._one

            def fetchall(self) -> list[tuple[object, ...]]:
                return list(self._many)

        class _FakeCursor:
            def __init__(self) -> None:
                self.rowcount = 0

            def __enter__(self) -> Self:
                return self

            def __exit__(self, *args: object) -> None:
                del args

            def executemany(self, query: str, params_seq: list[tuple[object, ...]]) -> None:
                del query
                self.rowcount = len(params_seq)

        class _FakeConn:
            def __init__(self, split_rows_response: list[tuple[object, ...]]) -> None:
                self._split_rows = split_rows_response

            def __enter__(self) -> Self:
                return self

            def __exit__(self, *args: object) -> None:
                del args

            def transaction(self) -> contextlib.AbstractContextManager[None]:
                return contextlib.nullcontext()

            def cursor(self) -> _FakeCursor:
                return _FakeCursor()

            def execute(self, query: str, params: object = None) -> _FakeResult:
                del params
                q = " ".join(query.split())
                if "SELECT provider, model_name, generation FROM omega_library_old.embedding_config" in q:
                    return _FakeResult(one=("openai", "text-embedding-3-small", 1))
                if "SELECT model_name, generation FROM omega_library_old.embedding_config" in q:
                    return _FakeResult(one=("text-embedding-3-small", 1))
                if "SELECT DISTINCT COALESCE" in q:
                    return _FakeResult(many=[])
                if "INSERT INTO omega_library_old.embedding_config" in q:
                    return _FakeResult(one=(1,))
                if "SELECT DISTINCT ON (embedding_text_sha256)" in q:
                    idx = pending_state["idx"]
                    pending_state["idx"] += 1
                    return _FakeResult(many=pending_batches[idx])  # type: ignore[arg-type]
                if "SELECT chunk_id, doc_sha256, corpus, section, chunk_ordinal, total_chunks, text" in q:
                    return _FakeResult(many=self._split_rows)
                return _FakeResult()

        def fake_http(
            base_url: str, api_key: str, payload: dict[str, object], **kwargs: object
        ) -> list[dict[str, object]]:
            del base_url, api_key, kwargs
            items = [str(x) for x in payload["input"]]  # type: ignore[attr-defined]
            sent_batches.append(items)
            return [{"index": i, "embedding": [0.05] * 384} for i in range(len(items))]

        pg_lib._TIKTOKEN_ENCODERS.clear()
        with (
            patch.dict("sys.modules", {"tiktoken": None, "openai": None}),
            patch.object(pg_lib, "_connect", return_value=_FakeConn(split_rows_response=[])),
            patch.object(pg_lib, "_post_embeddings_http", side_effect=fake_http),
        ):
            res = pg_lib.backfill_embeddings(
                "postgresql://u:p@127.0.0.1:5432/db",
                provider="openai",
                model_name="text-embedding-3-small",
                api_key="sk-test",
            )
        self.assertEqual(res["status"], "OK")
        self.assertEqual(res["unique_hashes_embedded"], 2)
        self.assertEqual(sent_batches, [[c1_text, c2_text]])

        pending_state["idx"] = 0
        sent_batches.clear()
        unsplittable_row = ("doc1:c00000", "doc1", "literature", "sec", 0, 1, oversized_text)
        with (
            patch.dict("sys.modules", {"tiktoken": None, "openai": None}),
            patch.object(pg_lib, "_connect", return_value=_FakeConn(split_rows_response=[unsplittable_row])),
            patch.object(pg_lib, "chunk_text_words", return_value=[oversized_text]),
            patch.object(pg_lib, "_post_embeddings_http", side_effect=fake_http),
            self.assertRaisesRegex(RuntimeError, "Unable to split oversized unembedded chunk"),
        ):
            pg_lib.backfill_embeddings(
                "postgresql://u:p@127.0.0.1:5432/db",
                provider="openai",
                model_name="text-embedding-3-small",
                api_key="sk-test",
            )
        self.assertEqual(sent_batches, [])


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
                "omega_engine_applications.omega_codex_apps.codex_search.pg_library.test_pg_library",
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
                        INSERT INTO omega_library_old.documents (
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
                        "SELECT status, chunk_count FROM omega_library_old.documents WHERE doc_sha256 = %s",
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
                    conn.execute("SET LOCAL enable_sort = off")
                    plan = "\n".join(
                        r[0]
                        for r in conn.execute(
                            """
                            EXPLAIN SELECT chunk_id
                              FROM omega_library_old.chunks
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

                # Resumable + SHA-deduplicated OpenAI vector store importer test
                ledger_path = src / "upload_ledger.jsonl"
                quotient_sha = pg_lib._sha256_text(
                    "# Quotient Readout Theorem\n"
                    "Relational quotient equivalence and cochain obstruction in finite quantum theory."
                )
                # Use raw bytes SHA matching local documents table row
                raw_q_sha = __import__("hashlib").sha256((src / "good_quotient.md").read_bytes()).hexdigest()
                del quotient_sha
                ledger_path.write_text(
                    json.dumps({"file_id": "file-ledger-dup", "sha256": raw_q_sha}) + "\n",
                    encoding="utf-8",
                )
                content_calls: list[str] = []
                fail_once = {"done": False}
                meta_fail_once = {"done": False}

                def fake_oai_get(path: str, api_key: str) -> dict[str, object]:
                    del api_key
                    if path.startswith("/files?"):
                        return {
                            "data": [
                                {"id": "file-ledger-dup", "filename": "dup_from_ledger.md", "bytes": 100},
                                {"id": "file-new-1", "filename": "Why_GATs.md", "bytes": 120},
                                {"id": "file-text-dup", "filename": "good_topology_copy.md", "bytes": 80},
                                {"id": "file-bad-signin", "filename": "signin.md", "bytes": 90},
                                {"id": "file-transient-err", "filename": "recovered_oai.md", "bytes": 60},
                            ],
                            "has_more": False,
                        }
                    if path == "/files/file-user-data":
                        return {"id": "file-user-data", "filename": "UserDataPaper.pdf", "bytes": 4096, "purpose": "user_data"}
                    if path == "/files/file-meta-err":
                        if not meta_fail_once["done"]:
                            meta_fail_once["done"] = True
                            raise RuntimeError("Metadata lookup 404")
                        return {"id": "file-meta-err", "filename": "RecoveredMeta.pdf", "bytes": 512, "purpose": "user_data"}
                    if path == "/vector_stores/vs_a":
                        return {"id": "vs_a", "name": "store_a"}
                    if path == "/vector_stores/vs_b":
                        return {"id": "vs_b", "name": "store_b"}
                    if path.startswith("/vector_stores/vs_a/files?"):
                        return {
                            "data": [
                                {"id": "file-ledger-dup"},
                                {"id": "file-new-1"},
                                {"id": "file-text-dup"},
                                {"id": "file-bad-signin"},
                                {"id": "file-transient-err"},
                                {"id": "file-user-data"},
                                {"id": "file-meta-err"},
                            ],
                            "has_more": False,
                        }
                    if path.startswith("/vector_stores/vs_b/files?"):
                        return {"data": [{"id": "file-new-1"}], "has_more": False}
                    if "/files/file-ledger-dup/content" in path:
                        content_calls.append(path)
                        raise AssertionError("Ledger SHA match must skip content HTTP download")
                    if "/files/file-new-1/content" in path:
                        content_calls.append(path)
                        if "page=p2" in path:
                            return {"data": [{"text": "Generic Associated Types motivation details."}], "has_more": False}
                        return {"data": [{"text": "# Why GATs?"}], "has_more": True, "next_page": "p2"}
                    if "/files/file-text-dup/content" in path:
                        content_calls.append(path)
                        return {
                            "data": [{"text": (src / "good_topology.md").read_bytes().decode("utf-8")}],
                            "has_more": False,
                        }
                    if "/files/file-bad-signin/content" in path:
                        content_calls.append(path)
                        return {
                            "data": [{"text": "<!doctype html><html>accounts.google.com/v3/signin</html>"}],
                            "has_more": False,
                        }
                    if "/files/file-transient-err/content" in path:
                        content_calls.append(path)
                        if not fail_once["done"]:
                            fail_once["done"] = True
                            raise RuntimeError("Transient 503")
                        return {"data": [{"text": "# Recovered OpenAI Doc\nSecond run recovers."}], "has_more": False}
                    if "/files/file-user-data/content" in path:
                        content_calls.append(path)
                        return {"data": [{"text": "# User Data Paper\nCatalog miss recovered real filename."}], "has_more": False}
                    if "/files/file-meta-err/content" in path:
                        content_calls.append(path)
                        return {"data": [{"text": "# Delayed Meta Paper\nImported after metadata succeeds."}], "has_more": False}
                    raise AssertionError(f"Unexpected path: {path}")

                with patch.object(pg_oai, "openai_get_json", side_effect=fake_oai_get):
                    imp1 = pg_oai.import_openai_vector_stores(
                        test_uri,
                        ["vs_a", "vs_b"],
                        api_key="sk-test",
                        workers=2,
                        commit_every=2,
                        ledger_path=ledger_path,
                        apply_schema_first=True,
                    )
                    self.assertEqual(imp1["status"], "PARTIAL_WITH_FAILURES")
                    self.assertEqual(imp1["totals"]["imported_new_docs"], 2)
                    self.assertEqual(imp1["totals"]["dedup_existing_sha"], 3)
                    self.assertEqual(imp1["totals"]["quarantined"], 1)
                    self.assertEqual(imp1["totals"]["failed"], 2)
                    self.assertFalse(any("file-ledger-dup" in p for p in content_calls))

                    with psycopg.connect(test_uri, autocommit=True) as conn:
                        ud_row = conn.execute(
                            """
                            SELECT o.filename, o.openai_bytes, d.rel_path, d.orig_ext
                              FROM omega_library_old.openai_file_imports o
                              JOIN omega_library_old.documents d ON d.doc_sha256 = o.doc_sha256
                             WHERE o.openai_file_id = 'file-user-data'
                            """
                        ).fetchone()
                        self.assertEqual(ud_row, ("UserDataPaper.pdf", 4096, "UserDataPaper.pdf", ".pdf"))
                        me_row = conn.execute(
                            """
                            SELECT import_status, error_detail, doc_sha256
                              FROM omega_library_old.openai_file_imports
                             WHERE openai_file_id = 'file-meta-err'
                            """
                        ).fetchone()
                        self.assertEqual(me_row[0], "failed")
                        self.assertIn("Metadata retrieval failed", me_row[1])
                        self.assertIsNone(me_row[2])

                    imp2 = pg_oai.import_openai_vector_stores(
                        test_uri,
                        ["vs_a", "vs_b"],
                        api_key="sk-test",
                        workers=2,
                        commit_every=2,
                        ledger_path=ledger_path,
                        apply_schema_first=False,
                    )
                    self.assertEqual(imp2["status"], "OK")
                    self.assertEqual(imp2["totals"]["skipped_already_processed"], 6)
                    self.assertEqual(imp2["totals"]["imported_new_docs"], 2)
                    self.assertEqual(imp2["totals"]["failed"], 0)

                oai_hits = pg_lib.search_chunks(test_uri, "Generic Associated Types", query_embedding=None, limit=3)
                self.assertEqual(len(oai_hits), 1)
                self.assertEqual(oai_hits[0]["rel_path"], "Why_GATs.md")
                stats_after_oai = pg_lib.get_library_stats(test_uri)
                self.assertGreaterEqual(len(stats_after_oai["openai_imports"]), 3)

                # P2-1 regression: same-directory mislabelled PDF + valid Markdown with identical bytes
                for batch_docs, suffix in ((1, "seq"), (100, "samebatch")):
                    with tempfile.TemporaryDirectory(prefix=f"omega_lib_dup_{suffix}_") as dup_dir:
                        dup_path = Path(dup_dir)
                        shared_md = f"# Shared Valid Theorem {suffix}\n".encode() + b"Canonical quotient proof body. " * 20
                        (dup_path / "a_mislabelled.pdf").write_bytes(shared_md)
                        (dup_path / "b_valid.md").write_bytes(shared_md)
                        dup_res = pg_lib.ingest_directory(
                            test_uri,
                            dup_path,
                            corpus="literature",
                            section=f"same_dir_dup_{suffix}",
                            commit_every_docs=batch_docs,
                            apply_schema_first=False,
                        )
                        self.assertEqual(dup_res["indexed_docs"], 1)
                        self.assertEqual(dup_res["quarantined_counts"], {"quarantined_invalid_pdf": 1})
                        self.assertGreaterEqual(dup_res["chunks_inserted"], 1)

                # P2-4 regression: blank-page PDF and NUL-only text file must record quarantined_empty
                try:
                    import pymupdf as fitz_mod
                except ImportError:
                    import fitz as fitz_mod
                with tempfile.TemporaryDirectory(prefix="omega_lib_empty_") as empty_dir:
                    empty_path = Path(empty_dir)
                    blank_doc = fitz_mod.open()
                    blank_doc.new_page()
                    blank_doc.save(str(empty_path / "blank_page.pdf"))
                    blank_doc.close()
                    (empty_path / "nul_only.txt").write_bytes(b"\x00\x00\x00\x00")
                    empty_res = pg_lib.ingest_directory(
                        test_uri,
                        empty_path,
                        corpus="literature",
                        section="empty_extract_test",
                        commit_every_docs=1,
                        apply_schema_first=False,
                    )
                    self.assertEqual(empty_res["indexed_docs"], 0)
                    self.assertEqual(empty_res["quarantined_counts"], {"quarantined_empty": 2})

                # P2-5 regression: concurrent reset during running backfill_embeddings aborts stale worker
                with psycopg.connect(test_uri, autocommit=True) as conn:
                    conn.execute("UPDATE omega_library_old.chunks SET embedding = NULL, embedding_model = NULL")
                    conn.execute("DELETE FROM omega_library_old.embedding_config")

                reset_triggered = {"done": False}

                def stale_worker_embed(texts: list[str], **kwargs: object) -> tuple[list[list[float]], object]:
                    del kwargs
                    model_arg = len(texts)
                    if not reset_triggered["done"]:
                        reset_triggered["done"] = True
                        with patch.object(pg_lib, "embed_texts_with_provider", side_effect=fake_embed):
                            pg_lib.backfill_embeddings(
                                test_uri,
                                provider="openai",
                                model_name="text-embedding-3-small",
                                api_key="sk-test",
                                reset_embeddings=True,
                            )
                    return [[0.2] * 384 for _ in range(model_arg)], None

                with (
                    patch.object(pg_lib, "embed_texts_with_provider", side_effect=stale_worker_embed),
                    self.assertRaisesRegex(RuntimeError, "embedding_config changed"),
                ):
                    pg_lib.backfill_embeddings(test_uri, provider="fastembed-dml", commit_every=1)

                cfg_final = pg_lib.get_embedding_config(test_uri)
                self.assertIsNotNone(cfg_final)
                self.assertEqual(cfg_final["model_name"], "text-embedding-3-small")  # type: ignore[index]
                self.assertEqual(cfg_final["generation"], 2)  # type: ignore[index]
                with psycopg.connect(test_uri, autocommit=True) as conn:
                    stored_models = conn.execute(
                        "SELECT DISTINCT embedding_model FROM omega_library_old.chunks WHERE embedding IS NOT NULL"
                    ).fetchall()
                    self.assertEqual(stored_models, [("text-embedding-3-small",)])

                # P2-6/7 regressions: legacy oversized numeric chunk splits even without tiktoken and reconciles chunk_ordinal/total_chunks/chunk_count
                legacy_doc_sha = "legacy_oversized_doc_sha"
                sibling_text = "Introductory surviving sibling chunk."
                oversized_item = "[" + ",".join(str(i) for i in range(13)) + "]"
                oversized_text = " ".join([oversized_item] * 320)
                with psycopg.connect(test_uri, autocommit=True) as conn:
                    conn.execute(
                        """
                        INSERT INTO omega_library_old.documents (
                            doc_sha256, corpus, section, source_dir, rel_path, orig_ext,
                            title, byte_size, word_count, chunk_count, status
                        ) VALUES (%s, 'literature', 'legacy_split', 'legacy', 'legacy_oversized.md', '.md',
                                  'Legacy Oversized', %s, %s, 2, 'indexed')
                        """,
                        (legacy_doc_sha, len(sibling_text) + len(oversized_text), 324),
                    )
                    conn.execute(
                        """
                        INSERT INTO omega_library_old.chunks (
                            chunk_id, doc_sha256, corpus, section, chunk_ordinal, total_chunks,
                            word_count, embedding_text_sha256, text
                        ) VALUES
                        (%s, %s, 'literature', 'legacy_split', 0, 2, %s, %s, %s),
                        (%s, %s, 'literature', 'legacy_split', 1, 2, %s, %s, %s)
                        """,
                        (
                            f"{legacy_doc_sha}:c00000",
                            legacy_doc_sha,
                            len(sibling_text.split()),
                            pg_lib._sha256_text(sibling_text),
                            sibling_text,
                            f"{legacy_doc_sha}:c00001",
                            legacy_doc_sha,
                            len(oversized_text.split()),
                            pg_lib._sha256_text(oversized_text),
                            oversized_text,
                        ),
                    )

                sent_items: list[str] = []

                def fake_split_http(
                    base_url: str, api_key: str, payload: dict[str, object], **kwargs: object
                ) -> list[dict[str, object]]:
                    del base_url, api_key, kwargs
                    items = list(payload["input"])  # type: ignore[arg-type]
                    for item in items:
                        self.assertLessEqual(len(item.encode("utf-8")), 4000)
                    sent_items.extend(items)
                    unit_v = [0.0] * 384
                    unit_v[0] = 1.0
                    return [{"index": i, "embedding": unit_v} for i in range(len(items))]

                pg_lib._TIKTOKEN_ENCODERS.clear()
                with (
                    patch.dict("sys.modules", {"tiktoken": None, "openai": None}),
                    patch.object(pg_lib, "_post_embeddings_http", side_effect=fake_split_http),
                ):
                    pg_lib.backfill_embeddings(
                        test_uri,
                        provider="openai",
                        model_name="text-embedding-3-small",
                        api_key="sk-test",
                        batch_size=32,
                        commit_every=64,
                    )

                self.assertGreaterEqual(len(sent_items), 3)
                with psycopg.connect(test_uri, autocommit=True) as conn:
                    split_rows = conn.execute(
                        """
                        SELECT chunk_id, chunk_ordinal, total_chunks, embedding_model, embedding IS NOT NULL, text
                          FROM omega_library_old.chunks
                         WHERE doc_sha256 = %s
                         ORDER BY chunk_ordinal ASC, chunk_id ASC
                        """,
                        (legacy_doc_sha,),
                    ).fetchall()
                    doc_chunk_count = conn.execute(
                        "SELECT chunk_count FROM omega_library_old.documents WHERE doc_sha256 = %s",
                        (legacy_doc_sha,),
                    ).fetchone()
                total_n = len(split_rows)
                self.assertGreaterEqual(total_n, 4)
                self.assertEqual([int(r[1]) for r in split_rows], list(range(total_n)))
                self.assertEqual([int(r[2]) for r in split_rows], [total_n] * total_n)
                self.assertEqual(split_rows[0][5], sibling_text)
                self.assertEqual([str(r[3]) for r in split_rows], ["text-embedding-3-small"] * total_n)
                self.assertTrue(all(bool(r[4]) for r in split_rows))
                self.assertTrue(all(len(str(r[5]).encode("utf-8")) <= 4000 for r in split_rows))
                self.assertEqual(doc_chunk_count, (total_n,))
        finally:
            with psycopg.connect(norm_admin, autocommit=True) as admin_conn:
                admin_conn.execute(sql.SQL("DROP DATABASE IF EXISTS {} WITH (FORCE)").format(sql.Identifier(temp_db)))


if __name__ == "__main__":
    unittest.main()
