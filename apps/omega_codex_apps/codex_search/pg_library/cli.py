"""CLI entrypoint for PostgreSQL 19 Pattern-2 `omega_library_old` management."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
from typing import Any

from dotenv import load_dotenv

from .ingest import (
    apply_library_schema,
    backfill_embeddings,
    build_binary_hnsw_index,
    embed_texts_with_provider,
    get_embedding_config,
    get_library_stats,
    ingest_directory,
    resolve_embedding_model_name,
    search_chunks,
)
from .openai_import import DEFAULT_OPENAI_STORE_IDS, import_openai_vector_stores

REPO_ROOT = Path(__file__).resolve().parents[4]
DEFAULT_ENV_PATH = REPO_ROOT / ".env"


def _resolve_uri(explicit: str | None) -> str:
    if DEFAULT_ENV_PATH.is_file():
        load_dotenv(DEFAULT_ENV_PATH, override=False)
    uri = (
        (explicit or "").strip()
        or os.environ.get("LOCAL_POSTGRES_URI", "").strip()
        or os.environ.get("OMEGA_POSTGRES_URI", "").strip()
    )
    if not uri:
        raise ValueError("PostgreSQL URI is required via --postgres-uri, LOCAL_POSTGRES_URI, or OMEGA_POSTGRES_URI")
    return uri


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Omega Library PG19 + pgvector Pattern-2 manager")
    parser.add_argument("--postgres-uri", default=None, help="PostgreSQL URI (defaults to LOCAL_POSTGRES_URI)")
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("init-schema", help="Apply omega_library_old schema and Pattern-2 search functions")

    p_ing = sub.add_parser("ingest-dir", help="Scan, quarantine HTML/invalid PDFs, chunk, and insert into PG")
    p_ing.add_argument("--dir", required=True, help="Directory to scan recursively")
    p_ing.add_argument("--corpus", default="literature")
    p_ing.add_argument("--section", default=None)
    p_ing.add_argument("--chunk-words", type=int, default=320)
    p_ing.add_argument("--overlap-words", type=int, default=24)
    p_ing.add_argument("--commit-every-docs", type=int, default=100)
    p_ing.add_argument("--max-files", type=int, default=None)

    p_emb = sub.add_parser("embed-backfill", help="Compute 384-d halfvec embeddings where NULL")
    p_emb.add_argument(
        "--provider",
        choices=("fastembed-dml", "fastembed-cpu", "openai", "nvidia"),
        default="fastembed-dml",
    )
    p_emb.add_argument("--model", default=None)
    p_emb.add_argument("--batch-size", type=int, default=64)
    p_emb.add_argument("--commit-every", type=int, default=1024)
    p_emb.add_argument("--max-chunks", type=int, default=None)
    p_emb.add_argument("--build-hnsw", action="store_true", help="Build Pattern-2 binary HNSW index after backfill")
    p_emb.add_argument(
        "--reset-embeddings",
        action="store_true",
        help="Clear existing embeddings and HNSW index before switching embedding models",
    )

    p_hnsw = sub.add_parser("build-hnsw", help="Create binary_quantize(embedding)::bit(384) HNSW index")
    p_hnsw.add_argument("--maintenance-work-mem", default="64MB")
    p_hnsw.add_argument("--m", type=int, default=12)
    p_hnsw.add_argument("--ef-construction", type=int, default=64)

    p_src = sub.add_parser("search", help="Run two-stage Pattern-2 Hybrid RRF search")
    p_src.add_argument("query")
    p_src.add_argument("--corpus", default=None)
    p_src.add_argument("--section", default=None)
    p_src.add_argument("--limit", type=int, default=8)
    p_src.add_argument("--candidate-pool", type=int, default=80)
    p_src.add_argument("--lexical-only", action="store_true")
    p_src.add_argument(
        "--provider",
        choices=("fastembed-dml", "fastembed-cpu", "openai", "nvidia"),
        default=None,
    )
    p_src.add_argument("--model", default=None, help="Embedding model identifier (defaults to persisted embedding_config)")

    sub.add_parser("stats", help="Print omega_library_old document/chunk/index counts and sizes")

    p_oai = sub.add_parser(
        "import-openai-stores",
        help="Resumably export and SHA-deduplicate OpenAI Vector Store files into PG19 omega_library_old",
    )
    p_oai.add_argument("--stores", nargs="+", default=list(DEFAULT_OPENAI_STORE_IDS))
    p_oai.add_argument("--workers", type=int, default=12)
    p_oai.add_argument("--commit-every", type=int, default=100)
    p_oai.add_argument("--max-files", type=int, default=None)
    p_oai.add_argument(
        "--ledger-path",
        default=str(REPO_ROOT / "apps" / "codex_search" / "state" / "upload_ledger.jsonl"),
        help="Optional upload_ledger.jsonl for zero-HTTP SHA pre-deduplication",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    uri = _resolve_uri(args.postgres_uri)
    out: Any
    exit_code = 0

    if args.cmd == "init-schema":
        apply_library_schema(uri)
        out = {"status": "OK", "schema": "omega_library_old"}
    elif args.cmd == "ingest-dir":
        out = ingest_directory(
            uri,
            Path(args.dir),
            corpus=args.corpus,
            section=args.section,
            chunk_words=args.chunk_words,
            overlap_words=args.overlap_words,
            commit_every_docs=args.commit_every_docs,
            max_files=args.max_files,
        )
    elif args.cmd == "embed-backfill":
        api_key = ""
        base_url = ""
        if args.provider == "openai":
            api_key = os.environ.get("OPENAI_API_KEY", "")
        elif args.provider == "nvidia":
            api_key = os.environ.get("NVIDIA_API_KEY", "")
            base_url = os.environ.get("NVIDIA_BASE_URL", "")
        out = backfill_embeddings(
            uri,
            provider=args.provider,
            model_name=args.model,
            batch_size=args.batch_size,
            commit_every=args.commit_every,
            max_chunks=args.max_chunks,
            api_key=api_key,
            base_url=base_url,
            build_hnsw=args.build_hnsw,
            reset_embeddings=args.reset_embeddings,
        )
    elif args.cmd == "build-hnsw":
        out = build_binary_hnsw_index(
            uri,
            maintenance_work_mem=args.maintenance_work_mem,
            m=args.m,
            ef_construction=args.ef_construction,
        )
    elif args.cmd == "search":
        qvec: list[float] | None = None
        expected_model: str | None = None
        if not args.lexical_only:
            cfg = get_embedding_config(uri)
            if args.provider is None and args.model is None:
                search_provider = cfg["provider"] if cfg else "fastembed-dml"
                search_model = cfg["model_name"] if cfg else resolve_embedding_model_name(search_provider, None)
            else:
                search_provider = args.provider or (cfg["provider"] if cfg else "fastembed-dml")
                search_model = resolve_embedding_model_name(search_provider, args.model)
                if cfg is not None and search_model != cfg["model_name"]:
                    raise ValueError(
                        f"Configured omega_library_old model is {cfg['model_name']!r}, cannot query with {search_model!r}"
                    )
            expected_model = search_model
            api_key = (
                os.environ.get("OPENAI_API_KEY", "")
                if search_provider == "openai"
                else (os.environ.get("NVIDIA_API_KEY", "") if search_provider == "nvidia" else "")
            )
            base_url = os.environ.get("NVIDIA_BASE_URL", "") if search_provider == "nvidia" else ""
            vecs, _ = embed_texts_with_provider(
                [args.query],
                provider=search_provider,
                model_name=search_model,
                api_key=api_key,
                base_url=base_url,
                input_type="query",
            )
            qvec = vecs[0]
        hits = search_chunks(
            uri,
            args.query,
            query_embedding=qvec,
            expected_model=expected_model,
            corpus=args.corpus,
            section=args.section,
            limit=args.limit,
            candidate_pool=args.candidate_pool,
        )
        out = {"query": args.query, "hits": hits}
    elif args.cmd == "stats":
        out = get_library_stats(uri)
    elif args.cmd == "import-openai-stores":
        api_key = os.environ.get("OPENAI_API_KEY", "").strip()
        out = import_openai_vector_stores(
            uri,
            args.stores,
            api_key=api_key,
            workers=args.workers,
            commit_every=args.commit_every,
            max_files=args.max_files,
            ledger_path=Path(args.ledger_path) if args.ledger_path else None,
        )
        failed_count = int((out.get("totals") or {}).get("failed") or 0)
        if out.get("status") != "OK" or failed_count > 0:
            exit_code = 1
    else:
        raise ValueError(f"Unknown command: {args.cmd}")

    print(json.dumps(out, indent=2, ensure_ascii=False))
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
