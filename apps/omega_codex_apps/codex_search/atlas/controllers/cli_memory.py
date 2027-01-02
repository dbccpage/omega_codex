"""CLI controller for Omega Codex local Research Memory and bounded packet builder."""

from __future__ import annotations

import argparse
import os
from collections.abc import Sequence
from pathlib import Path

from .container import AtlasContainer
from .presenters import emit_json_result, unwrap_or_value_error

DEFAULT_OPENAI_STORES = [
    "vs_6afe8c5b70008191b26eb42c46186f49",
    "vs_6aff20e304608191aae6483eab1d590b",
    "vs_6b0285ff175881918e93ad23bd423242",
]


def build_memory_parser(default_db: Path | None = None) -> argparse.ArgumentParser:
    if default_db is None:
        default_db = (
            Path(__file__).resolve().parents[5]
            / "apps"
            / "codex_search"
            / "omega_memory.sqlite3"
        )
    default_export = default_db.parent
    parser = argparse.ArgumentParser(
        description="Omega Codex PostgreSQL DAG Memory and bounded packets"
    )
    parser.add_argument(
        "--db",
        default=None,
        help="Explicit offline SQLite database; selecting this also selects the SQLite backend",
    )
    parser.add_argument(
        "--backend",
        choices=("postgres", "sqlite"),
        default=None,
        help="DAG store (default: local PostgreSQL; SQLite is an explicit offline cache)",
    )
    parser.add_argument(
        "--postgres-uri",
        dest="store_postgres_uri",
        default=None,
        help="Explicit localhost PostgreSQL connection; normally read from shared Studio settings",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_build = sub.add_parser(
        "build-db",
        help="Refresh committed DAG in PostgreSQL; explicit SQLite mode imports an offline bundle",
    )
    p_build.add_argument(
        "--export-dir",
        default=str(default_export),
        help="Directory containing export_summary.json and JSONL files (defaults to <repo_root>/omega_engine_applications/omega_codex_apps/codex_search)",
    )

    for direct in (
        p_build,
        sub.add_parser(
            "sync-dag",
            help="Stream a committed DAG edition directly into local PostgreSQL",
        ),
    ):
        direct.add_argument(
            "--revision", default="HEAD", help="Committed Git edition to refresh"
        )
        direct.add_argument("--batch-size", type=int, default=128)
        direct.add_argument(
            "--dry-run",
            action="store_true",
            help="Validate committed inputs without database writes",
        )

    p_get = sub.add_parser(
        "get-result",
        help="Lookup an exact claim ID, code, descriptive slug, or Lean theorem name",
    )
    p_get.add_argument(
        "identifier",
        help="Claim ID (e.g. OWE-20, DER-84), code, descriptive slug, or Lean theorem name",
    )
    p_get.add_argument(
        "--snapshot", default=None, help="Optional snapshot commit prefix"
    )

    p_dep = sub.add_parser(
        "get-dependencies", help="Traverse typed dependencies and discharge links"
    )
    p_dep.add_argument("result_id", help="Root claim ID (e.g. OWE-20, DER-9128)")
    p_dep.add_argument(
        "--depth", type=int, default=2, help="Traversal depth (default: 2)"
    )
    p_dep.add_argument(
        "--snapshot", default=None, help="Optional snapshot commit prefix"
    )
    p_dep.add_argument(
        "--term-cluster",
        action="store_true",
        help="Select up to ten claims with shared terms",
    )
    p_dep.add_argument(
        "--term",
        action="append",
        default=[],
        help="Require this root term in every selected claim",
    )
    p_dep.add_argument(
        "--include-non-deductive",
        action="store_true",
        help="Include motivates_bridge links",
    )

    p_edge = sub.add_parser(
        "get-edge",
        help="Lookup a DAG v2 EdgeTransitionV2 and its EdgeTermsDoc evidence",
    )
    p_edge.add_argument(
        "edge_id", help="Edge ID (e.g. EDGE::DER-102::derives::DER-704)"
    )
    p_edge.add_argument(
        "--snapshot", default=None, help="Optional snapshot commit prefix"
    )

    p_loc = sub.add_parser(
        "verify-locators",
        help="Inspect federated ArtifactLocator health and GateReceipt for a target",
    )
    p_loc.add_argument("target_id", help="Node or edge doc ID")
    p_loc.add_argument(
        "--target-kind", default="node", choices=("node", "edge_terms_doc")
    )
    p_loc.add_argument(
        "--snapshot", default=None, help="Optional snapshot commit prefix"
    )

    p_queue = sub.add_parser(
        "work-queue", help="Route indexed evidence into four research queues"
    )
    p_queue.add_argument("--queue", choices=("Q1", "Q2", "Q3", "Q4"))
    p_queue.add_argument("--snapshot")
    p_queue.add_argument(
        "--limit",
        type=int,
        default=10,
        help="Maximum sample per queue (0 gives counts)",
    )
    p_queue.add_argument(
        "--subject",
        default=None,
        help="Filter queued cards by subject key, code (e.g. 68Q45), or label",
    )

    p_delta = sub.add_parser(
        "embedding-delta", help="Compare active text hashes between indexed snapshots"
    )
    p_delta.add_argument("--from-snapshot", required=True)
    p_delta.add_argument(
        "--snapshot", help="Target snapshot (defaults to the latest indexed)"
    )
    p_delta.add_argument(
        "--limit", type=int, default=25, help="Maximum distinct new hashes to print"
    )

    p_card = sub.add_parser(
        "check-card", help="Check the five fields of one active claim section"
    )
    p_card.add_argument("result_id")
    p_card.add_argument(
        "path", help="Repository-relative path of the touched active Markdown"
    )
    p_card.add_argument("--snapshot")

    p_search = sub.add_parser(
        "search",
        help="Search result cards and bounded chunks via exact lookup + FTS5 BM25",
    )
    p_search.add_argument("query", help="Search query or theorem/claim question")
    p_search.add_argument("--limit", type=int, default=8, help="Max hits per category")
    p_search.add_argument(
        "--snapshot", default=None, help="Optional snapshot commit prefix"
    )
    p_search.add_argument(
        "--include-historical",
        action="store_true",
        help="Include tfqm_pinned and historical archive chunks",
    )
    p_search.add_argument(
        "--subject",
        default=None,
        help="Filter hits by controlled subject key, code (e.g. 68Q45), or label",
    )

    p_fetch = sub.add_parser(
        "fetch-source", help="Fetch exact source lines from Git at snapshot revision"
    )
    p_fetch.add_argument("path", help="Repository-relative file path")
    p_fetch.add_argument(
        "--revision", default="HEAD", help="Git revision (default: HEAD)"
    )
    p_fetch.add_argument("--start-line", type=int, default=None)
    p_fetch.add_argument("--end-line", type=int, default=None)

    p_pkt = sub.add_parser(
        "build-packet",
        help="Assemble a bounded, source-pinned evidence packet for a research question",
    )
    p_pkt.add_argument("question", help="Research question or target claim/theorem")
    p_pkt.add_argument(
        "--token-budget",
        type=int,
        default=3000,
        help="Local packet budget, up to 4000 estimated tokens (default: 3000)",
    )
    p_pkt.add_argument(
        "--snapshot", default=None, help="Optional snapshot commit prefix"
    )
    p_pkt.add_argument(
        "--include-historical",
        action="store_true",
        help="Include historical archive passages",
    )
    p_pkt.add_argument(
        "--subject",
        default=None,
        help="Optional subject filter across registered subject_systems",
    )

    p_oai = sub.add_parser(
        "openai-inventory",
        help="Inventory configured OpenAI vector stores (guarded by --allow-openai)",
    )
    p_oai.add_argument("--stores", nargs="*", default=DEFAULT_OPENAI_STORES)
    p_oai.add_argument(
        "--allow-openai",
        action="store_true",
        help="Explicitly permit external OpenAI API call",
    )

    p_oai_s = sub.add_parser(
        "openai-search",
        help="Direct OpenAI vector_stores.search query (guarded by --allow-openai)",
    )
    p_oai_s.add_argument("query", help="Search query")
    p_oai_s.add_argument("--stores", nargs="*", default=DEFAULT_OPENAI_STORES)
    p_oai_s.add_argument(
        "--limit", type=int, default=5, help="Max results per vector store"
    )
    p_oai_s.add_argument(
        "--allow-openai",
        action="store_true",
        help="Explicitly permit external OpenAI API call",
    )

    p_pg = sub.add_parser(
        "sync-postgres",
        help="Sync validated export bundle and 384-d embeddings to PostgreSQL",
    )
    p_pg.add_argument(
        "--export-dir",
        default=str(default_export),
        help="Directory containing export_summary.json and JSONL files (defaults to <repo_root>/omega_engine_applications/omega_codex_apps/codex_search)",
    )
    p_pg.add_argument(
        "--postgres-uri",
        default=None,
        help="PostgreSQL connection URI (defaults to OMEGA_POSTGRES_URI or DATABASE_URL env var)",
    )
    p_pg.add_argument(
        "--embedding-provider",
        choices=("fastembed", "openai", "none"),
        default="fastembed",
        help="384-d embedding provider (default: fastembed)",
    )
    p_pg.add_argument(
        "--embedding-model", default=None, help="Override embedding model identifier"
    )
    p_pg.add_argument(
        "--allow-model-switch",
        action="store_true",
        help="Permit syncing when PostgreSQL claim_versions already stores vectors from a different embedding model",
    )
    p_pg.add_argument(
        "--include-chunks",
        action="store_true",
        help="Also upload retrieval_chunks rows",
    )
    p_pg.add_argument(
        "--no-apply-schema",
        action="store_true",
        help="Skip applying supabase_research_memory_schema.sql",
    )
    return parser


def run_memory_cli(
    argv: Sequence[str] | None = None, repo_root: Path | None = None
) -> int:
    root = (
        Path(repo_root).resolve() if repo_root else Path(__file__).resolve().parents[5]
    )
    default_db = root / "apps" / "codex_search" / "omega_memory.sqlite3"
    parser = build_memory_parser(default_db=default_db)
    args = parser.parse_args(list(argv) if argv is not None else None)
    backend = args.backend or ("sqlite" if args.db is not None else "postgres")
    if args.backend == "postgres" and args.db is not None:
        parser.error("--db is an offline SQLite option; omit it for PostgreSQL")
    db_path = Path(args.db).resolve() if args.db is not None else None
    container = AtlasContainer(
        repo_root=root,
        db_path=db_path,
        backend=backend,
        postgres_uri=args.store_postgres_uri,
    )

    if args.cmd in {"build-db", "sync-dag"} and backend == "postgres":
        res = container.sync_dag(args.revision, args.batch_size, args.dry_run)
    elif args.cmd == "sync-dag":
        parser.error("sync-dag requires the PostgreSQL backend")
    elif args.cmd == "build-db":
        if args.dry_run:
            parser.error("SQLite build-db does not support --dry-run")
        res = unwrap_or_value_error(
            container.build_memory_db().execute(Path(args.export_dir).resolve())
        )
    elif args.cmd == "get-result":
        res = unwrap_or_value_error(
            container.get_result().execute(args.identifier, snapshot=args.snapshot)
        )
    elif args.cmd == "get-dependencies":
        if args.term_cluster or args.term:
            res = unwrap_or_value_error(
                container.get_term_cluster().execute(
                    args.result_id, args.depth, args.snapshot, args.term
                )
            )
        else:
            res = unwrap_or_value_error(
                container.get_dependencies().execute(
                    args.result_id,
                    depth=args.depth,
                    snapshot=args.snapshot,
                    include_non_deductive=args.include_non_deductive,
                )
            )
    elif args.cmd == "get-edge":
        res = unwrap_or_value_error(
            container.get_edge().execute(args.edge_id, snapshot=args.snapshot)
        )
    elif args.cmd == "verify-locators":
        res = unwrap_or_value_error(
            container.verify_locators().execute(
                args.target_id, target_kind=args.target_kind, snapshot=args.snapshot
            )
        )
    elif args.cmd == "work-queue":
        res = unwrap_or_value_error(
            container.work_queue().execute(
                args.snapshot, args.queue, args.limit, subject=args.subject
            )
        )
    elif args.cmd == "embedding-delta":
        res = unwrap_or_value_error(
            container.embedding_delta().execute(
                args.from_snapshot, args.snapshot, args.limit
            )
        )
    elif args.cmd == "check-card":
        res = unwrap_or_value_error(
            container.check_card().execute(args.result_id, args.path, args.snapshot)
        )
    elif args.cmd == "search":
        res = unwrap_or_value_error(
            container.search_memory().execute(
                args.query,
                limit=args.limit,
                snapshot=args.snapshot,
                include_historical=args.include_historical,
                subject=args.subject,
            )
        )
    elif args.cmd == "fetch-source":
        res = unwrap_or_value_error(
            container.fetch_source().execute(
                args.path,
                revision=args.revision,
                start_line=args.start_line,
                end_line=args.end_line,
            )
        )
    elif args.cmd == "build-packet":
        if not 0 < args.token_budget <= 4000:
            parser.error(
                "build-packet requires a positive budget of at most 4000 estimated tokens"
            )
        pkt = unwrap_or_value_error(
            container.build_packet().execute(
                args.question,
                token_budget=args.token_budget,
                snapshot=args.snapshot,
                include_historical=args.include_historical,
                max_budget=4000,
                subject=args.subject,
            )
        )
        res = pkt.to_dict()
    elif args.cmd == "openai-inventory":
        api_key = os.environ.get("OPENAI_API_KEY", "")
        res = unwrap_or_value_error(
            container.openai_inventory().execute(
                args.stores, args.allow_openai, api_key
            )
        )
    elif args.cmd == "openai-search":
        api_key = os.environ.get("OPENAI_API_KEY", "")
        res = unwrap_or_value_error(
            container.openai_search().execute(
                args.query, args.stores, args.limit, args.allow_openai, api_key
            )
        )
    elif args.cmd == "sync-postgres":
        pg_uri = (
            (args.postgres_uri or "").strip()
            or os.environ.get("OMEGA_POSTGRES_URI", "").strip()
            or os.environ.get("DATABASE_URL", "").strip()
        )
        if not pg_uri:
            raise ValueError(
                "PostgreSQL URI is required via --postgres-uri, OMEGA_POSTGRES_URI, or DATABASE_URL"
            )
        api_key = os.environ.get("OPENAI_API_KEY", "")
        uc = container.sync_postgres(
            pg_uri,
            embedding_provider=args.embedding_provider,
            embedding_model=args.embedding_model,
            openai_api_key=api_key,
        )
        res = unwrap_or_value_error(
            uc.execute(
                Path(args.export_dir).resolve(),
                apply_schema=not args.no_apply_schema,
                include_chunks=args.include_chunks,
                allow_model_switch=args.allow_model_switch,
            )
        )
    else:
        raise ValueError(f"Unknown command: {args.cmd}")

    emit_json_result(res, compact=(args.cmd == "build-packet"))
    return 0
