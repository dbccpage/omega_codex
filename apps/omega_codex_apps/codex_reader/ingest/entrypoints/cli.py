"""CLI composition root for Omega Codex Reader ingestion, Supabase bootstrap, and preview export."""

from __future__ import annotations

import argparse
from dataclasses import asdict
import json
import os
from pathlib import Path
import sys

from ..infrastructure.git_source_adapter import SubprocessGitSourceAdapter
from ..infrastructure.local_preview_exporter import export_local_preview_bundle
from ..infrastructure.postgres_snapshot_repo import PostgresSnapshotRepository
from ..infrastructure.snapshot_parser_adapter import GitAtlasSnapshotParser
from ..infrastructure.supabase_storage_adapter import SupabaseStorageBlobAdapter
from ..use_cases.build_snapshot import BuildSnapshotUseCase, summarize_bundle
from ..use_cases.publish_snapshot import PublishSnapshotUseCase


def _default_repo_root() -> Path:
    return Path(__file__).resolve().parents[5]


def _default_migrations_dir() -> Path:
    return Path(__file__).resolve().parents[2] / "sql" / "migrations"


def _default_ssl_cert() -> Path | None:
    cert = Path(__file__).resolve().parents[2] / "certs" / "prod-ca-2021.crt"
    return cert if cert.is_file() else None


def _resolve_supabase_secret_key() -> str:
    return (
        os.environ.get("SUPABASE_SERVICE_ROLE_KEY", "").strip()
        or os.environ.get("SUPABASE_SECRET_KEY", "").strip()
    )


def _load_env_defaults(repo_root: Path) -> None:
    """Populate unset environment variables from local .env files without logging secrets."""
    for candidate in (repo_root / "apps" / "codex_reader" / ".env", repo_root / ".env"):
        if not candidate.is_file():
            continue
        for raw_line in candidate.read_text(encoding="utf-8", errors="replace").splitlines():
            line = raw_line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            key = k.strip()
            val = v.strip().strip('"').strip("'")
            if key and key not in os.environ:
                os.environ[key] = val


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="codex-reader-ingest",
        description="Bootstrap Supabase, verify parity, export preview, or publish a pinned Omega Codex Reader snapshot.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=_default_repo_root(),
        help="Path to omega_codex Git checkout.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    boot = sub.add_parser("bootstrap-supabase", help="Apply SQL migrations and ensure private Storage bucket.")
    boot.add_argument(
        "--migrations-dir",
        type=Path,
        default=_default_migrations_dir(),
    )

    for name in ("verify-parity", "export-preview", "publish"):
        sp = sub.add_parser(name)
        sp.add_argument("--revision", required=True, help="Committed Git revision SHA or ref.")
        sp.add_argument(
            "--allow-dirty-worktree",
            action="store_true",
            help="Allow building a committed Git revision even if local working tree has edits.",
        )
        if name == "export-preview":
            sp.add_argument(
                "--out",
                type=Path,
                required=True,
                help="Output directory for local Vite preview JSON & wall assets.",
            )
            sp.add_argument("--max-blobs", type=int, default=250)
        if name == "publish":
            sp.add_argument(
                "--skip-bootstrap",
                action="store_true",
                help="Skip running SQL migrations & bucket check before publishing.",
            )

    args = parser.parse_args(argv)
    _load_env_defaults(args.repo_root)

    if args.command == "bootstrap-supabase":
        db_url = os.environ.get("DATABASE_URL", "").strip()
        sb_url = os.environ.get("SUPABASE_URL", "").strip()
        sb_key = _resolve_supabase_secret_key()
        if not db_url or not sb_url or not sb_key:
            print(
                json.dumps(
                    {
                        "status": "ERROR",
                        "code": "MISSING_CREDENTIALS",
                        "message": "Set DATABASE_URL, SUPABASE_URL, and SUPABASE_SERVICE_ROLE_KEY (or SUPABASE_SECRET_KEY) in .env or environment.",
                    },
                    indent=2,
                ),
                file=sys.stderr,
            )
            return 1
        repo = PostgresSnapshotRepository(db_url, sslrootcert=_default_ssl_cert())
        mig_res = repo.apply_migrations(args.migrations_dir)
        if mig_res.is_err():
            print(
                json.dumps(
                    {
                        "status": "ERROR",
                        "code": mig_res.error.code.value,
                        "message": mig_res.error.message,
                    },
                    indent=2,
                ),
                file=sys.stderr,
            )
            return 1
        blob_store = SupabaseStorageBlobAdapter(sb_url, sb_key)
        bucket_res = blob_store.ensure_private_bucket()
        if bucket_res.is_err():
            print(
                json.dumps(
                    {
                        "status": "ERROR",
                        "code": bucket_res.error.code.value,
                        "message": bucket_res.error.message,
                    },
                    indent=2,
                ),
                file=sys.stderr,
            )
            return 1
        print(
            json.dumps(
                {
                    "status": "OK",
                    "migrations_applied": mig_res.value,
                    "storage_bucket": "codex-reader (private)",
                },
                indent=2,
            )
        )
        return 0

    git_adapter = SubprocessGitSourceAdapter(args.repo_root)
    parser_adapter = GitAtlasSnapshotParser()
    build_uc = BuildSnapshotUseCase(git_adapter, parser_adapter)

    bundle_res = build_uc.execute(
        args.revision, allow_dirty_worktree=bool(args.allow_dirty_worktree)
    )
    if bundle_res.is_err():
        print(
            json.dumps(
                {
                    "status": "ERROR",
                    "code": bundle_res.error.code.value,
                    "message": bundle_res.error.message,
                },
                indent=2,
            ),
            file=sys.stderr,
        )
        return 1

    bundle = bundle_res.value
    report = summarize_bundle(bundle)

    if args.command == "verify-parity":
        print(json.dumps({"status": "OK", "report": asdict(report)}, indent=2))
        return 0

    if args.command == "export-preview":
        exp_res = export_local_preview_bundle(
            bundle, git_adapter, args.out, max_preview_blobs=args.max_blobs
        )
        if exp_res.is_err():
            print(
                json.dumps(
                    {
                        "status": "ERROR",
                        "code": exp_res.error.code.value,
                        "message": exp_res.error.message,
                    },
                    indent=2,
                ),
                file=sys.stderr,
            )
            return 1
        print(
            json.dumps(
                {"status": "OK", "report": asdict(report), "preview": exp_res.value},
                indent=2,
            )
        )
        return 0

    if args.command == "publish":
        db_url = os.environ.get("DATABASE_URL", "").strip()
        sb_url = os.environ.get("SUPABASE_URL", "").strip()
        sb_key = _resolve_supabase_secret_key()
        if not db_url or not sb_url or not sb_key:
            print(
                json.dumps(
                    {
                        "status": "ERROR",
                        "code": "MISSING_CREDENTIALS",
                        "message": "DATABASE_URL, SUPABASE_URL, and SUPABASE_SERVICE_ROLE_KEY (or SUPABASE_SECRET_KEY) are required for publish.",
                    },
                    indent=2,
                ),
                file=sys.stderr,
            )
            return 1
        repo = PostgresSnapshotRepository(db_url, sslrootcert=_default_ssl_cert())
        blob_store = SupabaseStorageBlobAdapter(sb_url, sb_key)
        if not args.skip_bootstrap:
            mig_res = repo.apply_migrations(_default_migrations_dir())
            if mig_res.is_err():
                print(
                    json.dumps(
                        {
                            "status": "ERROR",
                            "code": mig_res.error.code.value,
                            "message": mig_res.error.message,
                        },
                        indent=2,
                    ),
                    file=sys.stderr,
                )
                return 1
            b_res = blob_store.ensure_private_bucket()
            if b_res.is_err():
                print(
                    json.dumps(
                        {
                            "status": "ERROR",
                            "code": b_res.error.code.value,
                            "message": b_res.error.message,
                        },
                        indent=2,
                    ),
                    file=sys.stderr,
                )
                return 1

        pub_uc = PublishSnapshotUseCase(git_adapter, blob_store, repo)
        pub_res = pub_uc.execute(bundle)
        if pub_res.is_err():
            print(
                json.dumps(
                    {
                        "status": "ERROR",
                        "code": pub_res.error.code.value,
                        "message": pub_res.error.message,
                    },
                    indent=2,
                ),
                file=sys.stderr,
            )
            return 1
        print(json.dumps({"status": "OK", "receipt": asdict(pub_res.value)}, indent=2))
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
