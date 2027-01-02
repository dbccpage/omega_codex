"""Resolve the explicitly local PostgreSQL database shared with Codex Studio."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

from dotenv import dotenv_values
from psycopg.conninfo import conninfo_to_dict, make_conninfo

from omega_engine_applications.omega_codex_apps.codex_search.pg_library.ingest import normalize_pg_uri


def local_postgres_dsn(repo_root: Path, explicit: str | None = None) -> str:
    selected = os.environ.get("CODEX_STUDIO_ENV_FILE")
    env_file = Path(selected) if selected else repo_root / ".env"
    if not selected and not env_file.is_file():
        common = subprocess.check_output(
            ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
            cwd=repo_root,
            text=True,
        ).strip()
        env_file = Path(common).parent / ".env"
    env = {**dotenv_values(env_file), **os.environ}
    raw = explicit or next(
        (
            env[k]
            for k in (
                "CODEX_STUDIO_DATABASE_URL",
                "LOCAL_POSTGRES_URI",
                "OMEGA_POSTGRES_URI",
            )
            if env.get(k)
        ),
        "postgresql://postgres@127.0.0.1:5432/omega_codex",
    )
    args = conninfo_to_dict(
        normalize_pg_uri(raw.replace("postgresql+psycopg://", "postgresql://", 1))
    )
    host = args.get("host", "127.0.0.1")
    addr = args.get("hostaddr", "::1" if host == "::1" else "127.0.0.1")
    if host not in {"127.0.0.1", "localhost", "::1"} or addr not in {
        "127.0.0.1",
        "::1",
    }:
        raise ValueError(
            "The default DAG store requires an explicit localhost PostgreSQL connection"
        )
    if args.get("service") or env.get("PGSERVICE"):
        raise ValueError(
            "PostgreSQL service indirection is not supported by the local DAG store"
        )
    args.update(
        host=host, hostaddr=addr, connect_timeout="4", application_name="codex-dag"
    )
    args.setdefault("dbname", "omega_codex")
    return make_conninfo(**args)
