"""CLI entrypoint for ingesting dag/derivation_dag.json and atlas/ into PostgreSQL."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from datetime import UTC, datetime
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_studio.backend.application import IngestCorpusSnapshotUseCase
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import Err
from omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.filesystem import LocalRepoCorpusSource
from omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.persistence import (
    PersistenceConfig,
    PostgresCorpusIngestRepository,
    create_session_factory,
    create_studio_engine,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Ingest Omega Codex DAG and Atlas into PostgreSQL.")
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    parser.add_argument(
        "--recorded-at",
        default=datetime.now(UTC).isoformat(),
        help="ISO-8601 timestamp recorded for new SCD Type 2 intervals.",
    )
    parser.add_argument(
        "--toolchain-sha256",
        default=hashlib.sha256(b"codex-studio-slice2-default").hexdigest(),
    )
    args = parser.parse_args(argv)

    config = PersistenceConfig.from_env()
    engine = create_studio_engine(config)
    try:
        repo = PostgresCorpusIngestRepository(
            engine=engine,
            session_factory=create_session_factory(engine),
        )
        source = LocalRepoCorpusSource(args.repo_root.resolve())
        result = IngestCorpusSnapshotUseCase(
            source_port=source,
            repository_port=repo,
            toolchain_sha256=args.toolchain_sha256,
        ).run(args.recorded_at)

        if isinstance(result, Err):
            err = result.unwrap_err()
            print(json.dumps({"status": "ERROR", "code": err.code.value, "message": err.message}))
            return 1

        receipt = result.unwrap()
        print(
            json.dumps(
                {
                    "status": "OK",
                    "rev_seq": receipt.rev_seq,
                    "snapshot_sha256": receipt.snapshot_sha256.value,
                    "reused_existing_rev": receipt.reused_existing_rev,
                    "node_count": receipt.node_count,
                    "edge_count": receipt.edge_count,
                    "term_count": receipt.term_count,
                    "atlas_file_count": receipt.atlas_file_count,
                    "rows_inserted": receipt.rows_inserted,
                    "rows_closed": receipt.rows_closed,
                },
                indent=2,
            )
        )
        return 0
    finally:
        engine.dispose()


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
