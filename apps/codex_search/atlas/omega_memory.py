#!/usr/bin/env python3
"""Local SQLite + FTS5 Research Memory & Bounded Evidence Packet Builder for Omega Codex.

Thin backward-compatible facade delegating to the Clean Architecture layers under `apps.codex_search.atlas`.
"""
from __future__ import annotations

import os
from pathlib import Path
import sqlite3
import sys
from typing import Any

_REPO_ROOT = str(Path(__file__).resolve().parents[3])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from apps.codex_search.atlas.controllers import DEFAULT_OPENAI_STORES, run_memory_cli, unwrap_or_value_error
from apps.codex_search.atlas.controllers.container import AtlasContainer
from apps.codex_search.atlas.domain.models import (
    TOKEN_ESTIMATE_METHOD,
    ExportSummary,
    ResultCard,
    estimate_tokens,
    packet_wire_size,
)
from apps.codex_search.atlas.domain.ports import ValidatedExportBundle
from apps.codex_search.atlas.domain.services import sanitize_fts_query
from apps.codex_search.atlas.infrastructure import (
    init_db,
    resolve_snapshot_on_conn,
    verified_export_lines as _verified_export_lines,
)


def _default_repo_root() -> Path:
    return Path(__file__).resolve().parents[3]


def _container(db_path: Path, repo_root: Path | None = None) -> AtlasContainer:
    return AtlasContainer(repo_root=repo_root or _default_repo_root(), db_path=Path(db_path))


def _validate_export_bundle(export_dir: Path) -> tuple[dict[str, Any], str, Path, Path, Path, Path]:
    from apps.codex_search.atlas.infrastructure import FileSystemExportBundleReader

    bundle = unwrap_or_value_error(FileSystemExportBundleReader().validate_bundle(Path(export_dir)))
    return (
        bundle.summary.raw,
        bundle.snapshot_revision,
        bundle.cards_path,
        bundle.sections_path,
        bundle.chunks_path,
        bundle.manifest_path,
    )


def cmd_build_db(export_dir: Path, db_path: Path) -> dict[str, Any]:
    summary_raw, snap, cards_file, sec_file, chk_file, man_file = _validate_export_bundle(Path(export_dir))
    summary = unwrap_or_value_error(ExportSummary.from_dict(summary_raw))
    bundle = ValidatedExportBundle(
        summary=summary,
        snapshot_revision=snap,
        cards_path=cards_file,
        sections_path=sec_file,
        chunks_path=chk_file,
        manifest_path=man_file,
    )
    return unwrap_or_value_error(_container(db_path).build_memory_db().execute_validated(bundle))


def get_latest_snapshot(conn: sqlite3.Connection, requested: str | None = None) -> str:
    return unwrap_or_value_error(resolve_snapshot_on_conn(conn, requested))


def cmd_get_result(
    db_path: Path, identifier: str, snapshot: str | None = None, follow_discharge: bool = True
) -> dict[str, Any]:
    return unwrap_or_value_error(
        _container(db_path).get_result().execute(identifier, snapshot=snapshot, follow_discharge=follow_discharge)
    )


def cmd_get_dependencies(db_path: Path, result_id: str, depth: int = 2, snapshot: str | None = None) -> dict[str, Any]:
    return unwrap_or_value_error(
        _container(db_path).get_dependencies().execute(result_id, depth=depth, snapshot=snapshot)
    )


def term_cluster(
    db_path: Path, result_id: str, depth: int, snapshot: str | None, terms: list[str]
) -> dict[str, Any]:
    return unwrap_or_value_error(
        _container(db_path).get_term_cluster().execute(result_id, depth, snapshot, terms)
    )


def work_queue(card: dict[str, Any]) -> tuple[str, str] | None:
    assignment = ResultCard.from_dict(card).classify_work_queue()
    return assignment.as_tuple() if assignment is not None else None


def cmd_work_queue(
    db_path: Path,
    snapshot: str | None,
    queue: str | None,
    limit: int,
    subject: str | None = None,
) -> dict[str, Any]:
    return unwrap_or_value_error(_container(db_path).work_queue().execute(snapshot, queue, limit, subject=subject))


def cmd_embedding_delta(db_path: Path, previous: str, current: str | None, limit: int) -> dict[str, Any]:
    return unwrap_or_value_error(_container(db_path).embedding_delta().execute(previous, current, limit))


def cmd_check_card(
    db_path: Path, result_id: str, path: str, snapshot: str | None, repo_root: Path
) -> dict[str, Any]:
    return unwrap_or_value_error(_container(db_path, repo_root=repo_root).check_card().execute(result_id, path, snapshot))


def cmd_search(
    db_path: Path,
    query: str,
    limit: int = 10,
    snapshot: str | None = None,
    include_historical: bool = False,
    subject: str | None = None,
) -> dict[str, Any]:
    return unwrap_or_value_error(
        _container(db_path).search_memory().execute(
            query,
            limit=limit,
            snapshot=snapshot,
            include_historical=include_historical,
            subject=subject,
        )
    )


def cmd_fetch_source(
    repo_root: Path,
    path: str,
    revision: str = "HEAD",
    start_line: int | None = None,
    end_line: int | None = None,
) -> dict[str, Any]:
    container = AtlasContainer(repo_root=repo_root)
    return unwrap_or_value_error(
        container.fetch_source().execute(path, revision=revision, start_line=start_line, end_line=end_line)
    )


def _warnings_for_card(c: dict[str, Any]) -> list[str]:
    return ResultCard.from_dict(c).missing_evidence_warnings()


def cmd_build_packet(
    db_path: Path,
    question: str,
    token_budget: int = 3000,
    snapshot: str | None = None,
    include_historical: bool = False,
) -> dict[str, Any]:
    pkt = unwrap_or_value_error(
        _container(db_path).build_packet().execute(
            question, token_budget=token_budget, snapshot=snapshot, include_historical=include_historical
        )
    )
    return pkt.to_dict()


def cmd_openai_inventory(store_ids: list[str], allow_openai: bool) -> dict[str, Any]:
    api_key = os.environ.get("OPENAI_API_KEY", "")
    container = AtlasContainer(repo_root=_default_repo_root())
    return unwrap_or_value_error(container.openai_inventory().execute(store_ids, allow_openai, api_key))


def cmd_openai_search(query: str, store_ids: list[str], max_num_results: int, allow_openai: bool) -> dict[str, Any]:
    api_key = os.environ.get("OPENAI_API_KEY", "")
    container = AtlasContainer(repo_root=_default_repo_root())
    return unwrap_or_value_error(
        container.openai_search().execute(query, store_ids, max_num_results, allow_openai, api_key)
    )


def main() -> None:
    raise SystemExit(run_memory_cli(sys.argv[1:], repo_root=_default_repo_root()))


if __name__ == "__main__":
    main()
