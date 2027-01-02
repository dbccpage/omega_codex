#!/usr/bin/env python3
"""Repeatable local Research Memory & Markdown/Source Exporter for Omega Codex.

Thin backward-compatible facade delegating to the Clean Architecture layers under `omega_engine_applications.omega_codex_apps.codex_search.atlas`.
"""
from __future__ import annotations

from contextlib import contextmanager
import json
from pathlib import Path
import sys
from typing import Any, Callable, Iterator, Tuple

_REPO_ROOT = str(Path(__file__).resolve().parents[4])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers import run_exporter_cli, unwrap_or_value_error
from omega_engine_applications.omega_codex_apps.codex_search.atlas.controllers.container import AtlasContainer
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    CARD_FIELD,
    CARD_FIELDS,
    CARD_HEADING,
    WITNESS_LINE,
    add_source_pointer,
    build_claim_contract as _build_claim_contract,
    build_result_cards as _build_result_cards,
    canonical_claim,
    card_fields,
    classify_section_claims as _classify_section_claims,
    classify_source_file as _classify_source_file,
    dag_source_lines,
    normalize_claim_token,
    resolve_discharging_nodes,
    resolve_evidence_state as _resolve_evidence_state,
    section_witnesses,
    slugify,
    split_markdown_sections as _split_markdown_sections,
    split_section_into_bounded_chunks as _split_section_into_bounded_chunks,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure import SubprocessGitRepository, file_sha256


def resolve_evidence_state(
    nid: str,
    nodes_by_id: dict[str, Any],
    audit_by_id: dict[str, Any],
    in_edges: dict[str, list[dict[str, Any]]],
    tracked_set: set[str],
    reloc_map: dict[str, str],
    git_json_loader: Callable[[str], dict[str, Any] | None],
    source_digest: Callable[[str], str],
) -> dict[str, Any]:
    return _resolve_evidence_state(
        nid=nid,
        nodes_by_id=nodes_by_id,
        audit_by_id=audit_by_id,
        in_edges=in_edges,
        tracked_set=tracked_set,
        reloc_map=reloc_map,
        git_json_loader=git_json_loader,
        source_digest=source_digest,
    ).to_dict()


def classify_source_file(rel_path: str, owners: list[str], nodes_by_id: dict[str, Any]) -> tuple[str, str, str, str, str]:
    return _classify_source_file(rel_path, owners, nodes_by_id).as_tuple()


def split_markdown_sections(md_text: str) -> list[dict[str, Any]]:
    return [sec.to_dict() for sec in _split_markdown_sections(md_text)]


def split_section_into_bounded_chunks(
    body: str,
    sec_line_start: int,
    max_body_words: int,
) -> list[dict[str, Any]]:
    return [chk.to_dict() for chk in _split_section_into_bounded_chunks(body, sec_line_start, max_body_words)]


def classify_section_claims(
    heading_path: list[str],
    body: str,
    doc_owners: list[str],
    rel_path: str,
    nodes_by_id: dict[str, Any],
) -> tuple[list[str], list[str], list[str], str]:
    return _classify_section_claims(heading_path, body, doc_owners, rel_path, nodes_by_id).as_tuple()


def build_claim_contract(
    cid: str,
    nodes_by_id: dict[str, Any],
    audit_by_id: dict[str, Any],
    in_edges: dict[str, list[dict[str, Any]]],
    evidence_state_by_id: dict[str, Any] | None = None,
) -> dict[str, Any]:
    return _build_claim_contract(cid, nodes_by_id, audit_by_id, in_edges, evidence_state_by_id).to_dict()


def build_result_cards(
    dag: dict[str, Any],
    nodes_by_id: dict[str, Any],
    audit_by_id: dict[str, Any],
    in_edges: dict[str, list[dict[str, Any]]],
    out_edges: dict[str, list[dict[str, Any]]],
    term_definitions: dict[str, list[str]],
    evidence_state_by_id: dict[str, Any],
    commit_sha: str,
    source_spans: dict[str, list[Any]] | None = None,
    witnesses: dict[str, list[dict[str, Any]]] | None = None,
    taxonomy_by_id: dict[str, Any] | None = None,
) -> list[dict[str, Any]]:
    return [
        c.to_dict()
        for c in _build_result_cards(
            dag=dag,
            nodes_by_id=nodes_by_id,
            audit_by_id=audit_by_id,
            in_edges=in_edges,
            out_edges=out_edges,
            term_definitions=term_definitions,
            evidence_state_by_id=evidence_state_by_id,
            commit_sha=commit_sha,
            source_spans=source_spans,
            witnesses=witnesses,
            taxonomy_by_id=taxonomy_by_id,
        )
    ]


@contextmanager
def snapshot_blobs(repo_root: Path, revision: str) -> Iterator[Tuple[dict[str, bytes], Callable[[str], bytes]]]:
    with SubprocessGitRepository(Path(repo_root)).open_snapshot_blobs(revision) as res:
        yield unwrap_or_value_error(res)


def export_snapshot(
    args: Any,
    out_dir: Path,
    commit_sha: str,
    blobs: dict[str, bytes],
    read_blob: Callable[[str], bytes],
) -> None:
    repo_root = Path(args.repo_root).resolve() if getattr(args, "repo_root", None) else Path.cwd().resolve()
    summary = unwrap_or_value_error(
        AtlasContainer(repo_root=repo_root).export_snapshot().export_from_blobs(
            commit_sha=commit_sha,
            blobs=blobs,
            read_blob=read_blob,
            out_dir=out_dir,
            max_chunk_words=args.max_chunk_words,
            include_code_and_experiments=args.include_code_and_experiments,
            markdown_only=args.markdown_only,
        )
    )
    print(json.dumps(summary, indent=2))


def main() -> None:
    raise SystemExit(run_exporter_cli(sys.argv[1:]))


if __name__ == "__main__":
    main()
