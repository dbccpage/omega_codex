"""Tier 1 opaque-box E2E tests for F6: External Paper / arXiv / Zenodo / Lean Ingestion."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from contextlib import contextmanager
import inspect
import json
from pathlib import Path
import threading
from typing import Any

import httpx
import pytest

from fixtures import (
    make_oversized_payload,
    make_synthetic_arxiv_source,
    make_synthetic_lean_module,
    make_synthetic_rust_check,
    make_synthetic_zenodo_source,
    make_taxonomy_manifest,
    make_valid_dag_v2_graph,
    make_valid_gate_receipt,
)
from harness import (
    BLOB_HEAD_EXCERPT_BYTES,
    CodexApiClient,
    compute_sha256_bytes,
    is_sha256_hex,
    run_ingest_cli,
    validate_blob_truncation_envelope,
    validate_ingestion_proposal,
    validate_locator,
)

pytestmark = pytest.mark.tier1


def _materialize_dag_v2_workspace(workspace: Path, graph: dict[str, Any]) -> Path:
    dag_root = workspace / "dag" / "v2"
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts", "schemas"):
        (dag_root / sub).mkdir(parents=True, exist_ok=True)
    (dag_root / "manifest.json").write_text(
        json.dumps(
            {
                "schema_version": graph["schema_version"],
                "snapshot_revision": graph["snapshot_revision"],
                "node_ids": [n["id"] for n in graph["nodes"]],
                "edge_ids": [e["edge_id"] for e in graph["edges"]],
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    for node in graph["nodes"]:
        (dag_root / "nodes" / f"{node['id']}.json").write_text(
            json.dumps(node, indent=2), encoding="utf-8"
        )
    for edge in graph["edges"]:
        safe_edge = edge["edge_id"].replace("::", "__")
        (dag_root / "edges" / f"{safe_edge}.json").write_text(
            json.dumps(edge, indent=2), encoding="utf-8"
        )
        for doc in edge.get("edge_terms_docs", []):
            (dag_root / "terms_docs" / f"{doc['doc_id']}.json").write_text(
                json.dumps(doc, indent=2), encoding="utf-8"
            )
    (dag_root / "receipts" / "lean_der52.json").write_text(
        json.dumps(make_valid_gate_receipt("DER-52", "node"), indent=2),
        encoding="utf-8",
    )
    (dag_root / "receipts" / "rust_der52.json").write_text(
        json.dumps(make_valid_gate_receipt("DER-52", "node"), indent=2),
        encoding="utf-8",
    )
    tax_dir = workspace / "dag" / "taxonomy"
    tax_dir.mkdir(parents=True, exist_ok=True)
    (tax_dir / "vocabulary.json").write_text(
        json.dumps(make_taxonomy_manifest(), indent=2), encoding="utf-8"
    )
    return dag_root


@contextmanager
def _start_real_codex_server(workspace: Path, port: int) -> Iterator[str]:
    from apps.codex_reader.chat_api.entrypoints.server import create_server

    preview_dir = workspace / "apps" / "codex_reader" / "web" / "public" / "preview"
    preview_dir.mkdir(parents=True, exist_ok=True)
    if not (preview_dir / "manifest.json").is_file():
        (preview_dir / "manifest.json").write_text(
            json.dumps({"git_revision": "rev-0001", "node_count": 0, "open_obligation_count": 0}),
            encoding="utf-8",
        )
    if not (preview_dir / "claims.json").is_file():
        (preview_dir / "claims.json").write_text("[]", encoding="utf-8")
    if not (preview_dir / "atlas_sections.json").is_file():
        (preview_dir / "atlas_sections.json").write_text("[]", encoding="utf-8")
    dotenv_path = workspace / ".env"
    dotenv_path.write_text("", encoding="utf-8")

    sig = inspect.signature(create_server)
    kwargs: dict[str, Any] = {}
    if "workspace_root" in sig.parameters:
        kwargs["workspace_root"] = workspace
    srv = create_server("127.0.0.1", port, preview_dir, dotenv_path, **kwargs)
    actual_port = srv.server_address[1]
    thread = threading.Thread(target=srv.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{actual_port}"
    finally:
        srv.shutdown()
        srv.server_close()
        thread.join(timeout=2.0)


def test_t1_f06_01_ingest_arxiv_tex_into_cas_and_quarantined_proposal(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: ingest-source stores arXiv bytes by SHA-256 and stages OWED/QUARANTINED proposal."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    src = make_synthetic_arxiv_source()
    tex_path = tmp_path / "arxiv_2611_00421.tex"
    tex_path.write_bytes(src["raw_bytes"])

    res = run_ingest_cli(
        str(tex_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F6 ingest-source arXiv CLI")

    proposal = res.json()
    validate_ingestion_proposal(proposal).raise_if_failed("F6 arXiv IngestionProposal")
    assert proposal["authority_effect"] == "None"
    assert proposal["triage_status"] == "QUARANTINED_UNVERIFIED"
    assert proposal["source_sha256"] == src["content_sha256"]
    assert len(proposal["new_nodes"]) >= 1
    for node in proposal["new_nodes"]:
        assert node["bucket"] == "OWED"
        assert node["gate_status"] == "QUARANTINED_UNVERIFIED"

    cas_matches = [
        p
        for p in (isolated_workspace / "storage").rglob("*")
        if p.is_file() and src["content_sha256"] in p.name
    ]
    assert cas_matches or any(
        compute_sha256_bytes(p.read_bytes()) == src["content_sha256"]
        for p in (isolated_workspace / "storage").rglob("*")
        if p.is_file()
    ), "Expected ingested arXiv bytes stored in CAS under storage/"


def test_t1_f06_02_ingest_zenodo_markdown_extracts_terms_and_edge_docs(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: ingest-source extracts candidate defines_terms, holds_on, edge_terms_docs, and locators."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    src = make_synthetic_zenodo_source()
    md_path = tmp_path / "zenodo_1234567.md"
    md_path.write_bytes(src["raw_bytes"])

    res = run_ingest_cli(
        str(md_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F6 ingest-source Zenodo CLI")

    proposal = res.json()
    validate_ingestion_proposal(proposal).raise_if_failed("F6 Zenodo IngestionProposal")
    assert len(proposal["new_nodes"]) >= 1
    first_node = proposal["new_nodes"][0]
    assert first_node["defines_terms"] or first_node["holds_on"], (
        "Expected candidate defines_terms or holds_on extracted from Zenodo Markdown"
    )
    assert len(first_node["artifacts"]) >= 1
    for loc in first_node["artifacts"]:
        validate_locator(loc, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
            "F6 Zenodo candidate locator"
        )
    if proposal["new_edges"]:
        edge = proposal["new_edges"][0]
        assert len(edge["edge_terms_docs"]) >= 1
        assert edge["gate_status"] == "QUARANTINED_UNVERIFIED"


def test_t1_f06_03_ingest_lean_and_rust_modules_extracts_typed_locators(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: ingesting .lean and .rs modules emits typed lean_decl and rust_check locators."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    lean_path = tmp_path / "RetentionSound.lean"
    lean_bytes = make_synthetic_lean_module().encode("utf-8")
    lean_path.write_bytes(lean_bytes)

    lean_res = run_ingest_cli(
        str(lean_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F6 ingest-source Lean CLI")
    lean_prop = lean_res.json()
    validate_ingestion_proposal(lean_prop).raise_if_failed("F6 Lean IngestionProposal")
    lean_locs = [
        loc
        for node in lean_prop["new_nodes"]
        for loc in node.get("artifacts", [])
        if loc.get("kind") == "lean_decl"
    ]
    assert len(lean_locs) >= 1, f"Expected lean_decl locator in {lean_prop}"
    assert len(lean_locs[0].get("theorems", [])) >= 1
    assert lean_locs[0].get("source_sha256") == compute_sha256_bytes(lean_bytes)

    rust_path = tmp_path / "dag_v2_check.rs"
    rust_bytes = make_synthetic_rust_check().encode("utf-8")
    rust_path.write_bytes(rust_bytes)

    rust_res = run_ingest_cli(
        str(rust_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F6 ingest-source Rust CLI")
    rust_prop = rust_res.json()
    validate_ingestion_proposal(rust_prop).raise_if_failed("F6 Rust IngestionProposal")
    rust_locs = [
        loc
        for node in rust_prop["new_nodes"]
        for loc in node.get("artifacts", [])
        if loc.get("kind") == "rust_check"
    ]
    assert len(rust_locs) >= 1, f"Expected rust_check locator in {rust_prop}"
    assert rust_locs[0].get("bound_sha256") == compute_sha256_bytes(rust_bytes)


def test_t1_f06_04_ingest_deduplication_reuses_cas_and_triage_registry(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: identical source reuses storage_objects CAS and source_triage_registry + embedding_text_sha256."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    src = make_synthetic_arxiv_source()
    tex_path = tmp_path / "arxiv_dedup.tex"
    tex_path.write_bytes(src["raw_bytes"])

    first = run_ingest_cli(
        str(tex_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F6 first ingest").json()
    validate_ingestion_proposal(first).raise_if_failed("F6 first ingest proposal")

    blobs_after_first = [p for p in (isolated_workspace / "storage" / "blobs").rglob("*") if p.is_file()]
    assert len(blobs_after_first) >= 1

    second = run_ingest_cli(
        str(tex_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F6 duplicate ingest").json()
    validate_ingestion_proposal(second).raise_if_failed("F6 duplicate ingest proposal")

    blobs_after_second = [p for p in (isolated_workspace / "storage" / "blobs").rglob("*") if p.is_file()]
    assert len(blobs_after_second) == len(blobs_after_first), "CAS must not duplicate identical SHA-256 objects"
    assert second["source_sha256"] == first["source_sha256"]
    assert second.get("deduplicated") is True or second.get("triage_reused") is True
    emb_sha = second.get("embedding_text_sha256") or first.get("embedding_text_sha256")
    assert is_sha256_hex(emb_sha), f"Expected valid embedding_text_sha256 in triage record, got {emb_sha!r}"


def _require_v2_routes_available(client: CodexApiClient) -> None:
    """Zero-body GET pre-flight guard before POSTs to avoid WinError 10053 on 404 close-without-drain."""
    overview = client.graph_overview()
    assert overview.status_code != 404, (
        f"Pre-implementation guard: /api/v2/* endpoints missing "
        f"(GET /api/v2/graph/overview returned {overview.status_code})"
    )


def _post_or_assert(fn: Callable[..., httpx.Response], *args: Any, **kwargs: Any) -> httpx.Response:
    """Wrap POST calls so any httpx transport abort fails cleanly as AssertionError."""
    try:
        return fn(*args, **kwargs)
    except httpx.HTTPError as exc:
        raise AssertionError(f"HTTP transport error on unimplemented /api/v2/* POST endpoint: {exc}") from exc


def test_t1_f06_05_http_api_ingest_source_stages_quarantined_proposal(
    isolated_workspace: Path,
    free_tcp_port: int,
) -> None:
    """Invariant: POST /api/v2/ingest/source stages valid QUARANTINED_UNVERIFIED proposal with AuthorityEffect: None."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    src = make_synthetic_arxiv_source()

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            resp = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": src["scheme"],
                    "identifier": src["identifier"],
                    "uri": src["uri"],
                    "media_type": src["media_type"],
                    "content": src["raw_bytes"].decode("utf-8"),
                    "content_sha256": src["content_sha256"],
                    "attach_to": "DER-52",
                },
            )
            assert resp.status_code in (200, 201), (
                f"POST /api/v2/ingest/source returned HTTP {resp.status_code}: {resp.text[:500]}"
            )
            proposal = resp.json()
            validate_ingestion_proposal(proposal).raise_if_failed("F6 HTTP IngestionProposal")
            assert proposal["authority_effect"] == "None"
            staged_files = list((isolated_workspace / "dag" / "v2" / "proposals").glob("*.json"))
            assert len(staged_files) >= 1, "Expected staged proposal file under dag/v2/proposals/"


def test_t1_f06_06_ingest_oversized_source_respects_e6_blob_truncation(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant (E6): >256 KB ingested artifact stores full CAS object and <=8 KB truncated excerpt."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    raw_bytes = make_oversized_payload()
    big_path = tmp_path / "oversized_supplement.md"
    big_path.write_bytes(raw_bytes)

    res = run_ingest_cli(
        str(big_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F6 oversized ingest")

    proposal = res.json()
    validate_ingestion_proposal(proposal).raise_if_failed("F6 oversized IngestionProposal")
    blob_rec = proposal.get("storage_object") or proposal.get("blob_record")
    assert isinstance(blob_rec, dict), f"Expected storage_object/blob_record in response: {proposal.keys()}"
    validate_blob_truncation_envelope(blob_rec, raw_bytes=raw_bytes).raise_if_failed("F6 E6 blob truncation")
    assert blob_rec["body_omitted"] is True
    assert blob_rec["is_truncated"] is True
    assert len(blob_rec["head_excerpt"].encode("utf-8")) <= BLOB_HEAD_EXCERPT_BYTES
