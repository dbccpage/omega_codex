"""Tier 3 cross-feature pairwise E2E tests for Omega Codex Research DAG v2."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from contextlib import contextmanager
import copy
import hashlib
from http.server import BaseHTTPRequestHandler
import json
import mimetypes
from pathlib import Path
import sqlite3
import threading
from typing import Any

import httpx
from jsonschema import Draft202012Validator
import pytest

from fixtures import (
    make_edge_terms_doc,
    make_oversized_payload,
    make_synthetic_arxiv_source,
    make_synthetic_lean_module,
    make_synthetic_zenodo_source,
    make_valid_dag_v2_graph,
    poison_e1_empty_edge_docs,
    poison_e1_pending_edge_doc_on_derived,
    poison_e2_asymmetric_edge_link,
    poison_e3_deductive_cycle,
    poison_e5_missing_or_stale_locator,
    poison_e9_stale_statement_sha,
)
from harness import (
    BLOB_HEAD_EXCERPT_BYTES,
    CORE_ALLOWED_LEAN_AXIOMS,
    DAG_V2_SCHEMA_VERSION,
    FORBIDDEN_CORE_LEAN_AXIOMS,
    LOCATOR_KINDS,
    REQUIRED_GATE_CHECKS,
    CodexApiClient,
    auth_gate_login,
    build_blob_record,
    compute_sha256_bytes,
    compute_sha256_text,
    inspect_sql_migrations,
    isolated_temp_postgres_db,
    make_edge_id,
    probe_web_static,
    query_sqlite_fts_filtered,
    require_pg_dsn,
    resolve_playwright_chromium,
    run_dag_v2_gate,
    run_ingest_cli,
    run_paper_compiler_cli,
    run_python_module,
    upsert_dag_v2_sqlite,
    validate_blob_truncation_envelope,
    validate_gap_report,
    validate_gate_receipt,
    validate_graph_invariants,
    validate_hybrid_search_result,
    validate_ingestion_proposal,
    validate_locator,
    validate_paper_compile_output,
)
from harness.contracts import is_sha256_hex, is_strict_int

pytestmark = pytest.mark.tier3


def _shard_prefix(identifier: str) -> str:
    return hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:2]


def _fs_stem(identifier: str) -> str:
    lowered = identifier.lower().replace("::", "__").replace(":", "__")
    cleaned = "".join(ch if (ch.isalnum() and ch.isascii()) or ch in "-_" else "_" for ch in lowered)
    while "__" in cleaned and "::" not in identifier and ":" not in identifier:
        cleaned = cleaned.replace("__", "_")
    cleaned = cleaned.strip("_") or "id"
    if len(cleaned) > 80:
        digest = hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:12]
        cleaned = f"{cleaned[:64].rstrip('_')}_{digest}"
    return cleaned


def _canonical_doc_sha256(doc: dict[str, Any]) -> str:
    payload = {
        "doc_id": doc["doc_id"],
        "title": doc["title"],
        "rule_ids": doc["rule_ids"],
        "terms_applied": doc["terms_applied"],
        "rationale": doc["rationale"],
        "countermodels_and_excluded_scope": doc["countermodels_and_excluded_scope"],
        "witness_locators": doc["witness_locators"],
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")


def _copy_base_taxonomy(ws: Path, repo_root: Path) -> None:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())


def _receipt_schema_validator(repo_root: Path) -> Draft202012Validator:
    schema = json.loads((repo_root / "dag/v2/schemas/dag_v2.schema.json").read_text(encoding="utf-8"))
    return Draft202012Validator({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/GateReceipt",
    })


def _materialize_sharded_store(
    ws: Path,
    repo_root: Path,
    graph: dict[str, Any],
    *,
    terms_catalog: dict[str, str] | None = None,
    write_default_witness_receipts: bool = True,
    normalize_for_strict_rust: bool = True,
) -> Path:
    """Materialize a sharded dag/v2 store plus taxonomy and optional Lean/Rust receipts."""
    _copy_base_taxonomy(ws, repo_root)

    if write_default_witness_receipts:
        lean_rel = "lean/OmegaCodex/RetentionState.lean"
        lean_path = ws / lean_rel
        if not lean_path.is_file():
            lean_path.parent.mkdir(parents=True, exist_ok=True)
            lean_path.write_bytes(b"theorem retention_bit_sound : True := trivial\n")
        lean_sha = compute_sha256_bytes(lean_path.read_bytes())
        _write_json(
            ws / "dag/v2/receipts/lean_der52.json",
            {
                "verified": True,
                "source": lean_rel,
                "source_sha256": lean_sha,
                "direct_imports": {},
                "import_closure": {},
                "allowed_axioms": ["propext", "Quot.sound"],
                "dependencies": {"retention_bit_sound": ["propext", "Quot.sound"]},
            },
        )

        rust_rel = "code/rust/src/checks/checks_g03/src/retention.rs"
        rust_path = ws / rust_rel
        if not rust_path.is_file():
            rust_path.parent.mkdir(parents=True, exist_ok=True)
            rust_path.write_bytes(b"#[test]\nfn test_retention_state_bit() { assert_eq!(1 + 1, 2); }\n")
        rust_sha = compute_sha256_bytes(rust_path.read_bytes())
        _write_json(
            ws / "dag/v2/receipts/rust_der52.json",
            {
                "schema": "omega_codex.gated_execution_receipt/2",
                "exit_code": 0,
                "result": "PASS",
                "tests_run": 1,
                "failures": 0,
                "errors": 0,
                "skipped": 0,
                "bound_sha256": {rust_rel: rust_sha},
            },
        )

    cat_map: dict[str, str] = dict(terms_catalog or {})
    for raw_node in graph["nodes"]:
        node = copy.deepcopy(raw_node)
        if normalize_for_strict_rust:
            if "taxonomy_review" not in node:
                node["taxonomy_review"] = {
                    "reviewed_statement_sha256": node["statement_sha256"],
                    "topic_review": "statement-reviewed",
                    "status": "CURRENT",
                }
            if node["bucket"] == "OWED" and node["gate_status"] == "APPROVED":
                node["gate_status"] = "OWED"
            for term in node.get("defines_terms", []):
                cat_map.setdefault(term, node["id"])
        nid = node["id"]
        _write_json(ws / f"dag/v2/nodes/{_shard_prefix(nid)}/{_fs_stem(nid)}.json", node)

    for raw_edge in graph["edges"]:
        edge = copy.deepcopy(raw_edge)
        if normalize_for_strict_rust:
            edge.setdefault("schema_version", DAG_V2_SCHEMA_VERSION)
            for doc in edge.get("edge_terms_docs", []):
                doc["doc_sha256"] = _canonical_doc_sha256(doc)
        eid = edge["edge_id"]
        _write_json(ws / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)

    _write_json(ws / "dag/v2/indexes/terms_catalog.json", cat_map)
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(
        ws / "dag/v2/manifest.json",
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "title": "Tier 3 Isolated DAG v2 Store",
            "description": "Pairwise cross-feature E2E test store.",
            "migrated_from_v1_sha256": "0" * 64,
            "snapshot_seq": 1,
            "snapshot_revision": graph.get("snapshot_revision", "rev-0001"),
            "sharding_spec": {
                "algorithm": "sha256_prefix",
                "prefix_hex_chars": 2,
                "max_stem_chars": 80,
                "colon_replacement": "__",
            },
            "buckets": {"DERIVED": "Derived", "OWED": "Owed", "IMAGINED": "Imagined"},
            "claim_hygiene_scope": {
                "supports": "Pairwise E2E verification",
                "does_not_support": "External empirical claims",
                "narrowest_defensible_claim": "Cross-feature contract interactions",
                "next_test_needed": "Tier 4 end-to-end scenarios",
            },
            "review_checkpoints": [],
            "subject_systems_ref": "dag/taxonomy/subject_systems.json",
            "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
            "source_graphs_ref": "indexes/source_graphs_tfqm.json",
            "terms_catalog_ref": "indexes/terms_catalog.json",
            "counts": {
                "nodes": len(graph["nodes"]),
                "edges": len(graph["edges"]),
                "terms_docs": 0,
                "terms_catalog": len(cat_map),
                "lean_modules": 1,
                "lean_theorems": 1,
            },
        },
    )
    return ws / "dag/v2"


def _assert_cli_subcommand_recognized(res: Any, label: str) -> None:
    """Negative-control guard: ensure CLI did NOT fail on import or reject unrecognized subcommand."""
    for err_marker in ("ModuleNotFoundError", "ImportError", "SyntaxError"):
        assert err_marker not in res.stderr, (
            f"Pre-implementation guard: {label!r} failed with {err_marker} "
            f"(rc={res.returncode}): {res.stderr[:500]}"
        )
    assert res.returncode != 2 and "invalid choice" not in res.stderr.lower(), (
        f"Pre-implementation guard: {label!r} CLI subcommand missing/unrecognized "
        f"(rc={res.returncode}): {res.stderr[:500]}"
    )


def _assert_nonempty_6_sections(output: dict[str, Any]) -> None:
    """Validate PaperCompileOutput and assert >=6 non-empty title + body sections."""
    validate_paper_compile_output(output).raise_if_failed("Tier 3 PaperCompileOutput")
    sections = output["sections"]
    assert len(sections) >= 6, f"Expected >= 6 manuscript sections, got {len(sections)}"
    for idx, sec in enumerate(sections):
        assert isinstance(sec, dict), f"sections[{idx}] must be dict, got {type(sec).__name__}"
        title = sec.get("title")
        body = sec.get("markdown") if "markdown" in sec else sec.get("content")
        assert isinstance(title, str) and title.strip(), (
            f"sections[{idx}].title must be non-empty non-whitespace string, got {title!r}"
        )
        assert isinstance(body, str) and body.strip(), (
            f"sections[{idx}] markdown/content must be non-empty non-whitespace string, got {body!r}"
        )


def _load_compile_output(stdout_text: str, out_dir: Path) -> dict[str, Any]:
    manifest_file = out_dir / "compile_output.json"
    if manifest_file.is_file():
        return json.loads(manifest_file.read_text(encoding="utf-8"))
    try:
        data = json.loads(stdout_text)
    except json.JSONDecodeError as exc:
        raise AssertionError(
            f"Expected compile_output.json in {out_dir} or JSON stdout, got: {stdout_text[:500]}"
        ) from exc
    if not isinstance(data, dict):
        raise AssertionError(f"Expected JSON object from compile-from-dag, got {type(data).__name__}")
    return data


def _require_v2_routes_available(client: CodexApiClient) -> None:
    """Zero-body GET pre-flight guard before POSTs to avoid WinError 10053 on 404 close-without-drain."""
    try:
        overview = client.graph_overview()
    except httpx.HTTPError as exc:
        raise AssertionError(f"HTTP transport error on GET /api/v2/graph/overview: {exc}") from exc
    assert overview.status_code != 404, (
        f"Pre-implementation guard: /api/v2/* endpoints missing "
        f"(GET /api/v2/graph/overview returned {overview.status_code})"
    )


def _post_or_assert(fn: Callable[..., httpx.Response], *args: Any, **kwargs: Any) -> httpx.Response:
    """Wrap POST calls so any httpx transport abort fails cleanly as AssertionError."""
    try:
        return fn(*args, **kwargs)
    except httpx.HTTPError as exc:
        raise AssertionError(f"HTTP transport error on /api/v2/* POST endpoint: {exc}") from exc


@contextmanager
def _start_real_codex_server(
    workspace: Path,
    repo_root: Path,
    port: int,
    scratch_dir: Path,
) -> Iterator[str]:
    """Start real apps.codex_reader.chat_api server bound to isolated v2_root."""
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
    if not dotenv_path.is_file():
        dotenv_path.write_text("", encoding="utf-8")

    prebuilt_exe = repo_root / "code" / "rust" / "target" / "debug" / "dag_v2_gate.exe"
    kwargs: dict[str, Any] = {
        "v2_root": workspace / "dag" / "v2",
        "repo_root": repo_root,
        "scratch_dir": scratch_dir,
    }
    if prebuilt_exe.exists():
        kwargs["binary_path"] = prebuilt_exe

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


def _make_dist_spa_handler(dist_dir: Path, api_base_url: str) -> type[BaseHTTPRequestHandler]:
    class DistSpaHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return

        def _proxy_api(self, method: str) -> None:
            length = int(self.headers.get("Content-Length", "0") or "0")
            body = self.rfile.read(length) if length > 0 else None
            headers = {
                k: v
                for k, v in self.headers.items()
                if k.lower() not in {"host", "content-length", "connection"}
            }
            with httpx.Client(base_url=api_base_url, timeout=15.0) as client:
                resp = client.request(method, self.path, content=body, headers=headers)
            self.send_response(resp.status_code)
            for k, v in resp.headers.items():
                if k.lower() in {"content-type", "cache-control", "access-control-allow-origin"}:
                    self.send_header(k, v)
            self.send_header("Content-Length", str(len(resp.content)))
            self.end_headers()
            self.wfile.write(resp.content)

        def do_GET(self) -> None:  # noqa: N802
            if self.path.startswith("/api/"):
                self._proxy_api("GET")
                return
            rel = self.path.split("?", 1)[0].lstrip("/")
            candidate = (dist_dir / rel).resolve() if rel else (dist_dir / "index.html").resolve()
            if not candidate.is_file() or not candidate.is_relative_to(dist_dir.resolve()):
                candidate = (dist_dir / "index.html").resolve()
            data = candidate.read_bytes()
            ctype, _ = mimetypes.guess_type(str(candidate))
            self.send_response(200)
            self.send_header("Content-Type", ctype or "application/octet-stream")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def do_POST(self) -> None:  # noqa: N802
            if self.path.startswith("/api/"):
                self._proxy_api("POST")
                return
            self.send_response(404)
            self.end_headers()

    return DistSpaHandler


def _write_minimal_atlas_export_bundle(export_dir: Path, snapshot_revision: str) -> None:
    export_dir.mkdir(parents=True, exist_ok=True)
    card = {
        "snapshot_revision": snapshot_revision,
        "claim_version": snapshot_revision,
        "result_id": "DER-52",
        "code": "D4.52",
        "title": "Retention State Bit Separation",
        "statement": "Under S0_lean_core_host, L1 retention state bits separate distinct records.",
        "tripartite_classification": "LOCAL_THEOREM",
        "bucket": "DERIVED",
        "status": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "effective_status": "VERIFIED",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "place": 4,
        "holds_on": ["S0_lean_core_host"],
        "holds_on_definitions": {
            "S0_lean_core_host": [
                {
                    "supplier_id": "OWE-01",
                    "status_detail": "SUPPLIED_HOST_TERMS",
                    "statement": "Finite Lean 4.33.0 operational host terms.",
                }
            ]
        },
        "defines_terms": [],
        "discharged_by": [],
        "incoming_dependencies": [],
        "outgoing_dependencies": [],
        "evidence_state": {
            "lean_source_present": True,
            "lean_receipt_present": True,
            "lean_receipt_verified": True,
            "rust_check_registered": True,
            "rust_current_receipt": True,
            "missing_registered_rust_paths": [],
            "gated_execution_summary": "RUST_CURRENT",
        },
        "lean_module": "OmegaCodex.RetentionState",
        "lean_file": "lean/OmegaCodex/RetentionState.lean",
        "lean_theorems": ["retention_bit_sound"],
        "lean_receipt": "dag/v2/receipts/lean_der52.json",
        "rust_checks": ["checks_g03::test_retention_state_bit"],
        "rust_modules": ["checks_g03"],
        "doc_refs": ["dag/v2/evidence/der52_note.md"],
        "verification_mode": "LEAN4_AND_RUST",
        "receipt_binding_scope": "local",
        "source_spans": ["dag/v2/evidence/der52_note.md:1-3"],
        "negative_witnesses": [],
        "counterexamples_and_excluded_scope": ["Outside finite closure."],
        "subject_taxonomy": {
            "topic_review": "REVIEWED",
            "claim_role": "theorem",
            "role_basis": "lean4",
            "descriptive_slug": "retention-state-bit",
            "primary_subject": {
                "key": "msc:68Q45",
                "system": "MSC2020",
                "code": "68Q45",
                "label": "finite-state-behavior",
                "role": "primary",
            },
            "secondary_subjects": [],
        },
        "verification_types": ["formally_checked"],
        "human_reviewed": True,
        "record_sha256": compute_sha256_bytes(b"DER-52"),
        "source_paths": ["dag/v2/evidence/der52_note.md"],
        "inference_steps": [],
        "motivation_links": [],
        "evidence_links": [],
    }
    cards_bytes = (json.dumps(card) + "\n").encode("utf-8")
    manifest_bytes = (
        json.dumps({"path": "dag/v2/evidence/der52_note.md", "snapshot_revision": snapshot_revision}) + "\n"
    ).encode("utf-8")
    (export_dir / "result_cards.jsonl").write_bytes(cards_bytes)
    (export_dir / "vertex_ai_sections.jsonl").write_bytes(b"")
    (export_dir / "vertex_ai_chunks.jsonl").write_bytes(b"")
    (export_dir / "vertex_ai_manifest.jsonl").write_bytes(manifest_bytes)
    summary = {
        "snapshot_revision": snapshot_revision,
        "declared_input_scope": "e2e_tier3_f10_f11",
        "total_result_cards": 1,
        "total_exported_sections": 0,
        "total_exported_chunks": 0,
        "manifest_rows": 1,
        "result_cards_jsonl_sha256": compute_sha256_bytes(cards_bytes),
        "sections_jsonl_sha256": compute_sha256_bytes(b""),
        "chunks_jsonl_sha256": compute_sha256_bytes(b""),
        "manifest_jsonl_sha256": compute_sha256_bytes(manifest_bytes),
    }
    (export_dir / "export_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")


def _build_strict_sharded_graph(ws: Path, repo_root: Path) -> tuple[dict[str, Any], Path]:
    """Build and materialize a 4-node DAG v2 graph satisfying both Python validator and Rust strict gate."""
    disk_rel = "dag/v2/evidence/der52_note.md"
    disk_bytes = b"# DER-52 Evidence\n\nDeterministic retention state witness.\n"
    (ws / disk_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / disk_rel).write_bytes(disk_bytes)

    lean_rel = "lean/OmegaCodex/RetentionState.lean"
    lean_bytes = b"theorem retention_bit_sound : True := trivial\n"
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_bytes(lean_bytes)
    lean_sha = compute_sha256_bytes(lean_bytes)

    rust_rel = "code/rust/src/checks/checks_g03/src/retention.rs"
    rust_bytes = b"#[test]\nfn test_retention_state_bit() { assert_eq!(1 + 1, 2); }\n"
    (ws / rust_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / rust_rel).write_bytes(rust_bytes)

    disk_loc = {
        "kind": "local_disk",
        "role": "doc_refs",
        "path": disk_rel,
        "line_start": 1,
        "line_end": 3,
        "content_sha256": compute_sha256_bytes(disk_bytes),
        "symbol": "DER-52",
    }
    lean_loc = {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "OmegaCodex.RetentionState",
        "file": lean_rel,
        "theorems": ["retention_bit_sound"],
        "receipt_path": "dag/v2/receipts/lean_der52.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }
    rust_loc = {
        "kind": "rust_check",
        "role": "rust_checks",
        "crate": "checks_g03",
        "target": "validate_derivation_dag",
        "test_name": "test_retention_state_bit",
        "file": rust_rel,
        "receipt_path": "dag/v2/receipts/rust_der52.json",
    }
    witnesses = [lean_loc, rust_loc]

    eid_owe_52 = make_edge_id("OWE-01", "supplies_terms", "DER-52")
    eid_owe_102 = make_edge_id("OWE-01", "supplies_terms", "DER-102")
    eid_52_102 = make_edge_id("DER-52", "derives", "DER-102")
    eid_102_img = make_edge_id("DER-102", "motivates_bridge", "IMG-01")

    owe_stmt = "Host carries S0_lean_core_host and S4_retention_state_bit under Lean 4.33.0."
    der52_stmt = "Under S0_lean_core_host and S4_retention_state_bit, L1 retention state bits separate records."
    der102_stmt = "From DER-52 separation, additive cost target preserves monotonicity."
    img_stmt = "Motivates horizon bridge analogy under T_imagined_horizon."

    owe_01 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-01",
        "code": "S0.1",
        "title": "Lean Core Host Terms",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": ["S0_lean_core_host", "S4_retention_state_bit"],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": [eid_owe_52, eid_owe_102],
        "incoming_edge_ids": [],
        "artifacts": [disk_loc, rust_loc],
        "revision": 1,
        "gate_status": "OWED",
    }
    der_52 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-52",
        "code": "D4.52",
        "title": "Retention State Bit Separation",
        "statement": der52_stmt,
        "statement_sha256": compute_sha256_text(der52_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "holds_on": ["S0_lean_core_host", "S4_retention_state_bit"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [eid_52_102],
        "incoming_edge_ids": [eid_owe_52],
        "artifacts": [disk_loc, lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
    }
    der_102 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-102",
        "code": "D5.102",
        "title": "Additive Cost Target Bound",
        "statement": der102_stmt,
        "statement_sha256": compute_sha256_text(der102_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_VERIFIED",
        "layer": "5_INTERNAL_METATHEORY",
        "holds_on": ["S0_lean_core_host", "S4_retention_state_bit"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [eid_102_img],
        "incoming_edge_ids": [eid_owe_102, eid_52_102],
        "artifacts": [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
    }
    img_01 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "IMG-01",
        "code": "I7.1",
        "title": "Cosmological Horizon Bridge Motivation",
        "statement": img_stmt,
        "statement_sha256": compute_sha256_text(img_stmt),
        "bucket": "IMAGINED",
        "status_detail": "PLANNED_STAGE",
        "layer": "7_IMAGINED_COSMOS_EXTENSION",
        "holds_on": ["T_imagined_horizon"],
        "defines_terms": ["T_imagined_horizon"],
        "subjects": [{"system": "PhySH", "code": "645b6143-f550-4fbd-9800-3a1da372088f", "key": "schrodinger-equation"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid_102_img],
        "artifacts": [disk_loc],
        "revision": 1,
        "gate_status": "OWED",
    }

    edges = [
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": eid_owe_52,
            "from_id": "OWE-01",
            "to_id": "DER-52",
            "kind": "supplies_terms",
            "is_deductive": True,
            "terms_applied": ["S0_lean_core_host", "S4_retention_state_bit"],
            "edge_terms_docs": [
                make_edge_terms_doc("DOC-OWE01-DER52-01", ["S0_lean_core_host", "S4_retention_state_bit"], witnesses)
            ],
            "gate_status": "APPROVED",
            "note": "Supplies host terms to DER-52.",
        },
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": eid_owe_102,
            "from_id": "OWE-01",
            "to_id": "DER-102",
            "kind": "supplies_terms",
            "is_deductive": True,
            "terms_applied": ["S0_lean_core_host", "S4_retention_state_bit"],
            "edge_terms_docs": [
                make_edge_terms_doc("DOC-OWE01-DER102-01", ["S0_lean_core_host", "S4_retention_state_bit"], witnesses)
            ],
            "gate_status": "APPROVED",
            "note": "Supplies host terms to DER-102.",
        },
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": eid_52_102,
            "from_id": "DER-52",
            "to_id": "DER-102",
            "kind": "derives",
            "is_deductive": True,
            "terms_applied": ["S0_lean_core_host", "S4_retention_state_bit"],
            "edge_terms_docs": [
                make_edge_terms_doc("DOC-DER52-DER102-01", ["S0_lean_core_host", "S4_retention_state_bit"], witnesses)
            ],
            "gate_status": "APPROVED",
            "note": "Derives DER-102 from DER-52.",
        },
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": eid_102_img,
            "from_id": "DER-102",
            "to_id": "IMG-01",
            "kind": "motivates_bridge",
            "is_deductive": False,
            "terms_applied": [],
            "edge_terms_docs": [],
            "gate_status": "APPROVED",
            "note": "Non-deductive analogical motivation bridge.",
        },
    ]
    strict_graph = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "snapshot_revision": "rev-0001",
        "nodes": [owe_01, der_52, der_102, img_01],
        "edges": edges,
    }
    v2_root = _materialize_sharded_store(ws, repo_root, strict_graph)
    return strict_graph, v2_root


# ---------------------------------------------------------------------------
# 12 Pairwise Tests (F1..F11 cross-feature interactions + E1..E12 edge cases)
# ---------------------------------------------------------------------------


def test_t3_01_f1_x_f2_statement_edit_invalidates_sha_and_blocks_edge_promotion(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1 x F2 (E2, E9): Valid holds_on + doubly-linked EdgeTermsDoc passes; stale SHA + asymmetric edge fail closed."""
    strict_graph, v2_root = _build_strict_sharded_graph(isolated_workspace, repo_root)

    py_ok = validate_graph_invariants(strict_graph, base_dir=isolated_workspace, verify_files=True)
    assert py_ok.violations == (), f"Expected clean baseline graph, got {py_ok.violations}"

    gate_ok = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("F1 x F2 baseline strict gate")
    assert gate_ok.json()["status"] == "PASS"

    # Python contract check combining E9 + E2
    py_graph = make_valid_dag_v2_graph(isolated_workspace)
    poisoned = poison_e2_asymmetric_edge_link(poison_e9_stale_statement_sha(py_graph))
    codes = validate_graph_invariants(poisoned, base_dir=isolated_workspace, verify_files=True).codes()
    assert "STALE_STATEMENT_SHA256" in codes
    assert "ASYMMETRIC_EDGE_LINK" in codes

    # Mutate DER-52 shard on disk (E9 statement edit without SHA refresh + E2 missing incoming edge_id)
    der52_path = v2_root / f"nodes/{_shard_prefix('DER-52')}/{_fs_stem('DER-52')}.json"
    der52 = json.loads(der52_path.read_text(encoding="utf-8"))
    der52["statement"] = "Edited statement invalidating statement_sha256 and taxonomy_review."
    der52["incoming_edge_ids"] = []
    _write_json(der52_path, der52)

    gate_bad = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert gate_bad.returncode == 1
    receipt_bad = gate_bad.json()
    assert receipt_bad["status"] == "BLOCKED"
    checks_bad = {c["id"]: c for c in receipt_bad["checks"]}
    assert checks_bad["SCHEMA_VALID"]["passed"] is False
    assert checks_bad["BIDIRECTIONAL_LINK_INTACT"]["passed"] is False


def test_t3_02_f2_x_f3_edge_docs_and_acyclic_gate_promote_only_with_all_approved(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F2 x F3 (E1, E3, E4): Doubly-linked approved docs pass all 9 checks; PENDING doc + deductive cycle block."""
    _, v2_root = _build_strict_sharded_graph(isolated_workspace, repo_root)

    gate_ok = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("F2 x F3 valid doubly-linked graph")
    receipt = gate_ok.json()
    assert receipt["status"] == "PASS"
    assert [c["id"] for c in receipt["checks"]] == list(REQUIRED_GATE_CHECKS)
    assert all(c["passed"] is True for c in receipt["checks"])

    # Python negative controls: E1 empty docs, E1 PENDING doc, E3 deductive cycle
    py_graph = make_valid_dag_v2_graph(isolated_workspace)
    assert "EMPTY_EDGE_TERMS_DOCS" in validate_graph_invariants(poison_e1_empty_edge_docs(py_graph)).codes()
    assert "UNAPPROVED_EDGE_TERMS_DOC" in validate_graph_invariants(poison_e1_pending_edge_doc_on_derived(py_graph)).codes()
    assert "CYCLE_IN_DEDUCTIVE_GRAPH" in validate_graph_invariants(poison_e3_deductive_cycle(py_graph)).codes()

    # Mutate disk store: set DOC-DER52-DER102-01 PENDING (E1) + add deductive back-edge DER-102 -> OWE-01 (E3)
    e_der_id = make_edge_id("DER-52", "derives", "DER-102")
    e_der_path = v2_root / f"edges/{_shard_prefix(e_der_id)}/{_fs_stem(e_der_id)}.json"
    e_der = json.loads(e_der_path.read_text(encoding="utf-8"))
    e_der["edge_terms_docs"][0]["approval_status"] = "PENDING"
    _write_json(e_der_path, e_der)

    cycle_eid = make_edge_id("DER-102", "discharges", "OWE-01")
    owe_path = v2_root / f"nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    der102_path = v2_root / f"nodes/{_shard_prefix('DER-102')}/{_fs_stem('DER-102')}.json"
    owe = json.loads(owe_path.read_text(encoding="utf-8"))
    der102 = json.loads(der102_path.read_text(encoding="utf-8"))
    owe["incoming_edge_ids"].append(cycle_eid)
    der102["outgoing_edge_ids"].append(cycle_eid)
    _write_json(owe_path, owe)
    _write_json(der102_path, der102)

    cycle_doc = copy.deepcopy(e_der["edge_terms_docs"][0])
    cycle_doc["doc_id"] = "DOC-CYCLE-01"
    cycle_doc["approval_status"] = "APPROVED"
    cycle_doc["terms_applied"] = ["S0_lean_core_host"]
    cycle_doc["doc_sha256"] = _canonical_doc_sha256(cycle_doc)
    _write_json(
        v2_root / f"edges/{_shard_prefix(cycle_eid)}/{_fs_stem(cycle_eid)}.json",
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": cycle_eid,
            "from_id": "DER-102",
            "to_id": "OWE-01",
            "kind": "discharges",
            "is_deductive": True,
            "terms_applied": ["S0_lean_core_host"],
            "edge_terms_docs": [cycle_doc],
            "gate_status": "APPROVED",
            "note": "Deductive cycle edge.",
        },
    )

    gate_bad = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert gate_bad.returncode == 1
    bad_receipt = gate_bad.json()
    assert bad_receipt["status"] == "BLOCKED"
    checks = {c["id"]: c for c in bad_receipt["checks"]}
    assert checks["EDGE_DOCS_COMPLETE"]["passed"] is False
    assert checks["ACYCLIC_DEDUCTIVE"]["passed"] is False


def test_t3_03_f3_x_f4_multi_file_lean_and_rust_v2_locators_gate_pass_and_tamper_block(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3 x F4 (E5): Multi-file Lean + Rust /2 + local_disk + object_storage CAS pass gate; tamper blocks."""
    helper_rel = "lean4/HelperPair.lean"
    helper_bytes = b"def helperPairBit : Nat := 1\n"
    (isolated_workspace / helper_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / helper_rel).write_bytes(helper_bytes)
    helper_sha = compute_sha256_bytes(helper_bytes)

    main_rel = "lean4/MainPair.lean"
    main_bytes = b"import HelperPair\ntheorem pair_sound : helperPairBit = 1 := rfl\n"
    (isolated_workspace / main_rel).write_bytes(main_bytes)
    main_sha = compute_sha256_bytes(main_bytes)

    _write_json(
        isolated_workspace / "dag/v2/receipts/lean_pair.json",
        {
            "verified": True,
            "source": main_rel,
            "source_sha256": main_sha,
            "direct_imports": {helper_rel: helper_sha},
            "import_closure": {helper_rel: helper_sha},
            "allowed_axioms": ["propext", "Quot.sound"],
            "dependencies": {"pair_sound": ["propext", "Quot.sound"]},
        },
    )

    rust_rel = "code/rust/src/checks/checks_g03/src/pair_witness.rs"
    rust_bytes = b"#[test]\nfn test_pair_witness() { assert_eq!(2 + 2, 4); }\n"
    (isolated_workspace / rust_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / rust_rel).write_bytes(rust_bytes)
    rust_sha = compute_sha256_bytes(rust_bytes)
    _write_json(
        isolated_workspace / "dag/v2/receipts/rust_pair.json",
        {
            "schema": "omega_codex.gated_execution_receipt/2",
            "exit_code": 0,
            "result": "PASS",
            "tests_run": 1,
            "failures": 0,
            "errors": 0,
            "skipped": 0,
            "bound_sha256": {rust_rel: rust_sha},
        },
    )

    disk_rel = "dag/v2/evidence/pair_note.md"
    disk_bytes = b"Line 1\nLine 2\n"
    (isolated_workspace / disk_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / disk_rel).write_bytes(disk_bytes)

    cas_bytes = b"PAIR-CAS-OBJECT-BYTES"
    cas_sha = compute_sha256_bytes(cas_bytes)
    cas_rel = f"dag/v2/cas/{cas_sha}"
    (isolated_workspace / cas_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / cas_rel).write_bytes(cas_bytes)

    locators = [
        {
            "kind": "local_disk",
            "role": "doc_refs",
            "path": disk_rel,
            "line_start": 1,
            "line_end": 2,
            "content_sha256": compute_sha256_bytes(disk_bytes),
        },
        {
            "kind": "lean_decl",
            "role": "lean_theorems",
            "module": "MainPair",
            "file": main_rel,
            "theorems": ["pair_sound"],
            "receipt_path": "dag/v2/receipts/lean_pair.json",
            "allowed_axioms": ["propext", "Quot.sound"],
            "source_sha256": main_sha,
        },
        {
            "kind": "rust_check",
            "role": "rust_checks",
            "crate": "checks_g03",
            "target": "pair_witness",
            "test_name": "test_pair_witness",
            "file": rust_rel,
            "receipt_path": "dag/v2/receipts/rust_pair.json",
        },
        {
            "kind": "object_storage",
            "role": "cas_bundle",
            "provider": "vercel_blob",
            "bucket": "omega-private",
            "storage_key": cas_rel,
            "content_sha256": cas_sha,
            "byte_size": len(cas_bytes),
        },
    ]
    for loc in locators:
        res_loc = validate_locator(loc, base_dir=isolated_workspace, verify_files=True)
        assert res_loc.violations == (), f"Locator {loc['kind']} failed: {res_loc.violations}"

    eid = make_edge_id("OWE-01", "supplies_terms", "DER-70")
    owe_stmt = "Host terms S0_pair_host for multi-file Lean + Rust /2 check."
    der_stmt = "Derived theorem witnessed across multi-file Lean, Rust /2, disk, and CAS."
    doc = {
        "doc_id": "DOC-PAIR-70",
        "title": "Federated Multi-File Evidence",
        "rule_ids": ["RULE_PAIR_01"],
        "terms_applied": ["S0_pair_host"],
        "rationale": "Transfers S0_pair_host backed by Lean closure and Rust /2 receipt.",
        "countermodels_and_excluded_scope": ["Outside finite closure."],
        "witness_locators": [locators[1], locators[2]],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    graph = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "snapshot_revision": "rev-0001",
        "nodes": [
            {
                "schema_version": DAG_V2_SCHEMA_VERSION,
                "id": "OWE-01",
                "code": "O0.1",
                "title": "Pair Host",
                "statement": owe_stmt,
                "statement_sha256": compute_sha256_text(owe_stmt),
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "0_HOST_AND_ADMISSIONS",
                "holds_on": ["S0_pair_host"],
                "defines_terms": ["S0_pair_host"],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [eid],
                "incoming_edge_ids": [],
                "artifacts": [locators[0]],
                "revision": 1,
                "gate_status": "OWED",
            },
            {
                "schema_version": DAG_V2_SCHEMA_VERSION,
                "id": "DER-70",
                "code": "D4.70",
                "title": "Federated Witnessed Theorem",
                "statement": der_stmt,
                "statement_sha256": compute_sha256_text(der_stmt),
                "bucket": "DERIVED",
                "status_detail": "LEAN4_AND_RUST_VERIFIED",
                "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
                "holds_on": ["S0_pair_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [eid],
                "artifacts": locators,
                "revision": 1,
                "gate_status": "APPROVED",
            },
        ],
        "edges": [
            {
                "schema_version": DAG_V2_SCHEMA_VERSION,
                "edge_id": eid,
                "from_id": "OWE-01",
                "to_id": "DER-70",
                "kind": "supplies_terms",
                "is_deductive": True,
                "terms_applied": ["S0_pair_host"],
                "edge_terms_docs": [doc],
                "gate_status": "APPROVED",
                "note": "Supplies S0_pair_host.",
            }
        ],
    }

    v2_root = _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        graph,
        terms_catalog={"S0_pair_host": "OWE-01"},
        write_default_witness_receipts=False,
    )
    gate_ok = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("F3 x F4 strict pass")
    receipt = gate_ok.json()
    assert receipt["status"] == "PASS"
    checks = {c["id"]: c for c in receipt["checks"]}
    assert checks["LOCATOR_HASH_VALID"]["passed"] is True
    assert checks["LEAN_AXIOM_AND_RECEIPT_VALID"]["passed"] is True
    assert checks["RUST_RECEIPT_VALID"]["passed"] is True

    # E5 tamper Rust witness + local_disk witness on disk -> fail closed BLOCKED
    (isolated_workspace / rust_rel).write_bytes(b"#[test]\nfn tampered() {}\n")
    (isolated_workspace / disk_rel).write_bytes(b"TAMPERED-DISK-WITNESS\n")
    tamper_codes = validate_locator(locators[0], base_dir=isolated_workspace, verify_files=True).codes()
    assert "LOCATOR_HASH_MISMATCH" in tamper_codes

    gate_tamper = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert gate_tamper.returncode == 1
    bad_receipt = gate_tamper.json()
    assert bad_receipt["status"] == "BLOCKED"
    bad_checks = {c["id"]: c for c in bad_receipt["checks"]}
    assert bad_checks["RUST_RECEIPT_VALID"]["passed"] is False


def test_t3_04_f4_x_f11_oversized_object_storage_blob_syncs_cas_and_sqlite_e6(
    isolated_workspace: Path,
    repo_root: Path,
    sqlite_dag_db: sqlite3.Connection,
) -> None:
    """F4 x F11 (E6): >256 KB object_storage artifact truncates to <=8 KB in DB while full SHA stays in CAS."""
    raw_bytes = make_oversized_payload()
    storage_key = "storage/blobs/e6_sim_trace.log"
    cas_file = isolated_workspace / storage_key
    cas_file.parent.mkdir(parents=True, exist_ok=True)
    cas_file.write_bytes(raw_bytes)

    blob_rec = build_blob_record(storage_key, raw_bytes, content_type="text/plain")
    env_res = validate_blob_truncation_envelope(blob_rec, raw_bytes=raw_bytes)
    assert env_res.violations == (), f"E6 envelope validation failed: {env_res.violations}"
    assert blob_rec["body_omitted"] is True
    assert blob_rec["is_truncated"] is True
    assert len(blob_rec["head_excerpt"].encode("utf-8")) <= BLOB_HEAD_EXCERPT_BYTES

    graph = make_valid_dag_v2_graph(isolated_workspace)
    oversized_loc = {
        "kind": "object_storage",
        "role": "simulation_log",
        "provider": "vercel_blob",
        "bucket": "omega-codex-private",
        "storage_key": storage_key,
        "content_sha256": blob_rec["content_sha256"],
        "byte_size": blob_rec["byte_size"],
    }
    graph["nodes"][1]["artifacts"].append(oversized_loc)

    upsert_dag_v2_sqlite(sqlite_dag_db, graph, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)
    with sqlite_dag_db:
        sqlite_dag_db.execute(
            """
            INSERT INTO blobs (
                content_sha256, storage_key, byte_size, content_type,
                body_omitted, is_truncated, head_excerpt
            ) VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            (
                blob_rec["content_sha256"],
                blob_rec["storage_key"],
                blob_rec["byte_size"],
                blob_rec["content_type"],
                1,
                1,
                blob_rec["head_excerpt"],
            ),
        )

    loc_row = sqlite_dag_db.execute(
        "SELECT payload_json FROM artifact_locators WHERE owner_id = 'DER-52' AND role = 'simulation_log'"
    ).fetchone()
    assert loc_row is not None
    stored_loc = json.loads(loc_row["payload_json"])

    blob_row = sqlite_dag_db.execute(
        "SELECT content_sha256, storage_key, byte_size, body_omitted, is_truncated, head_excerpt "
        "FROM blobs WHERE storage_key = ?",
        (storage_key,),
    ).fetchone()
    assert blob_row is not None
    assert blob_row["body_omitted"] == 1
    assert blob_row["is_truncated"] == 1
    assert len(blob_row["head_excerpt"].encode("utf-8")) <= BLOB_HEAD_EXCERPT_BYTES
    assert stored_loc["content_sha256"] == blob_row["content_sha256"] == compute_sha256_bytes(cas_file.read_bytes())

    reader_sql = sorted((repo_root / "apps" / "codex_reader" / "sql" / "migrations").glob("*.sql"))
    omega_sql = repo_root / "apps" / "codex_search" / "atlas" / "supabase_research_memory_schema.sql"
    mig_summary = inspect_sql_migrations([*reader_sql, omega_sql])
    assert mig_summary["has_edge_transitions"] is True
    assert mig_summary["has_edge_terms_docs"] is True
    combined_sql = "\n".join(p.read_text(encoding="utf-8") for p in (*reader_sql, omega_sql)).lower()
    assert "artifact_locators" in combined_sql and "body_omitted" in combined_sql and "is_truncated" in combined_sql


def test_t3_05_f5_x_f3_paper_compiler_blocked_on_owed_or_failed_f3_gate(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """F5 x F3 (E5): Paper compiler passes F3-verified subgraph; blocks ESTABLISHED on OWED unless allow_conditional."""
    graph = copy.deepcopy(make_valid_dag_v2_graph(isolated_workspace))
    _materialize_sharded_store(isolated_workspace, repo_root, graph)

    out_ok = tmp_path / "compiled_ok"
    res_ok = run_paper_compiler_cli(
        ["OWE-01", "DER-52", "DER-102"],
        out_ok,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_ok, "compile-from-dag")
    res_ok.require_ok("F5 x F3 compile verified subgraph")
    out_data = _load_compile_output(res_ok.stdout, out_ok)
    _assert_nonempty_6_sections(out_data)
    cards_by_id = {c.get("claim_id"): c for c in out_data["claim_cards"]}
    assert cards_by_id["DER-52"]["claim_strength"] == "ESTABLISHED"
    assert cards_by_id["DER-52"]["has_owed_dependency"] is False
    assert out_data["lean_census"]["sorry_count"] == 0
    assert set(out_data["gate_52_receipt"].get("lean_verification", {}).get("axioms", [])) <= CORE_ALLOWED_LEAN_AXIOMS
    assert not (
        set(out_data["gate_52_receipt"].get("lean_verification", {}).get("axioms", [])) & FORBIDDEN_CORE_LEAN_AXIOMS
    )

    gate_52 = run_python_module(
        "apps.codex_papers.controllers.cli",
        ("republication-gate", "--paper-path", str(out_ok)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 x F3 52-point gate")
    assert gate_52.json().get("passed") is True or gate_52.json().get("status") == "PASS"

    # Inject unresolved OWED obligation OWE-99 -> DER-200
    owe_stmt = "Open proof obligation awaiting Lean 4 mechanization."
    owe_99 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-99",
        "code": "O6.99",
        "title": "Unresolved Obligation",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "layer": "6_OWED_BRIDGES",
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": ["T_open_boundary"],
        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": copy.deepcopy(graph["nodes"][0]["artifacts"]),
        "revision": 1,
        "gate_status": "OWED",
    }
    eid = make_edge_id("OWE-99", "derives", "DER-200")
    owe_99["outgoing_edge_ids"].append(eid)
    der_stmt = "Conditional result assuming OWE-99."
    der_200 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-200",
        "code": "D6.200",
        "title": "Conditional Theorem",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "CONDITIONAL_ON_OWED",
        "layer": "5_INTERNAL_METATHEORY",
        "holds_on": ["S0_lean_core_host", "T_open_boundary"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": copy.deepcopy(graph["nodes"][1]["artifacts"][2:4]),
        "revision": 1,
        "gate_status": "OWED",
    }
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-99",
        "to_id": "DER-200",
        "kind": "derives",
        "is_deductive": True,
        "terms_applied": ["T_open_boundary"],
        "edge_terms_docs": [
            make_edge_terms_doc("DOC-OWE99-DER200", ["T_open_boundary"], copy.deepcopy(graph["nodes"][1]["artifacts"][2:4]))
        ],
        "gate_status": "APPROVED",
        "note": "Depends on OWE-99.",
    }
    graph["nodes"].extend([owe_99, der_200])
    graph["edges"].append(edge)
    _materialize_sharded_store(isolated_workspace, repo_root, graph)

    res_owed = run_paper_compiler_cli(
        ["OWE-99", "DER-200"],
        tmp_path / "compiled_owed",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_owed, "compile-from-dag")
    assert res_owed.returncode != 0

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, tmp_path) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            resp = _post_or_assert(
                client.compile_paper,
                {
                    "dag_ids": ["OWE-99", "DER-200"],
                    "out_dir": str(tmp_path / "compiled_cond"),
                    "allow_conditional": True,
                },
            )
            assert resp.status_code != 404, "Endpoint POST /api/v2/papers/compile missing (HTTP 404)"
            cond_out = CodexApiClient.require_json(resp, expected_status=200)
            _assert_nonempty_6_sections(cond_out)
            cond_cards = {c.get("claim_id"): c for c in cond_out["claim_cards"]}
            assert cond_cards["DER-200"]["has_owed_dependency"] is True
            assert cond_cards["DER-200"]["claim_strength"] != "ESTABLISHED"


def test_t3_06_f5_x_f4_paper_compiler_resolves_all_9_locators_and_blocks_missing_disk(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """F5 x F4 (E5): Paper compiler resolves all 9 ArtifactLocator kinds and blocks when disk witness is deleted."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    assert {loc["kind"] for loc in graph["nodes"][1]["artifacts"]} == set(LOCATOR_KINDS)
    _materialize_sharded_store(isolated_workspace, repo_root, graph)

    out_ok = tmp_path / "compiled_9loc"
    res = run_paper_compiler_cli(
        ["OWE-01", "DER-52"],
        out_ok,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res, "compile-from-dag")
    res.require_ok("F5 x F4 9-locator compile")
    output = _load_compile_output(res.stdout, out_ok)
    _assert_nonempty_6_sections(output)

    refs_md = output["references_md"]
    for token in (
        "der52_note.md",
        "1-3",
        "OmegaCodex.RetentionState",
        "checks_g03",
        "anomalon_vec_store_001",
        "claim_versions",
        "neo4j://omega-codex/nodes/DER-52",
        "der52_bundle.bin",
        "10.5281/zenodo.1234567",
    ):
        assert token in refs_md, f"Missing locator provenance {token!r} in references_md"

    ledger_ok = (out_ok / "claim_ledger.yaml").is_file() or bool(list(out_ok.glob("*_claim_ledger.md")))
    assert ledger_ok, f"Expected claim_ledger.yaml or *_claim_ledger.md in {out_ok}"
    sums_path = out_ok / "SHA256SUMS"
    assert sums_path.is_file()
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            digest, rel = line.split(None, 1)
            assert is_sha256_hex(digest), f"Invalid SHA-256 in SHA256SUMS: {line!r}"
            target = out_ok / rel.lstrip("*").strip()
            assert target.is_file() and compute_sha256_bytes(target.read_bytes()) == digest

    # E5 delete disk witness and assert compiler blocks
    poison_e5_missing_or_stale_locator(graph, isolated_workspace, mode="missing")
    res_missing = run_paper_compiler_cli(
        ["OWE-01", "DER-52"],
        tmp_path / "compiled_missing",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_missing, "compile-from-dag")
    assert res_missing.returncode != 0


def test_t3_07_f6_x_f3_ingested_source_stays_quarantined_until_f3_receipts_supplied(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """F6 x F3 (E1, E10): External ingest stages QUARANTINED_UNVERIFIED (AuthorityEffect: None) until F3 gate passes."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_sharded_store(isolated_workspace, repo_root, graph)

    sorry_path = tmp_path / "SorryCandidate.lean"
    sorry_bytes = make_synthetic_lean_module(with_sorry=True).encode("utf-8")
    sorry_path.write_bytes(sorry_bytes)

    res_sorry = run_ingest_cli(
        str(sorry_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_sorry, "ingest-source")
    res_sorry.require_ok("F6 x F3 ingest sorry Lean module")
    prop_sorry = res_sorry.json()
    validate_ingestion_proposal(prop_sorry).raise_if_failed("F6 x F3 sorry IngestionProposal")
    assert prop_sorry["authority_effect"] == "None"
    assert prop_sorry["triage_status"] == "QUARANTINED_UNVERIFIED"
    assert prop_sorry["new_nodes"][0]["bucket"] == "OWED"
    assert prop_sorry["new_nodes"][0]["gate_status"] == "QUARANTINED_UNVERIFIED"

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, tmp_path) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            verify_resp = _post_or_assert(client.verify_proposal, prop_sorry["proposal_id"])
            assert verify_resp.status_code != 404
            receipt_sorry = verify_resp.json()
            validate_gate_receipt(receipt_sorry).raise_if_failed("F6 x F3 blocked receipt")
            assert receipt_sorry["status"] != "PASS"

            # Clean Lean + Rust + CAS deduplication check; human-promotion-firewall blocks auto PROMOTED
            clean_text = make_synthetic_lean_module()
            clean_sha = compute_sha256_bytes(clean_text.encode("utf-8"))
            clean_resp = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": "url",
                    "identifier": "clean-lean-candidate",
                    "uri": "https://example.org/CleanCandidate.lean",
                    "media_type": "text/plain",
                    "filename": "CleanCandidate.lean",
                    "content": clean_text,
                    "content_sha256": clean_sha,
                    "attach_to": "DER-52",
                },
            )
            assert clean_resp.status_code != 404, "Endpoint POST /api/v2/ingest/source missing (HTTP 404)"
            assert clean_resp.status_code in (200, 201)
            clean_prop = clean_resp.json()
            validate_ingestion_proposal(clean_prop).raise_if_failed("F6 x F3 clean proposal")
            assert clean_prop["authority_effect"] == "None"

            dup_resp = _post_or_assert(
                client.ingest_source,
                {
                    "scheme": "url",
                    "identifier": "clean-lean-candidate",
                    "uri": "https://example.org/CleanCandidate.lean",
                    "media_type": "text/plain",
                    "filename": "CleanCandidate.lean",
                    "content": clean_text,
                    "content_sha256": clean_sha,
                    "attach_to": "DER-52",
                },
            )
            assert dup_resp.status_code in (200, 201)
            assert dup_resp.json().get("deduplicated") is True or dup_resp.json().get("triage_reused") is True
            assert clean_prop.get("promotion_status") != "PROMOTED"


def test_t3_08_f6_x_f7_ingested_zenodo_arxiv_tagged_with_domain_taxonomy_validated(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """F6 x F7 (E4): Ingested Zenodo/arXiv sources classify into multi-domain taxonomy; cross-domain defaults motivates_bridge."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    v2_root = _materialize_sharded_store(isolated_workspace, repo_root, graph)

    # First verify cross-domain taxonomy & motivates_bridge rule in anomalon.omega_engine_operations.operations.dag.taxonomy.catalogue + dag_v2_gate
    cat_ok = run_python_module(
        "anomalon.omega_engine_operations.operations.dag.taxonomy.catalogue",
        ("check", "--v2-root", str(v2_root), "--repo-root", str(isolated_workspace)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    )
    assert cat_ok.returncode == 0, f"anomalon.omega_engine_operations.operations.dag.taxonomy.catalogue check failed: {cat_ok.stderr}"

    # Then exercise M3 external ingest CLI for Zenodo + arXiv attached to DER-52
    zenodo_src = make_synthetic_zenodo_source()
    zenodo_path = tmp_path / "zenodo_bridge.md"
    zenodo_path.write_bytes(zenodo_src["raw_bytes"])

    arxiv_src = make_synthetic_arxiv_source()
    arxiv_path = tmp_path / "arxiv_bridge.tex"
    arxiv_path.write_bytes(arxiv_src["raw_bytes"])

    res_zen = run_ingest_cli(
        str(zenodo_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_zen, "ingest-source")
    res_zen.require_ok("F6 x F7 Zenodo ingest-source")
    zen_prop = res_zen.json()
    validate_ingestion_proposal(zen_prop).raise_if_failed("F6 x F7 Zenodo proposal")

    res_arx = run_ingest_cli(
        str(arxiv_path),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_arx, "ingest-source")
    res_arx.require_ok("F6 x F7 arXiv ingest-source")
    arx_prop = res_arx.json()
    validate_ingestion_proposal(arx_prop).raise_if_failed("F6 x F7 arXiv proposal")
    assert zen_prop["authority_effect"] == "None"
    assert arx_prop["authority_effect"] == "None"
    assert len(zen_prop["new_nodes"]) >= 1
    subjects = zen_prop["new_nodes"][0].get("subjects", [])
    assert any(s.get("system") in {"PhySH", "MeSH", "IEEE", "ATLA", "MSC2020"} for s in subjects)
    for edge in zen_prop.get("new_edges", []):
        if edge.get("kind") == "motivates_bridge":
            assert edge.get("is_deductive") is False


def test_t3_09_f7_x_f10_hybrid_search_and_packet_pre_limit_subject_filter_205_decoys(
    isolated_workspace: Path,
    repo_root: Path,
    sqlite_dag_db: sqlite3.Connection,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """F7 x F10 (E7): Pre-LIMIT MeSH:D004813 filter overcomes 205 MSC2020 decoys across two snapshots in SQLite & HTTP."""
    graph_v1 = make_valid_dag_v2_graph(isolated_workspace)
    graph_v2 = copy.deepcopy(make_valid_dag_v2_graph(isolated_workspace))
    graph_v2["snapshot_revision"] = "rev-0002"

    for idx in range(205):
        stmt = f"retention retention retention decoy theorem {idx}"
        graph_v2["nodes"].append(
            {
                "schema_version": DAG_V2_SCHEMA_VERSION,
                "id": f"MSC-DEC-{idx:03d}",
                "code": f"M4.{idx:03d}",
                "title": "Retention MSC Decoy",
                "statement": stmt,
                "statement_sha256": compute_sha256_text(stmt),
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
                "holds_on": ["S0_lean_core_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        )

    med_stmt = "Clinical retention trial outcome under S0_lean_core_host."
    med_target = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "MED-900",
        "code": "MED.900",
        "title": "Clinical Epidemiology Retention Target",
        "statement": med_stmt,
        "statement_sha256": compute_sha256_text(med_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_VERIFIED",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": [],
        "subjects": [{"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": [],
        "revision": 1,
        "gate_status": "APPROVED",
    }
    graph_v2["nodes"].append(med_target)

    upsert_dag_v2_sqlite(sqlite_dag_db, graph_v1, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)
    upsert_dag_v2_sqlite(sqlite_dag_db, graph_v2, snapshot_revision="rev-0002", snapshot_seq=2, is_published=True)

    sqlite_hits = query_sqlite_fts_filtered(sqlite_dag_db, "retention", subject_code="D004813", limit=1)
    assert [h["claim_id"] for h in sqlite_hits] == ["MED-900"]
    assert sqlite_hits[0]["snapshot_revision"] == "rev-0002"

    _materialize_sharded_store(isolated_workspace, repo_root, graph_v2)
    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, tmp_path) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            search_resp = _post_or_assert(
                client.search_hybrid,
                {"query": "retention", "subject": "D004813", "limit": 5},
            )
            search_data = CodexApiClient.require_json(search_resp, expected_status=200)
            validate_hybrid_search_result(search_data, expected_subject="D004813").raise_if_failed(
                "F7 x F10 pre-LIMIT subject search"
            )
            assert any(hit["claim_id"] == "MED-900" for hit in search_data["hits"])

            pkt_resp = _post_or_assert(
                client.build_packet,
                {"question": "MED-900", "token_budget": 3000},
            )
            packet = CodexApiClient.require_json(pkt_resp, expected_status=200)
            assert is_strict_int(packet.get("estimated_tokens_used")) and packet["estimated_tokens_used"] <= 3000
            assert "S0_lean_core_host" in packet.get("included_term_definitions", {})


def test_t3_10_f8_x_f9_explorer_node_to_edge_drawer_and_gap_workbench_playwright(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
    tmp_path: Path,
) -> None:
    """F8 x F9 (E2, E8): Playwright Explorer (2D R1-R7) -> prerequisiteChain -> Edge Drawer -> /gaps & readonly."""
    from playwright.sync_api import sync_playwright

    web_dir = repo_root / "apps" / "codex_reader" / "web"
    probe_web_static(web_dir, require_dist=True)

    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_sharded_store(isolated_workspace, repo_root, graph)
    launch_kwargs = resolve_playwright_chromium()

    console_errors: list[str] = []
    page_errors: list[str] = []
    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, tmp_path) as api_url:
        with CodexApiClient(api_url) as client:
            chain_data = CodexApiClient.require_json(client.get_node_chain("DER-52"), expected_status=200)
            chain_ids = [
                item["id"] if isinstance(item, dict) else item
                for item in chain_data.get("prerequisiteChain", chain_data.get("chain", []))
            ]
            assert "OWE-01" in chain_ids and "DER-52" in chain_ids

        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                page = browser.new_page()
                page.on("console", lambda m: console_errors.append(m.text) if m.type == "error" else None)
                page.on("pageerror", lambda e: page_errors.append(str(e)))

                page.goto(f"{ui_url}/explore", wait_until="networkidle")
                auth_gate_login(page)
                page.wait_for_load_state("networkidle")

                switch_2d = page.get_by_role("button", name="2D")
                assert switch_2d.count() >= 1
                switch_2d.first.click()
                page.wait_for_timeout(250)

                der52_el = page.locator("[data-node-id='DER-52'], button:has-text('DER-52')").first
                der52_el.click()
                page.wait_for_timeout(250)
                ol_chain = page.locator("ol[aria-label*='prerequisite'], ol[data-testid='prerequisite-chain']")
                assert ol_chain.count() >= 1

                edge_id = "EDGE::OWE-01::supplies_terms::DER-52"
                edge_el = page.locator(f"[data-edge-id='{edge_id}'], button:has-text('{edge_id}')").first
                edge_el.click()
                page.wait_for_timeout(250)
                explorer_text = page.locator("body").inner_text()
                assert "DOC-OWE01-DER52-01" in explorer_text

                page.goto(f"{ui_url}/gaps", wait_until="networkidle")
                assert "IMG-01" in page.locator("body").inner_text()

                page.goto(f"{ui_url}/gaps?mode=readonly", wait_until="networkidle")
                ro_text = page.locator("body").inner_text()
                assert "Read-Only" in ro_text
                assert "Submit Proposal" not in ro_text
                mutation_btns = page.locator(
                    "button:has-text('Submit Proposal'), button:has-text('Propose'), button:has-text('Fix')"
                )
                for idx in range(mutation_btns.count()):
                    assert mutation_btns.nth(idx).is_disabled()
            finally:
                browser.close()

    assert console_errors == []
    assert page_errors == []


def test_t3_11_f9_x_f10_gap_workbench_lease_claim_and_optimistic_concurrency_sse(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """F9 x F10 (E10): Gap Finder -> Q4 lease claim (409 contention) -> stale revision 409 -> grounded SSE chat."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_sharded_store(isolated_workspace, repo_root, graph)

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, tmp_path) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)

            gaps_resp = client.get_gaps()
            gap_report = CodexApiClient.require_json(gaps_resp, expected_status=200)
            validate_gap_report(gap_report).raise_if_failed("F9 x F10 GapReport")
            assert any(item["target_id"] == "IMG-01" for item in gap_report["gaps"])

            lease_1 = _post_or_assert(
                client.claim_lease,
                {"target_id": "IMG-01", "queue": "Q4", "agent_id": "worker-t3-a", "ttl_seconds": 300},
            )
            assert lease_1.status_code in (200, 201), (
                f"Expected Q4 lease claim success, got {lease_1.status_code}: {lease_1.text[:300]}"
            )
            lease_2 = _post_or_assert(
                client.claim_lease,
                {"target_id": "IMG-01", "queue": "Q4", "agent_id": "worker-t3-b", "ttl_seconds": 300},
            )
            assert lease_2.status_code == 409

            prop_ok = _post_or_assert(
                client.propose_node,
                {
                    "id": "OWE-910",
                    "code": "O7.910",
                    "title": "Gap Remediation Candidate",
                    "statement": "Candidate bridge remediation staged via workbench.",
                    "holds_on": ["S0_lean_core_host"],
                    "defines_terms": [],
                    "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                    "snapshot_revision": "rev-0001",
                },
            )
            assert prop_ok.status_code in (200, 201)
            assert prop_ok.json().get("gate_status") == "QUARANTINED_UNVERIFIED"

            prop_stale = _post_or_assert(
                client.propose_node,
                {
                    "claim_id": "DER-52",
                    "id": "DER-52",
                    "title": "Stale Revision Conflict",
                    "statement": "Competing edit against stale snapshot revision.",
                    "holds_on": ["S0_lean_core_host"],
                    "snapshot_revision": "rev-0000-stale",
                    "expected_revision": 0,
                },
            )
            assert prop_stale.status_code == 409

            events = _post_or_assert(
                client.stream_chat,
                {
                    "query": "What gap blocks IMG-01?",
                    "provider": "local_index",
                    "active_claim_id": "IMG-01",
                },
                path="/api/v2/chat",
            )
            kinds = [ev.data.get("type") if isinstance(ev.data, dict) else ev.event for ev in events]
            for expected_kind in ("THOUGHT", "META", "CITATION", "FINAL_RESPONSE", "SUGGESTION", "DONE"):
                assert expected_kind in kinds
            assert kinds[-1] == "DONE"


def test_t3_12_f10_x_f11_multi_store_snapshot_pinning_sqlite_atlas_pg_contract(
    isolated_workspace: Path,
    repo_root: Path,
    sqlite_dag_db: sqlite3.Connection,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """F10 x F11 (E6, E7, E12): Atlas build-db + build-packet snapshot pinning + SQLite/API parity + isolated PG."""
    export_dir = tmp_path / "atlas_export"
    atlas_db = tmp_path / "omega_memory.sqlite3"
    snap_rev = "a" * 40
    _write_minimal_atlas_export_bundle(export_dir, snap_rev)

    run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(atlas_db), "build-db", "--export-dir", str(export_dir)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F10 x F11 atlas memory build-db")

    pkt_res = run_python_module(
        "apps.codex_search.atlas",
        ("memory", "--db", str(atlas_db), "build-packet", "DER-52", "--token-budget", "3000"),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F10 x F11 atlas memory build-packet")
    pkt = pkt_res.json()
    assert pkt["snapshot_revision"] == snap_rev
    assert is_strict_int(pkt.get("estimated_tokens_used")) and pkt["estimated_tokens_used"] <= 3000
    assert "S0_lean_core_host" in pkt.get("included_term_definitions", {})

    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_sharded_store(isolated_workspace, repo_root, graph)
    upsert_dag_v2_sqlite(sqlite_dag_db, graph, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)
    sqlite_nodes = sqlite_dag_db.execute("SELECT COUNT(*) FROM claims WHERE snapshot_revision = 'rev-0001'").fetchone()[0]
    sqlite_edges = sqlite_dag_db.execute(
        "SELECT COUNT(*) FROM edge_transitions WHERE snapshot_revision = 'rev-0001'"
    ).fetchone()[0]

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, tmp_path) as base_url:
        with CodexApiClient(base_url) as client:
            overview = CodexApiClient.require_json(client.graph_overview(), expected_status=200)
            assert len(overview.get("nodes", [])) == sqlite_nodes
            assert len(overview.get("edges", [])) == sqlite_edges

    reader_sql = sorted((repo_root / "apps" / "codex_reader" / "sql" / "migrations").glob("*.sql"))
    omega_sql = repo_root / "apps" / "codex_search" / "atlas" / "supabase_research_memory_schema.sql"
    report = inspect_sql_migrations([*reader_sql, omega_sql])
    assert report["has_hybrid_filtered"] is True
    assert report["has_snapshot_seq"] is True
    assert report["has_enable_rls"] is True

    dsn = require_pg_dsn()
    with isolated_temp_postgres_db(dsn, use_target_db_directly=False) as temp_dsn:
        import psycopg

        omega_text = omega_sql.read_text(encoding="utf-8")
        reader_texts = [p.read_text(encoding="utf-8") for p in reader_sql]
        with psycopg.connect(temp_dsn) as conn:
            for _ in range(2):
                conn.execute(omega_text)
                for sql_txt in reader_texts:
                    conn.execute(sql_txt)
            conn.commit()
            fn_row = conn.execute(
                "SELECT routine_name FROM information_schema.routines "
                "WHERE routine_schema = 'omega_memory' AND routine_name = 'hybrid_search_claims_filtered'"
            ).fetchone()
            assert fn_row is not None
