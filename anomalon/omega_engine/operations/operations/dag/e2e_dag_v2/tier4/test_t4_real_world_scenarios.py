"""Tier 4 real-world end-to-end scenario tests (`T4-S1`..`T4-S7`) across physics, engineering, medicine, theology/philosophy, external ingestion, 9-locator compilation, and interactive UI/concurrency."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import copy
import hashlib
from http.server import BaseHTTPRequestHandler
import inspect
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
    make_all_9_locators,
    make_edge_terms_doc,
    make_oversized_payload,
    make_synthetic_arxiv_source,
    make_synthetic_zenodo_source,
    make_valid_dag_v2_graph,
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
    is_sha256_hex,
    is_strict_int,
    make_edge_id,
    probe_playwright_page,
    probe_web_static,
    query_sqlite_fts_filtered,
    resolve_playwright_chromium,
    run_dag_v2_gate,
    run_ingest_cli,
    run_paper_compiler_cli,
    run_python_module,
    upsert_dag_v2_sqlite,
    validate_blob_truncation_envelope,
    validate_dag_node_v2,
    validate_gap_report,
    validate_graph_invariants,
    validate_hybrid_search_result,
    validate_ingestion_proposal,
    validate_paper_compile_output,
)

pytestmark = pytest.mark.tier4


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
    for src_file in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / src_file.name).write_bytes(src_file.read_bytes())


def _receipt_schema_validator(repo_root: Path) -> Draft202012Validator:
    schema = json.loads((repo_root / "dag/v2/schemas/dag_v2.schema.json").read_text(encoding="utf-8"))
    return Draft202012Validator({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/GateReceipt",
    })


def _write_lean_witness_with_receipt(
    ws: Path,
    *,
    rel_path: str,
    module_name: str,
    theorem_name: str,
    receipt_rel: str,
    axioms: list[str] | None = None,
) -> dict[str, Any]:
    used_axioms = axioms if axioms is not None else ["propext", "Quot.sound"]
    lean_text = f"theorem {theorem_name} : True := trivial\n"
    lean_bytes = lean_text.encode("utf-8")
    target = ws / rel_path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(lean_bytes)
    lean_sha = compute_sha256_bytes(lean_bytes)
    _write_json(
        ws / receipt_rel,
        {
            "verified": True,
            "source": rel_path,
            "source_sha256": lean_sha,
            "direct_imports": {},
            "import_closure": {},
            "allowed_axioms": ["propext", "Quot.sound"],
            "dependencies": {theorem_name: used_axioms},
        },
    )
    return {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": module_name,
        "file": rel_path,
        "theorems": [theorem_name],
        "receipt_path": receipt_rel,
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }


def _write_rust_witness_with_receipt(
    ws: Path,
    *,
    rel_path: str,
    target_name: str,
    test_name: str,
    receipt_rel: str,
) -> dict[str, Any]:
    rust_text = f"#[test]\nfn {test_name}() {{ assert_eq!(1 + 1, 2); }}\n"
    rust_bytes = rust_text.encode("utf-8")
    target = ws / rel_path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(rust_bytes)
    rust_sha = compute_sha256_bytes(rust_bytes)
    _write_json(
        ws / receipt_rel,
        {
            "schema": "omega_codex.gated_execution_receipt/2",
            "exit_code": 0,
            "result": "PASS",
            "tests_run": 1,
            "failures": 0,
            "errors": 0,
            "skipped": 0,
            "bound_sha256": {rel_path: rust_sha},
        },
    )
    return {
        "kind": "rust_check",
        "role": "rust_checks",
        "crate": "checks_g03",
        "target": target_name,
        "test_name": test_name,
        "file": rel_path,
        "receipt_path": receipt_rel,
    }


def _materialize_sharded_store(
    ws: Path,
    repo_root: Path,
    *,
    nodes: list[dict[str, Any]],
    edges: list[dict[str, Any]],
    terms_catalog: dict[str, str],
    title: str,
    snapshot_seq: int = 1,
    snapshot_revision: str = "rev-0001",
    lean_modules: int = 1,
    lean_theorems: int = 1,
) -> Path:
    _copy_base_taxonomy(ws, repo_root)
    v2_root = ws / "dag/v2"
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts", "schemas"):
        (v2_root / sub).mkdir(parents=True, exist_ok=True)

    for node in nodes:
        nid = node["id"]
        _write_json(v2_root / f"nodes/{_shard_prefix(nid)}/{_fs_stem(nid)}.json", node)
    for edge in edges:
        eid = edge["edge_id"]
        edge_obj = {"schema_version": DAG_V2_SCHEMA_VERSION, **edge}
        _write_json(v2_root / f"edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge_obj)

    _write_json(v2_root / "indexes/terms_catalog.json", terms_catalog)
    _write_json(v2_root / "indexes/source_graphs_tfqm.json", {})
    _write_json(
        v2_root / "manifest.json",
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "title": title,
            "description": f"Isolated Tier 4 E2E store: {title}.",
            "migrated_from_v1_sha256": "0" * 64,
            "snapshot_seq": snapshot_seq,
            "snapshot_revision": snapshot_revision,
            "sharding_spec": {
                "algorithm": "sha256_prefix",
                "prefix_hex_chars": 2,
                "max_stem_chars": 80,
                "colon_replacement": "__",
            },
            "buckets": {"DERIVED": "Derived", "OWED": "Owed", "IMAGINED": "Imagined"},
            "claim_hygiene_scope": {
                "supports": title,
                "does_not_support": "Unattested external claims",
                "narrowest_defensible_claim": "Bounded Tier 4 E2E verification slice",
                "next_test_needed": "Full M1-M4 integrated suite",
            },
            "review_checkpoints": [],
            "subject_systems_ref": "dag/taxonomy/subject_systems.json",
            "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
            "source_graphs_ref": "indexes/source_graphs_tfqm.json",
            "terms_catalog_ref": "indexes/terms_catalog.json",
            "counts": {
                "nodes": len(nodes),
                "edges": len(edges),
                "terms_docs": 0,
                "terms_catalog": len(terms_catalog),
                "lean_modules": lean_modules,
                "lean_theorems": lean_theorems,
            },
        },
    )
    return v2_root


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


def _assert_nonempty_6_sections(output: dict[str, Any]) -> None:
    validate_paper_compile_output(output).raise_if_failed("F5 PaperCompileOutput")
    sections = output["sections"]
    assert len(sections) >= 6, f"Expected >= 6 manuscript sections, got {len(sections)}"
    for idx, sec in enumerate(sections):
        assert isinstance(sec, dict), f"sections[{idx}] must be dict, got {type(sec).__name__}"
        title = sec.get("title")
        body = sec.get("markdown") if "markdown" in sec else sec.get("content")
        assert isinstance(title, str) and title.strip(), (
            f"sections[{idx}].title must be non-empty, got {title!r}"
        )
        assert isinstance(body, str) and body.strip(), (
            f"sections[{idx}] markdown/content must be non-empty, got {body!r}"
        )


def _assert_cli_subcommand_recognized(res: Any, subcommand: str) -> None:
    assert "ModuleNotFoundError" not in res.stderr, (
        f"Pre-implementation guard: {subcommand!r} CLI failed on import (rc={res.returncode}): {res.stderr[:500]}"
    )
    assert res.returncode != 2 and "invalid choice" not in res.stderr.lower(), (
        f"Pre-implementation guard: {subcommand!r} CLI subcommand missing/unrecognized "
        f"(rc={res.returncode}): {res.stderr[:500]}"
    )


def _require_v2_routes_available(client: CodexApiClient) -> None:
    try:
        overview = client.graph_overview()
    except httpx.HTTPError as exc:
        raise AssertionError(
            f"HTTP transport error on GET /api/v2/graph/overview pre-flight check: {exc}"
        ) from exc
    assert overview.status_code != 404, (
        f"Pre-implementation guard: /api/v2/* endpoints missing "
        f"(GET /api/v2/graph/overview returned {overview.status_code})"
    )


def _post_or_assert(fn: Callable[..., httpx.Response], *args: Any, **kwargs: Any) -> httpx.Response:
    try:
        return fn(*args, **kwargs)
    except httpx.HTTPError as exc:
        raise AssertionError(
            f"HTTP transport error on /api/v2/* POST endpoint: {exc}"
        ) from exc


@contextmanager
def _start_real_codex_server(
    workspace: Path,
    repo_root: Path,
    port: int,
    *,
    scratch_dir: Path | None = None,
) -> Iterator[str]:
    from apps.codex_reader.chat_api.entrypoints.server import create_server

    preview_dir = workspace / "apps" / "codex_reader" / "web" / "public" / "preview"
    preview_dir.mkdir(parents=True, exist_ok=True)
    if not (preview_dir / "manifest.json").is_file():
        _write_json(
            preview_dir / "manifest.json",
            {"git_revision": "rev-0001", "node_count": 0, "open_obligation_count": 0},
        )
    if not (preview_dir / "claims.json").is_file():
        (preview_dir / "claims.json").write_text("[]", encoding="utf-8")
    if not (preview_dir / "atlas_sections.json").is_file():
        (preview_dir / "atlas_sections.json").write_text("[]", encoding="utf-8")
    dotenv_path = workspace / ".env"
    if not dotenv_path.is_file():
        dotenv_path.write_text("", encoding="utf-8")

    sig = inspect.signature(create_server)
    kwargs: dict[str, Any] = {}
    if "v2_root" in sig.parameters:
        kwargs["v2_root"] = workspace / "dag" / "v2"
    if "repo_root" in sig.parameters:
        kwargs["repo_root"] = repo_root
    if "binary_path" in sig.parameters:
        prebuilt_exe = repo_root / "code" / "rust" / "target" / "debug" / "dag_v2_gate.exe"
        if prebuilt_exe.exists():
            kwargs["binary_path"] = prebuilt_exe
    if "scratch_dir" in sig.parameters and scratch_dir is not None:
        kwargs["scratch_dir"] = scratch_dir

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


def test_t4_s1_physics_derivation_and_multi_store_paper_synthesis(
    isolated_workspace: Path,
    repo_root: Path,
    sqlite_dag_db: sqlite3.Connection,
    tmp_path: Path,
) -> None:
    """T4-S1: Physics derivation (PhySH + MSC2020) across Lean 4.33.0, Rust checks_g03, PG, disk, gate PASS, and 52-point paper."""
    lean_loc = _write_lean_witness_with_receipt(
        isolated_workspace,
        rel_path="lean4/Physics/SchrodingerGauge.lean",
        module_name="Physics.SchrodingerGauge",
        theorem_name="discrete_schrodinger_unitary",
        receipt_rel="dag/v2/receipts/lean_phys_01.json",
        axioms=["propext", "Quot.sound"],
    )
    rust_loc = _write_rust_witness_with_receipt(
        isolated_workspace,
        rel_path="code/rust/src/checks/checks_g03/src/phys_gauge.rs",
        target_name="schrodinger_gauge_step",
        test_name="test_discrete_gauge_norm_conservation",
        receipt_rel="dag/v2/receipts/rust_phys_01.json",
    )
    disk_rel = "dag/v2/evidence/phys_01_note.md"
    disk_bytes = b"# Discrete Gauge-Schrodinger Derivation\n\nNorm conservation witness.\n"
    (isolated_workspace / disk_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / disk_rel).write_bytes(disk_bytes)
    disk_loc = {
        "kind": "local_disk",
        "role": "doc_refs",
        "path": disk_rel,
        "line_start": 1,
        "line_end": 3,
        "content_sha256": compute_sha256_bytes(disk_bytes),
        "symbol": "DER-PHYS-01",
    }
    pg_loc = {
        "kind": "postgres_pgvector",
        "role": "memory_row",
        "dsn_alias": "supabase_primary",
        "schema": "omega_memory",
        "table": "claim_versions",
        "primary_key": "DER-PHYS-01@rev-0001",
        "snapshot_revision": 1,
    }

    eid = make_edge_id("OWE-PHYS-01", "supplies_terms", "DER-PHYS-01")
    owe_stmt = "Host carries S0_phys_finite_lattice and contextuality carrier terms."
    der_stmt = "Discrete gauge-gravity Schrodinger evolution preserves norm under S0_phys_finite_lattice."
    owe_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-PHYS-01",
        "code": "O0.P1",
        "title": "Finite Lattice Contextuality Host",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_phys_finite_lattice"],
        "defines_terms": ["S0_phys_finite_lattice"],
        "subjects": [{"system": "MSC2020", "code": "81P13", "key": "contextuality"}],
        "outgoing_edge_ids": [eid],
        "incoming_edge_ids": [],
        "artifacts": [disk_loc],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(owe_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    der_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-PHYS-01",
        "code": "D3.P1",
        "title": "Discrete Schrodinger Gauge Bound",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "3_QUANTUM_SUBSTRATE",
        "holds_on": ["S0_phys_finite_lattice"],
        "defines_terms": [],
        "subjects": [
            {
                "system": "PhySH",
                "code": "645b6143-f550-4fbd-9800-3a1da372088f",
                "key": "schrodinger-equation",
            },
            {"system": "MSC2020", "code": "81P13", "key": "contextuality"},
        ],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": [lean_loc, rust_loc, pg_loc, disk_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(der_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-PHYS-01",
        "title": "Physics Lattice Terms Evidence",
        "rule_ids": ["RULE_TERMS_SUPPLY_001", "RULE_LEAN_CORE_4_33"],
        "terms_applied": ["S0_phys_finite_lattice"],
        "rationale": "Transfers finite lattice host terms to discrete Schrodinger derivation.",
        "countermodels_and_excluded_scope": ["Fails on continuum non-finite Hilbert spaces."],
        "witness_locators": [lean_loc, rust_loc, pg_loc, disk_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-PHYS-01",
        "to_id": "DER-PHYS-01",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_phys_finite_lattice"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Physics derivation supplies finite lattice terms.",
    }

    graph = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "snapshot_revision": "rev-0001",
        "nodes": [owe_node, der_node],
        "edges": [edge],
    }
    validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
        "T4-S1 physics graph invariants"
    )
    v2_root = _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        nodes=[owe_node, der_node],
        edges=[edge],
        terms_catalog={"S0_phys_finite_lattice": "OWE-PHYS-01"},
        title="T4-S1 Physics Derivation Store",
    )

    gate_res = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("T4-S1 dag_v2_gate strict")
    receipt = gate_res.json()
    assert receipt["status"] == "PASS"
    assert [c["id"] for c in receipt["checks"]] == list(REQUIRED_GATE_CHECKS)
    assert all(c["passed"] is True for c in receipt["checks"])
    assert not list(_receipt_schema_validator(repo_root).iter_errors(receipt))

    upsert_dag_v2_sqlite(sqlite_dag_db, graph, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)
    sqlite_hits = query_sqlite_fts_filtered(
        sqlite_dag_db,
        "Schrodinger",
        subject_code="645b6143-f550-4fbd-9800-3a1da372088f",
        limit=5,
    )
    assert [h["claim_id"] for h in sqlite_hits] == ["DER-PHYS-01"]

    out_dir = tmp_path / "t4_s1_paper"
    compile_res = run_paper_compiler_cli(
        ["OWE-PHYS-01", "DER-PHYS-01"],
        out_dir,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("T4-S1 compile-from-dag")
    output = _load_compile_output(compile_res.stdout, out_dir)
    _assert_nonempty_6_sections(output)

    cards_by_id = {c.get("claim_id"): c for c in output["claim_cards"]}
    assert "DER-PHYS-01" in cards_by_id
    phys_card = cards_by_id["DER-PHYS-01"]
    assert phys_card.get("claim_strength") == "ESTABLISHED"
    assert phys_card.get("has_owed_dependency") is False
    assert isinstance(phys_card.get("holds_on"), list) and "S0_phys_finite_lattice" in phys_card["holds_on"]
    assert isinstance(phys_card.get("countermodel"), str) and phys_card["countermodel"].strip()

    census = output["lean_census"]
    assert is_strict_int(census.get("sorry_count")) and census["sorry_count"] == 0
    lean_axioms = set(output["gate_52_receipt"].get("lean_verification", {}).get("axioms", []))
    assert lean_axioms <= CORE_ALLOWED_LEAN_AXIOMS
    assert not (lean_axioms & FORBIDDEN_CORE_LEAN_AXIOMS)
    assert (out_dir / "SHA256SUMS").is_file()
    assert (out_dir / "zenodo_metadata.json").is_file()

    for line in (out_dir / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.split(None, 1)
        assert is_sha256_hex(digest)
        target = out_dir / rel.lstrip("*").strip()
        assert target.is_file() and compute_sha256_bytes(target.read_bytes()) == digest

    gate52_res = run_python_module(
        "apps.codex_papers.controllers.cli",
        ("republication-gate", "--paper-path", str(out_dir)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("T4-S1 52-point republication-gate")
    gate52 = gate52_res.json()
    assert gate52.get("passed") is True or gate52.get("status") == "PASS"


def test_t4_s2_engineering_discretization_and_object_storage_audit(
    isolated_workspace: Path,
    repo_root: Path,
    sqlite_dag_db: sqlite3.Connection,
) -> None:
    """T4-S2: IEEE Control_Systems node with rust_check + >256 KB object_storage E6 truncation, SQLite/PG migration parity, and E5 tamper block."""
    rust_rel = "code/rust/src/checks/checks_g03/src/eng_control.rs"
    rust_loc = _write_rust_witness_with_receipt(
        isolated_workspace,
        rel_path=rust_rel,
        target_name="control_lyapunov_step",
        test_name="test_discrete_lyapunov_bound",
        receipt_rel="dag/v2/receipts/rust_eng_01.json",
    )
    disk_rel = "dag/v2/evidence/eng_01_note.md"
    disk_bytes = b"# Discrete Control Lyapunov Witness\n\nSampling interval witness.\n"
    (isolated_workspace / disk_rel).parent.mkdir(parents=True, exist_ok=True)
    (isolated_workspace / disk_rel).write_bytes(disk_bytes)
    disk_loc = {
        "kind": "local_disk",
        "role": "doc_refs",
        "path": disk_rel,
        "line_start": 1,
        "line_end": 3,
        "content_sha256": compute_sha256_bytes(disk_bytes),
        "symbol": "DER-ENG-01",
    }

    raw_log = make_oversized_payload()
    blob_key = "storage/blobs/eng_control_sim.log"
    blob_file = isolated_workspace / blob_key
    blob_file.parent.mkdir(parents=True, exist_ok=True)
    blob_file.write_bytes(raw_log)
    blob_rec = build_blob_record(blob_key, raw_log, content_type="text/plain")
    validate_blob_truncation_envelope(blob_rec, raw_bytes=raw_log).raise_if_failed("T4-S2 E6 blob envelope")
    assert blob_rec["body_omitted"] is True
    assert blob_rec["is_truncated"] is True
    assert len(blob_rec["head_excerpt"].encode("utf-8")) <= BLOB_HEAD_EXCERPT_BYTES

    obj_loc = {
        "kind": "object_storage",
        "role": "cas_bundle",
        "provider": "vercel_blob",
        "bucket": "omega-codex-private",
        "storage_key": blob_key,
        "content_sha256": blob_rec["content_sha256"],
        "byte_size": len(raw_log),
    }

    eid = make_edge_id("OWE-ENG-01", "supplies_terms", "DER-ENG-01")
    owe_stmt = "Host supplies discrete control sampling terms S0_eng_dt."
    der_stmt = "Discrete Lyapunov feedback bound holds under S0_eng_dt."
    owe_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-ENG-01",
        "code": "O0.E1",
        "title": "Discrete Sampling Host Terms",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_eng_dt"],
        "defines_terms": ["S0_eng_dt"],
        "subjects": [{"system": "IEEE", "code": "Control_Systems", "key": "control-systems-engineering"}],
        "outgoing_edge_ids": [eid],
        "incoming_edge_ids": [],
        "artifacts": [rust_loc],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(owe_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    der_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-ENG-01",
        "code": "D2.E1",
        "title": "Control Systems Discretization Bound",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "RUST_VERIFIED",
        "layer": "2_DOMAIN_DERIVATIONS",
        "holds_on": ["S0_eng_dt"],
        "defines_terms": [],
        "subjects": [{"system": "IEEE", "code": "Control_Systems", "key": "control-systems-engineering"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": [rust_loc, obj_loc, disk_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(der_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-ENG-01",
        "title": "Engineering Discretization Evidence",
        "rule_ids": ["RULE_TERMS_SUPPLY_001"],
        "terms_applied": ["S0_eng_dt"],
        "rationale": "Transfers sampling step terms with Rust check and CAS simulation log.",
        "countermodels_and_excluded_scope": ["Fails if sampling step violates Nyquist bound."],
        "witness_locators": [rust_loc, obj_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-ENG-01",
        "to_id": "DER-ENG-01",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_eng_dt"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Transfers S0_eng_dt to DER-ENG-01.",
    }
    graph = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "snapshot_revision": "rev-0001",
        "nodes": [owe_node, der_node],
        "edges": [edge],
    }

    validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
        "T4-S2 engineering graph"
    )
    v2_root = _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        nodes=[owe_node, der_node],
        edges=[edge],
        terms_catalog={"S0_eng_dt": "OWE-ENG-01"},
        title="T4-S2 Engineering Store",
        lean_modules=0,
        lean_theorems=0,
    )

    pass_res = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("T4-S2 dag_v2_gate initial PASS")
    assert pass_res.json()["status"] == "PASS"

    # Persist into SQLite FTS5 + blobs and verify CAS SHA-256 parity and Postgres migration schema contracts.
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
    blob_row = sqlite_dag_db.execute(
        "SELECT content_sha256, byte_size, body_omitted, is_truncated, head_excerpt FROM blobs WHERE storage_key = ?",
        (blob_key,),
    ).fetchone()
    loc_row = sqlite_dag_db.execute(
        "SELECT payload_json FROM artifact_locators WHERE owner_id = 'DER-ENG-01' AND kind = 'object_storage'"
    ).fetchone()
    assert blob_row is not None and loc_row is not None
    assert blob_row["content_sha256"] == json.loads(loc_row["payload_json"])["content_sha256"]
    assert blob_row["byte_size"] == len(raw_log)
    assert blob_row["body_omitted"] == 1 and blob_row["is_truncated"] == 1

    reader_sql = sorted((repo_root / "apps" / "codex_reader" / "sql" / "migrations").glob("*.sql"))
    omega_sql = repo_root / "apps" / "codex_search" / "atlas" / "supabase_research_memory_schema.sql"
    sql_report = inspect_sql_migrations([*reader_sql, omega_sql])
    assert sql_report["has_edge_transitions"] is True
    assert sql_report["has_edge_terms_docs"] is True
    assert sql_report["has_snapshot_seq"] is True
    combined_sql = "\n".join(p.read_text(encoding="utf-8") for p in [*reader_sql, omega_sql]).lower()
    assert "artifact_locators" in combined_sql and "is_truncated" in combined_sql and "head_excerpt" in combined_sql

    # E5 witness mutation on disk -> fail-closed BLOCKED in both Python validator and Rust dag_v2_gate.
    (isolated_workspace / disk_rel).write_bytes(b"TAMPERED-ENGINEERING-WITNESS-E5\n")
    (isolated_workspace / rust_rel).write_bytes(b"#[test]\nfn tampered() { assert_eq!(1, 2); }\n")
    tamper_py = validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True)
    assert "LOCATOR_HASH_MISMATCH" in tamper_py.codes()

    blocked_res = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert blocked_res.returncode == 1
    blocked_receipt = blocked_res.json()
    assert blocked_receipt["status"] == "BLOCKED"
    checks = {c["id"]: c for c in blocked_receipt["checks"]}
    assert (not checks["LOCATOR_HASH_VALID"]["passed"]) or (not checks["RUST_RECEIPT_VALID"]["passed"])


def test_t4_s3_medicine_protocol_bridge_vs_deductive_boundary(
    isolated_workspace: Path,
    repo_root: Path,
    sqlite_dag_db: sqlite3.Connection,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """T4-S3: MeSH clinical-epidemiology motivates_bridge (is_deductive=False, E4) vs deductive derivation + E7 205-decoy hybrid search."""
    lean_loc = _write_lean_witness_with_receipt(
        isolated_workspace,
        rel_path="lean4/Medicine/SurvivalHazard.lean",
        module_name="Medicine.SurvivalHazard",
        theorem_name="kaplan_meier_monotone",
        receipt_rel="dag/v2/receipts/lean_med_01.json",
    )
    rust_loc = _write_rust_witness_with_receipt(
        isolated_workspace,
        rel_path="code/rust/src/checks/checks_g03/src/med_stats.rs",
        target_name="biostat_survival_bound",
        test_name="test_survival_estimator_monotone",
        receipt_rel="dag/v2/receipts/rust_med_01.json",
    )

    obs_stmt = "Clinical cohort observation motivates censored survival protocol."
    host_stmt = "Host carries finite cohort censoring terms S0_med_cohort."
    stat_stmt = "Clinical survival bound derived from S0_med_cohort under finite censoring."

    eid_bridge = make_edge_id("OWE-MED-OBS", "motivates_bridge", "OWE-MED-HOST")
    eid_deductive = make_edge_id("OWE-MED-HOST", "supplies_terms", "DER-MED-STAT")
    mesh_subject = [{"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"}]

    obs_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-MED-OBS",
        "code": "I7.M1",
        "title": "Observational Cohort Hypothesis",
        "statement": obs_stmt,
        "statement_sha256": compute_sha256_text(obs_stmt),
        "bucket": "IMAGINED",
        "status_detail": "PLANNED_STAGE",
        "layer": "7_IMAGINED_EXTENSIONS",
        "holds_on": ["T_obs_protocol"],
        "defines_terms": ["T_obs_protocol"],
        "subjects": mesh_subject,
        "outgoing_edge_ids": [eid_bridge],
        "incoming_edge_ids": [],
        "artifacts": [],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(obs_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    host_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-MED-HOST",
        "code": "O0.M1",
        "title": "Clinical Biostatistics Host Terms",
        "statement": host_stmt,
        "statement_sha256": compute_sha256_text(host_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_med_cohort"],
        "defines_terms": ["S0_med_cohort"],
        "subjects": mesh_subject,
        "outgoing_edge_ids": [eid_deductive],
        "incoming_edge_ids": [eid_bridge],
        "artifacts": [rust_loc],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(host_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    stat_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-MED-STAT",
        "code": "D2.M1",
        "title": "Clinical Survival Estimator Bound",
        "statement": stat_stmt,
        "statement_sha256": compute_sha256_text(stat_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "2_DOMAIN_DERIVATIONS",
        "holds_on": ["S0_med_cohort"],
        "defines_terms": [],
        "subjects": mesh_subject,
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid_deductive],
        "artifacts": [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(stat_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-MED-01",
        "title": "Clinical Biostatistics Terms Supply",
        "rule_ids": ["RULE_TERMS_SUPPLY_001"],
        "terms_applied": ["S0_med_cohort"],
        "rationale": "Transfers finite censoring terms to survival bound.",
        "countermodels_and_excluded_scope": ["Fails under informative unmodeled dropout."],
        "witness_locators": [lean_loc, rust_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)

    bridge_edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid_bridge,
        "from_id": "OWE-MED-OBS",
        "to_id": "OWE-MED-HOST",
        "kind": "motivates_bridge",
        "is_deductive": False,
        "terms_applied": [],
        "edge_terms_docs": [],
        "gate_status": "APPROVED",
        "note": "Non-deductive protocol motivation bridge.",
    }
    deductive_edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid_deductive,
        "from_id": "OWE-MED-HOST",
        "to_id": "DER-MED-STAT",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_med_cohort"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Deductive supply of cohort censoring terms.",
    }

    graph = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "snapshot_revision": "rev-0002",
        "nodes": [obs_node, host_node, stat_node],
        "edges": [bridge_edge, deductive_edge],
    }
    validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
        "T4-S3 valid medicine bridge+deductive graph"
    )
    v2_root = _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        nodes=[obs_node, host_node, stat_node],
        edges=[bridge_edge, deductive_edge],
        terms_catalog={"S0_med_cohort": "OWE-MED-HOST", "T_obs_protocol": "OWE-MED-OBS"},
        title="T4-S3 Medicine Protocol Store",
        snapshot_seq=2,
        snapshot_revision="rev-0002",
    )

    gate_ok = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("T4-S3 dag_v2_gate PASS")
    assert gate_ok.json()["status"] == "PASS"

    # E4 negative control: conflating motivates_bridge as is_deductive=True must fail closed.
    bad_graph = copy.deepcopy(graph)
    bad_graph["edges"][0]["is_deductive"] = True
    assert "NON_DEDUCTIVE_CONFLATION" in validate_graph_invariants(bad_graph).codes()

    bridge_path = v2_root / f"edges/{_shard_prefix(eid_bridge)}/{_fs_stem(eid_bridge)}.json"
    orig_bridge_text = bridge_path.read_text(encoding="utf-8")
    bridge_path.write_text(json.dumps(bad_graph["edges"][0], indent=2) + "\n", encoding="utf-8")
    bad_gate = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert bad_gate.returncode == 1
    assert bad_gate.json()["status"] == "BLOCKED"
    bridge_path.write_text(orig_bridge_text, encoding="utf-8")

    # E7: Seed 205 MSC2020 decoys across rev-0001 and rev-0002; pre-LIMIT MeSH filter must return DER-MED-STAT.
    decoys = []
    for i in range(205):
        stmt = f"Clinical clinical clinical MSC2020 decoy theorem {i}."
        decoys.append({
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "id": f"MSC-DEC-{i:03d}",
            "code": f"M.{i:03d}",
            "title": f"Clinical MSC Decoy {i}",
            "statement": stmt,
            "statement_sha256": compute_sha256_text(stmt),
            "bucket": "DERIVED",
            "status_detail": "LEAN4_VERIFIED",
            "layer": "1_CORE",
            "holds_on": ["S0_med_cohort"],
            "defines_terms": [],
            "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
            "outgoing_edge_ids": [],
            "incoming_edge_ids": [],
            "artifacts": [],
            "revision": 1,
            "gate_status": "APPROVED",
        })

    upsert_dag_v2_sqlite(sqlite_dag_db, {"nodes": decoys[:10], "edges": []}, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)
    upsert_dag_v2_sqlite(
        sqlite_dag_db,
        {"nodes": decoys + [obs_node, host_node, stat_node], "edges": [bridge_edge, deductive_edge]},
        snapshot_revision="rev-0002",
        snapshot_seq=2,
        is_published=True,
    )
    fts_hits = query_sqlite_fts_filtered(sqlite_dag_db, "clinical", subject_code="D004813", limit=5)
    fts_ids = [h["claim_id"] for h in fts_hits]
    assert set(fts_ids) == {"DER-MED-STAT", "OWE-MED-OBS", "OWE-MED-HOST"}
    assert not any(cid.startswith("MSC-DEC-") for cid in fts_ids)
    assert all(h["snapshot_revision"] == "rev-0002" for h in fts_hits)

    for decoy in decoys:
        did = decoy["id"]
        _write_json(v2_root / f"nodes/{_shard_prefix(did)}/{_fs_stem(did)}.json", decoy)

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, scratch_dir=tmp_path) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_routes_available(client)
            resp = _post_or_assert(
                client.search_hybrid,
                {"query": "clinical", "subject": "D004813", "limit": 5},
            )
            data = CodexApiClient.require_json(resp, expected_status=200)
            validate_hybrid_search_result(data, expected_subject="D004813").raise_if_failed("T4-S3 E7 hybrid search")
            assert any(hit["claim_id"] == "DER-MED-STAT" for hit in data["hits"])


def test_t4_s4_theology_and_philosophy_terms_preservation_and_e9_invalidation(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """T4-S4: ATLA + PhilPapers:epistemology explicit holds_on terms (E1), statement edit E9 invalidation -> NEEDS_RE_REVIEW & GET /api/v2/gaps."""
    lean_loc = _write_lean_witness_with_receipt(
        isolated_workspace,
        rel_path="lean4/Philosophy/EpistemicTerms.lean",
        module_name="Philosophy.EpistemicTerms",
        theorem_name="epistemic_terms_preserved",
        receipt_rel="dag/v2/receipts/lean_phil_01.json",
    )
    rust_loc = _write_rust_witness_with_receipt(
        isolated_workspace,
        rel_path="code/rust/src/checks/checks_g03/src/theo_terms.rs",
        target_name="epistemic_terms_check",
        test_name="test_atla_philpapers_terms_preserved",
        receipt_rel="dag/v2/receipts/rust_theo_01.json",
    )

    eid = make_edge_id("OWE-PHIL-01", "supplies_terms", "DER-THEO-01")
    phil_stmt = "Epistemic warrant holds only on declared shared terms S0_epistemic_terms."
    theo_stmt = "Systematic theological coherence preserves S0_epistemic_terms without outside viewer."
    phil_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-PHIL-01",
        "code": "O0.P2",
        "title": "Epistemology Shared Terms Host",
        "statement": phil_stmt,
        "statement_sha256": compute_sha256_text(phil_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_epistemic_terms"],
        "defines_terms": ["S0_epistemic_terms"],
        "subjects": [{"system": "PhilPapers", "code": "epistemology", "key": "epistemology"}],
        "outgoing_edge_ids": [eid],
        "incoming_edge_ids": [],
        "artifacts": [rust_loc],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(phil_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    theo_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-THEO-01",
        "code": "D5.T1",
        "title": "Systematic Theology Terms Preservation",
        "statement": theo_stmt,
        "statement_sha256": compute_sha256_text(theo_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "5_INTERNAL_METATHEORY",
        "holds_on": ["S0_epistemic_terms"],
        "defines_terms": [],
        "subjects": [
            {"system": "ATLA", "code": "ATLA:Systematic_Theology", "key": "systematic-theology"},
            {"system": "PhilPapers", "code": "epistemology", "key": "epistemology"},
        ],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(theo_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-PHIL-THEO-01",
        "title": "Epistemic-to-Theology Terms Preservation",
        "rule_ids": ["RULE_TERMS_SUPPLY_001"],
        "terms_applied": ["S0_epistemic_terms"],
        "rationale": "Preserves shared S0_epistemic_terms across PhilPapers and ATLA boundaries.",
        "countermodels_and_excluded_scope": ["Fails when parties diverge on S0_epistemic_terms."],
        "witness_locators": [lean_loc, rust_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-PHIL-01",
        "to_id": "DER-THEO-01",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_epistemic_terms"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Supplies S0_epistemic_terms from PhilPapers to ATLA node.",
    }
    graph = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "snapshot_revision": "rev-0001",
        "nodes": [phil_node, theo_node],
        "edges": [edge],
    }
    validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
        "T4-S4 valid ATLA+PhilPapers graph"
    )
    v2_root = _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        nodes=[phil_node, theo_node],
        edges=[edge],
        terms_catalog={"S0_epistemic_terms": "OWE-PHIL-01"},
        title="T4-S4 Epistemic and Theology Store",
    )

    # E1 negative check: empty edge_terms_docs fails closed.
    bad_e1 = copy.deepcopy(graph)
    bad_e1["edges"][0]["edge_terms_docs"] = []
    bad_e1["edges"][0]["gate_status"] = "BLOCKED"
    assert "EMPTY_EDGE_TERMS_DOCS" in validate_graph_invariants(bad_e1).codes()

    run_python_module(
        "anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue",
        ("check", "--v2-root", str(v2_root), "--repo-root", str(isolated_workspace)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("T4-S4 initial taxonomy catalogue check")
    gate_pass = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("T4-S4 initial dag_v2_gate PASS")
    assert gate_pass.json()["status"] == "PASS"

    # E9: Edit DER-THEO-01 statement without updating statement_sha256 or taxonomy_review -> NEEDS_RE_REVIEW & stale gaps.
    theo_path = v2_root / f"nodes/{_shard_prefix('DER-THEO-01')}/{_fs_stem('DER-THEO-01')}.json"
    edited_theo = copy.deepcopy(theo_node)
    edited_theo["statement"] = "Edited theology statement without refreshed SHA or human review."
    edited_theo["gate_status"] = "NEEDS_RE_REVIEW"
    _write_json(theo_path, edited_theo)

    py_e9 = validate_dag_node_v2(edited_theo, check_statement_hash=True)
    assert "STALE_STATEMENT_SHA256" in py_e9.codes()
    assert "UNREVIEWED_DERIVED_NODE" in py_e9.codes()

    cat_fail = run_python_module(
        "anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue",
        ("check", "--v2-root", str(v2_root), "--repo-root", str(isolated_workspace)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    )
    assert cat_fail.returncode != 0

    gate_fail = run_dag_v2_gate(
        v2_root,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert gate_fail.returncode == 1
    assert gate_fail.json()["status"] in {"BLOCKED", "QUARANTINED"}
    checks = {c["id"]: c for c in gate_fail.json()["checks"]}
    assert checks["TAXONOMY_REVIEW_CURRENT"]["passed"] is False or checks["SCHEMA_VALID"]["passed"] is False

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, scratch_dir=tmp_path) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_routes_available(client)
            gaps_resp = client.get_gaps()
            report = CodexApiClient.require_json(gaps_resp, expected_status=200)
            validate_gap_report(report).raise_if_failed("T4-S4 E9 GapReport")
            assert any(
                item["target_id"] == "DER-THEO-01" and item["gap_kind"] == "STALE_STATEMENT_SHA"
                for item in report["gaps"]
            ), f"Expected STALE_STATEMENT_SHA gap for DER-THEO-01, got {report['gaps']}"


def test_t4_s5_external_zenodo_arxiv_ingestion_decomposition_and_promotion(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """T4-S5: External arXiv/Zenodo ingestion into SHA-256 CAS with deduplication, OWED/QUARANTINED staging, missing-receipt block, and F3 pass under human-promotion-firewall."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        nodes=graph["nodes"],
        edges=graph["edges"],
        terms_catalog={"S0_lean_core_host": "OWE-01", "S4_retention_state_bit": "OWE-01"},
        title="T4-S5 External Ingestion Host Store",
    )

    arxiv_src = make_synthetic_arxiv_source()
    arxiv_file = tmp_path / "arxiv_2611_00421.tex"
    arxiv_file.write_bytes(arxiv_src["raw_bytes"])

    first_res = run_ingest_cli(
        str(arxiv_file),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(first_res, "ingest-source")
    first_prop = first_res.require_ok("T4-S5 first ingest-source").json()
    validate_ingestion_proposal(first_prop).raise_if_failed("T4-S5 first IngestionProposal")
    assert first_prop["authority_effect"] == "None"
    assert first_prop["triage_status"] == "QUARANTINED_UNVERIFIED"
    assert first_prop["source_sha256"] == arxiv_src["content_sha256"]
    assert all(
        n["bucket"] == "OWED" and n["gate_status"] == "QUARANTINED_UNVERIFIED"
        for n in first_prop["new_nodes"]
    )

    cas_files_1 = [p for p in (isolated_workspace / "storage").rglob("*") if p.is_file()]
    assert any(compute_sha256_bytes(p.read_bytes()) == arxiv_src["content_sha256"] for p in cas_files_1)

    # Duplicate submission reuses existing CAS object without duplication.
    dup_res = run_ingest_cli(
        str(arxiv_file),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("T4-S5 duplicate ingest-source")
    dup_prop = dup_res.json()
    validate_ingestion_proposal(dup_prop).raise_if_failed("T4-S5 duplicate IngestionProposal")
    cas_files_2 = [p for p in (isolated_workspace / "storage").rglob("*") if p.is_file()]
    assert len(cas_files_2) == len(cas_files_1)
    assert dup_prop.get("deduplicated") is True or dup_prop.get("triage_reused") is True

    # Zenodo external_uri ingestion also stages quarantined.
    zenodo_src = make_synthetic_zenodo_source()
    zenodo_file = tmp_path / "zenodo_1234567.md"
    zenodo_file.write_bytes(zenodo_src["raw_bytes"])
    zen_res = run_ingest_cli(
        str(zenodo_file),
        "DER-52",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("T4-S5 zenodo ingest-source")
    zen_prop = zen_res.json()
    validate_ingestion_proposal(zen_prop).raise_if_failed("T4-S5 zenodo IngestionProposal")
    assert zen_prop["authority_effect"] == "None"

    # Attempt promotion before receipts -> BLOCKED by F3 gate.
    unverified_prop_path = isolated_workspace / "dag/v2/proposals/t4_s5_unverified.json"
    _write_json(
        unverified_prop_path,
        {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "proposal_id": "PROP-T4S5-UNVERIFIED",
            "snapshot_revision": 1,
            "actor_ref": "agent:t4-s5",
            "target_kind": "subgraph",
            "gate_status": "PENDING",
            "nodes": first_prop["new_nodes"],
            "edges": first_prop["new_edges"],
            "terms_docs": [],
        },
    )
    blocked_gate = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=(
            "--repo-root",
            str(isolated_workspace),
            "--proposal",
            str(unverified_prop_path),
            "--mode",
            "strict",
            "--json",
        ),
    )
    assert blocked_gate.returncode == 1
    assert blocked_gate.json()["status"] in {"BLOCKED", "QUARANTINED"}

    # Supply valid Lean 4.33.0 + Rust /2 receipts + approved EdgeTermsDoc -> F3 gate PASS without auto-PROMOTED.
    lean_loc = _write_lean_witness_with_receipt(
        isolated_workspace,
        rel_path="lean4/Ingest/ArxivRetention.lean",
        module_name="Ingest.ArxivRetention",
        theorem_name="arxiv_retention_sound",
        receipt_rel="dag/v2/receipts/lean_ingest_s5.json",
    )
    rust_loc = _write_rust_witness_with_receipt(
        isolated_workspace,
        rel_path="code/rust/src/checks/checks_g03/src/ingest_s5.rs",
        target_name="arxiv_retention_check",
        test_name="test_arxiv_retention_sound",
        receipt_rel="dag/v2/receipts/rust_ingest_s5.json",
    )
    new_nid = "DER-INGEST-S5"
    new_eid = make_edge_id("OWE-01", "supplies_terms", new_nid)
    new_stmt = "Finite operational retention bound ingested from arXiv:2611.00421 and verified on host."
    owe01 = copy.deepcopy(graph["nodes"][0])
    owe01["outgoing_edge_ids"].append(new_eid)
    promoted_cand = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": new_nid,
        "code": "D4.S5",
        "title": "Ingested Retention Bound",
        "statement": new_stmt,
        "statement_sha256": compute_sha256_text(new_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "4_LOCAL_GLOBAL_AND_L1_GEOMETRY",
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [new_eid],
        "artifacts": [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(new_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-T4S5-01",
        "title": "Ingested Bound Terms Evidence",
        "rule_ids": ["RULE_TERMS_SUPPLY_001"],
        "terms_applied": ["S0_lean_core_host"],
        "rationale": "Transfers S0_lean_core_host to verified arXiv decomposition node.",
        "countermodels_and_excluded_scope": ["Outside finite retention closure."],
        "witness_locators": [lean_loc, rust_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    new_edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": new_eid,
        "from_id": "OWE-01",
        "to_id": new_nid,
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_lean_core_host"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Verified edge from OWE-01 to ingested node.",
    }
    verified_prop = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "proposal_id": "PROP-T4S5-VERIFIED",
        "snapshot_revision": 1,
        "actor_ref": "agent:t4-s5",
        "target_kind": "subgraph",
        "gate_status": "PENDING",
        "nodes": [owe01, promoted_cand],
        "edges": [new_edge],
        "terms_docs": [],
    }
    verified_prop_path = isolated_workspace / "dag/v2/proposals/PROP-T4S5-VERIFIED.json"
    _write_json(verified_prop_path, verified_prop)

    pass_gate = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=(
            "--repo-root",
            str(isolated_workspace),
            "--proposal",
            str(verified_prop_path),
            "--mode",
            "strict",
            "--json",
        ),
    ).require_ok("T4-S5 dag_v2_gate pass after supplying receipts")
    pass_receipt = pass_gate.json()
    assert pass_receipt["status"] == "PASS"
    assert not list(_receipt_schema_validator(repo_root).iter_errors(pass_receipt))

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, scratch_dir=tmp_path) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_routes_available(client)
            verify_resp = _post_or_assert(client.verify_proposal, "PROP-T4S5-VERIFIED")
            verify_data = CodexApiClient.require_json(verify_resp, expected_status=200)
            assert verify_data.get("authority_effect") == "None"
            assert verify_data.get("promotion_status") != "PROMOTED"
            promoted_shard = isolated_workspace / f"dag/v2/nodes/{_shard_prefix(new_nid)}/{_fs_stem(new_nid)}.json"
            assert not promoted_shard.exists()


def test_t4_s6_distributed_paper_compilation_across_9_locators_and_owed_refusal(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """T4-S6: Distributed Paper-from-DAG compilation across all 9 ArtifactLocator kinds; OWED dependency blocks ESTABLISHED unless allow_conditional=True."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _write_lean_witness_with_receipt(
        isolated_workspace,
        rel_path="lean/OmegaCodex/RetentionState.lean",
        module_name="OmegaCodex.RetentionState",
        theorem_name="retention_bit_sound",
        receipt_rel="dag/v2/receipts/lean_der52.json",
    )
    _write_rust_witness_with_receipt(
        isolated_workspace,
        rel_path="code/rust/src/checks/checks_g03/src/retention.rs",
        target_name="validate_derivation_dag",
        test_name="test_retention_state_bit",
        receipt_rel="dag/v2/receipts/rust_der52.json",
    )
    der52_locators = make_all_9_locators(isolated_workspace)
    assert {loc["kind"] for loc in der52_locators} == set(LOCATOR_KINDS)
    graph["nodes"][1]["artifacts"] = der52_locators

    validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
        "T4-S6 9-locator graph"
    )
    _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        nodes=graph["nodes"],
        edges=graph["edges"],
        terms_catalog={"S0_lean_core_host": "OWE-01", "S4_retention_state_bit": "OWE-01"},
        title="T4-S6 9-Locator Compilation Store",
    )

    out_ok = tmp_path / "t4_s6_ok"
    ok_res = run_paper_compiler_cli(
        ["OWE-01", "DER-52", "DER-102"],
        out_ok,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(ok_res, "compile-from-dag")
    ok_res.require_ok("T4-S6 compile-from-dag 9 locators")

    output = _load_compile_output(ok_res.stdout, out_ok)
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
        assert token in refs_md, f"Missing federated locator provenance token {token!r} in references_md"

    cards_by_id = {c.get("claim_id"): c for c in output["claim_cards"]}
    assert cards_by_id["DER-52"]["claim_strength"] == "ESTABLISHED"
    assert cards_by_id["DER-52"]["has_owed_dependency"] is False

    gate52_res = run_python_module(
        "apps.codex_papers.controllers.cli",
        ("republication-gate", "--paper-path", str(out_ok)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("T4-S6 52-point republication-gate")
    assert gate52_res.json().get("passed") is True or gate52_res.json().get("status") == "PASS"

    # Add unresolved OWED obligation OWE-99 -> DER-200; strict compile must block ESTABLISHED.
    owe_99_stmt = "Open boundary proof obligation awaiting mechanization."
    der_200_stmt = "Conditional claim assuming unresolved OWE-99."
    eid_99 = make_edge_id("OWE-99", "derives", "DER-200")
    owe_99 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-99",
        "code": "O6.99",
        "title": "Unresolved Boundary Obligation",
        "statement": owe_99_stmt,
        "statement_sha256": compute_sha256_text(owe_99_stmt),
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "layer": "6_OWED_BRIDGES",
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": ["T_open_boundary"],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [eid_99],
        "incoming_edge_ids": [],
        "artifacts": [der52_locators[0]],
        "revision": 1,
        "gate_status": "OWED",
    }
    der_200 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-200",
        "code": "D6.200",
        "title": "Conditional Theorem on OWE-99",
        "statement": der_200_stmt,
        "statement_sha256": compute_sha256_text(der_200_stmt),
        "bucket": "DERIVED",
        "status_detail": "CONDITIONAL_ON_OWED",
        "layer": "5_INTERNAL_METATHEORY",
        "holds_on": ["S0_lean_core_host", "T_open_boundary"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid_99],
        "artifacts": [der52_locators[2]],
        "revision": 1,
        "gate_status": "OWED",
    }
    edge_99 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid_99,
        "from_id": "OWE-99",
        "to_id": "DER-200",
        "kind": "derives",
        "is_deductive": True,
        "terms_applied": ["T_open_boundary"],
        "edge_terms_docs": [
            make_edge_terms_doc("DOC-OWE99-DER200", ["T_open_boundary"], [der52_locators[0]])
        ],
        "gate_status": "APPROVED",
        "note": "Depends on open obligation OWE-99.",
    }
    graph["nodes"].extend([owe_99, der_200])
    graph["edges"].append(edge_99)
    _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        nodes=graph["nodes"],
        edges=graph["edges"],
        terms_catalog={
            "S0_lean_core_host": "OWE-01",
            "S4_retention_state_bit": "OWE-01",
            "T_open_boundary": "OWE-99",
        },
        title="T4-S6 Conditional OWED Store",
    )

    refused_res = run_paper_compiler_cli(
        ["OWE-99", "DER-200"],
        tmp_path / "t4_s6_refused",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(refused_res, "compile-from-dag")
    assert refused_res.returncode != 0

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, scratch_dir=tmp_path) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_routes_available(client)
            cond_resp = _post_or_assert(
                client.compile_paper,
                {
                    "dag_ids": ["OWE-99", "DER-200"],
                    "out_dir": str(tmp_path / "t4_s6_cond"),
                    "allow_conditional": True,
                },
            )
            assert cond_resp.status_code != 404
            cond_payload = CodexApiClient.require_json(cond_resp, expected_status=200)
            _assert_nonempty_6_sections(cond_payload)
            cond_cards = {c.get("claim_id"): c for c in cond_payload["claim_cards"]}
            assert cond_cards["DER-200"]["has_owed_dependency"] is True
            assert cond_cards["DER-200"]["claim_strength"] != "ESTABLISHED"


def test_t4_s7_algebrica_ui_explorer_edge_inspector_sse_chat_and_concurrency(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    ephemeral_http_server: Any,
    tmp_path: Path,
) -> None:
    """T4-S7: Algebrica UI explorer (3D sphere -> 2D R1-R7 -> prerequisiteChain -> Edge drawer -> Gap Finder), WebGL fallback & reduced-motion E8, SSE chat, and 409 concurrency E10."""
    from playwright.sync_api import sync_playwright

    graph = make_valid_dag_v2_graph(isolated_workspace)
    graph["snapshot_revision"] = "rev-0002"
    for node in graph["nodes"]:
        if node["id"] == "DER-52":
            node["revision"] = 2
    _materialize_sharded_store(
        isolated_workspace,
        repo_root,
        nodes=graph["nodes"],
        edges=graph["edges"],
        terms_catalog={"S0_lean_core_host": "OWE-01", "S4_retention_state_bit": "OWE-01"},
        title="T4-S7 Algebrica Explorer Store",
        snapshot_seq=2,
        snapshot_revision="rev-0002",
    )

    with _start_real_codex_server(isolated_workspace, repo_root, free_tcp_port, scratch_dir=tmp_path) as api_url:
        with CodexApiClient(api_url) as client:
            _require_v2_routes_available(client)

            # 1. Grounded SSE chat stream scoped to DER-52
            sse_events = _post_or_assert(
                client.stream_chat,
                {
                    "query": "Summarize DER-52 terms and verification status.",
                    "provider": "local_index",
                    "active_claim_id": "DER-52",
                },
                path="/api/v2/chat",
            )
            sse_kinds = [
                (ev.data.get("type") if isinstance(ev.data, dict) else ev.event)
                for ev in sse_events
            ]
            for expected_ev in ("THOUGHT", "META", "CITATION", "FINAL_RESPONSE", "SUGGESTION", "DONE"):
                assert expected_ev in sse_kinds, f"Missing SSE event {expected_ev!r}: {sse_kinds}"
            assert sse_kinds[-1] == "DONE"

            # 2. E10 concurrent lease contention + stale (claim_id, snapshot_revision) 409 Conflict
            def _claim_as(agent_id: str) -> int:
                with CodexApiClient(api_url) as worker_client:
                    r = _post_or_assert(
                        worker_client.claim_lease,
                        {"target_id": "IMG-01", "queue": "Q4", "agent_id": agent_id, "ttl_seconds": 300},
                    )
                    return r.status_code

            with ThreadPoolExecutor(max_workers=2) as pool:
                statuses = sorted(pool.map(_claim_as, ["llm-worker-a", "llm-worker-b"]))
            assert statuses in ([200, 409], [201, 409]), (
                f"Expected one lease success and one 409 Conflict, got {statuses}"
            )

            stale_prop = _post_or_assert(
                client.propose_node,
                {
                    "claim_id": "DER-52",
                    "id": "DER-52",
                    "snapshot_revision": "rev-0001",
                    "expected_revision": 1,
                    "title": "Concurrent Stale Update",
                    "statement": "Concurrent edit referencing stale rev-0001.",
                    "holds_on": ["S0_lean_core_host"],
                },
            )
            assert stale_prop.status_code == 409, (
                f"Expected HTTP 409 Conflict for stale (claim_id, snapshot_revision), got {stale_prop.status_code}: {stale_prop.text[:300]}"
            )

        # 3. Algebrica-inspired UI Explorer, Edge Inspector, Gap Finder & E8 fallbacks in Playwright
        web_dir = repo_root / "apps" / "codex_reader" / "web"
        probe_web_static(web_dir, require_dist=True)
        ui_url = ephemeral_http_server(_make_dist_spa_handler(web_dir / "dist", api_url))
        launch_kwargs = resolve_playwright_chromium()

        console_errors: list[str] = []
        page_errors: list[str] = []
        with sync_playwright() as pw:
            browser = pw.chromium.launch(headless=True, **launch_kwargs)
            try:
                page = browser.new_page()
                page.on(
                    "console",
                    lambda m: console_errors.append(m.text) if m.type == "error" else None,
                )
                page.on("pageerror", lambda e: page_errors.append(str(e)))

                page.goto(f"{ui_url}/explore", wait_until="networkidle")
                auth_gate_login(page)
                page.wait_for_load_state("networkidle")
                assert page.locator("canvas").count() >= 1, "Expected 3D sphere <canvas> on /explore"

                switch_2d = page.get_by_role("button", name="2D")
                assert switch_2d.count() >= 1, "Missing 2D DAG view mode toggle button"
                switch_2d.first.click()
                page.wait_for_timeout(250)
                explore_text = page.locator("body").inner_text()
                assert any(rung in explore_text for rung in ("R1", "R4", "R7"))

                der_btn = page.locator("[data-node-id='DER-52'], button:has-text('DER-52')").first
                der_btn.click()
                page.wait_for_timeout(250)
                assert page.locator("ol[aria-label*='prerequisite'], ol[data-testid='prerequisite-chain']").count() >= 1
                detail_text = page.locator("body").inner_text()
                assert "Requires" in detail_text and "Enables" in detail_text

                edge_id = "EDGE::OWE-01::supplies_terms::DER-52"
                edge_el = page.locator(f"[data-edge-id='{edge_id}'], button:has-text('{edge_id}')")
                if edge_el.count() >= 1:
                    edge_el.first.click()
                else:
                    page.goto(f"{ui_url}/explore?edge={edge_id}", wait_until="networkidle")
                page.wait_for_timeout(250)
                assert "DOC-OWE01-DER52-01" in page.locator("body").inner_text()

                page.goto(f"{ui_url}/gaps", wait_until="networkidle")
                assert "IMG-01" in page.locator("body").inner_text()

                # E8 reduced-motion check
                rm_ctx = browser.new_context(reduced_motion="reduce")
                rm_page = rm_ctx.new_page()
                rm_page.on("pageerror", lambda e: page_errors.append(str(e)))
                rm_page.goto(f"{ui_url}/explore", wait_until="networkidle")
                auth_gate_login(rm_page)
                rm_page.wait_for_load_state("networkidle")
                runtime_reduced = bool(
                    rm_page.evaluate(
                        """
                        () => {
                          const el = document.querySelector('[data-reduced-motion], [data-auto-rotate]');
                          const attrReduced = (
                            el?.getAttribute('data-reduced-motion') === 'true'
                            || document.documentElement.getAttribute('data-reduced-motion') === 'true'
                          );
                          const attrAutoRotateOff = el?.getAttribute('data-auto-rotate') === 'false';
                          const appState = window.__DAG_EXPLORER_STATE__;
                          const stateDisabled = Boolean(
                            appState && (appState.reducedMotion === true || appState.autoRotate === false)
                          );
                          return attrReduced || attrAutoRotateOff || stateDisabled;
                        }
                        """
                    )
                )
                assert runtime_reduced is True
                graph_el = rm_page.locator("canvas, svg").first
                graph_el.wait_for(state="visible", timeout=10000)
                rm_page.wait_for_timeout(250)
                snap1 = graph_el.screenshot()
                rm_page.wait_for_timeout(400)
                snap2 = graph_el.screenshot()
                assert snap1 == snap2
                rm_ctx.close()
            finally:
                browser.close()

        assert console_errors == []
        assert page_errors == []

        # E8 WebGL-disabled 2D fallback
        fallback_res = probe_playwright_page(
            f"{ui_url}/explore",
            webgl_enabled=False,
            auto_login=True,
        )
        assert fallback_res.webgl_available is False
        assert fallback_res.page_errors == ()
        assert fallback_res.svg_count >= 1 or fallback_res.canvas_count >= 1
