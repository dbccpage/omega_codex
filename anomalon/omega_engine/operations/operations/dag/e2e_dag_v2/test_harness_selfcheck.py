"""Non-vacuous self-tests for E2E-M1 harness isolation, contracts, fixtures, and probes."""

from __future__ import annotations

import copy
from http.server import BaseHTTPRequestHandler
import json
import os
from pathlib import Path
import select
import socket

import pytest

import fixtures
from fixtures import (
    make_all_9_locators,
    make_oversized_payload,
    make_synthetic_lean_module,
    make_taxonomy_manifest,
    make_valid_dag_v2_graph,
    make_valid_gap_report,
    make_valid_gate_receipt,
    make_valid_hybrid_search_result,
    make_valid_ingestion_proposal,
    make_valid_paper_compile_output,
    poison_e1_empty_edge_docs,
    poison_e1_pending_edge_doc_on_derived,
    poison_e2_asymmetric_edge_link,
    poison_e3_deductive_cycle,
    poison_e4_motivates_bridge_marked_deductive,
    poison_e5_missing_or_stale_locator,
    poison_e9_stale_statement_sha,
    poison_gate_receipt_classical_choice,
    poison_gate_receipt_missing_check,
    poison_gate_receipt_sorry,
    poison_gate_receipt_with_failed_check,
)
import harness
from harness import (
    CodexApiClient,
    build_blob_record,
    compute_sha256_text,
    inspect_sql_migrations,
    is_strict_int,
    probe_playwright_page,
    probe_spa_http,
    probe_web_static,
    query_sqlite_fts_filtered,
    require_pg_dsn,
    resolve_playwright_chromium,
    run_cargo_bin,
    run_python_module,
    upsert_dag_v2_sqlite,
    validate_blob_truncation_envelope,
    validate_dag_node_v2,
    validate_edge_terms_doc,
    validate_edge_transition_v2,
    validate_gap_report,
    validate_gate_receipt,
    validate_graph_invariants,
    validate_hybrid_search_result,
    validate_ingestion_proposal,
    validate_locator,
    validate_paper_compile_output,
)

pytestmark = pytest.mark.harness_selfcheck


def test_import_and_shadow_isolation(e2e_root: Path, repo_root: Path) -> None:
    """Verify the moved operations tree stays a namespace package, and that the suite does not hack sys.path."""
    assert Path(harness.__file__).resolve().is_relative_to(e2e_root)
    assert Path(fixtures.__file__).resolve().is_relative_to(e2e_root)
    operations = repo_root / "anomalon" / "omega_engine" / "operations" / "operations"
    assert operations.is_dir()
    assert not (operations / "__init__.py").exists()
    assert not (e2e_root.parent / "__init__.py").exists()
    assert not (e2e_root / "__init__.py").exists()

    for py_file in e2e_root.rglob("*.py"):
        if py_file.name == "test_harness_selfcheck.py":
            continue
        txt = py_file.read_text(encoding="utf-8")
        assert "sys.path.insert" not in txt, f"Forbidden sys.path.insert in {py_file}"
        assert "sys.path.append" not in txt, f"Forbidden sys.path.append in {py_file}"


def test_valid_dag_v2_graph_and_9_locators_with_disk_hashes(isolated_workspace: Path) -> None:
    """Valid graph + all 9 ArtifactLocator kinds + materialized SHA-256 files pass."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    res = validate_graph_invariants(graph, base_dir=isolated_workspace, verify_files=True)
    res.raise_if_failed("valid DAG v2 graph")

    kinds = {loc["kind"] for loc in make_all_9_locators(isolated_workspace)}
    assert len(kinds) == 9


def test_valid_contract_objects_pass(isolated_workspace: Path) -> None:
    """GateReceipt, IngestionProposal, PaperCompileOutput, HybridSearchResult, GapReport pass."""
    validate_gate_receipt(make_valid_gate_receipt()).raise_if_failed("GateReceipt")
    validate_ingestion_proposal(make_valid_ingestion_proposal()).raise_if_failed("IngestionProposal")
    validate_paper_compile_output(make_valid_paper_compile_output()).raise_if_failed("PaperCompileOutput")
    validate_hybrid_search_result(
        make_valid_hybrid_search_result("68Q45"),
        expected_subject="68Q45",
    ).raise_if_failed("HybridSearchResult")
    validate_gap_report(make_valid_gap_report()).raise_if_failed("GapReport")

    manifest = make_taxonomy_manifest()
    assert {"MSC2020", "PhySH", "PhilPapers", "IEEE", "MeSH", "ATLA"} <= set(manifest["subject_systems"])
    assert "sorry" not in make_synthetic_lean_module(with_sorry=False)


@pytest.mark.parametrize(
    ("poison_id", "expected_code"),
    [
        ("e1_empty_docs", "EMPTY_EDGE_TERMS_DOCS"),
        ("e1_pending_doc", "UNAPPROVED_EDGE_TERMS_DOC"),
        ("e2_asymmetric", "ASYMMETRIC_EDGE_LINK"),
        ("e3_cycle", "CYCLE_IN_DEDUCTIVE_GRAPH"),
        ("e4_bridge_deductive", "NON_DEDUCTIVE_CONFLATION"),
        ("e5_missing_file", "LOCATOR_MISSING_FILE"),
        ("e5_hash_mismatch", "LOCATOR_HASH_MISMATCH"),
        ("e9_stale_sha", "STALE_STATEMENT_SHA256"),
    ],
    ids=[
        "e1_empty_docs",
        "e1_pending_doc",
        "e2_asymmetric",
        "e3_cycle",
        "e4_bridge_deductive",
        "e5_missing_file",
        "e5_hash_mismatch",
        "e9_stale_sha",
    ],
)
def test_graph_negative_controls_fail_closed(
    isolated_workspace: Path,
    poison_id: str,
    expected_code: str,
) -> None:
    """Poisoned E1-E5 and E9 DAG graphs must fail closed with exact violation codes."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    if poison_id == "e1_empty_docs":
        bad = poison_e1_empty_edge_docs(graph)
    elif poison_id == "e1_pending_doc":
        bad = poison_e1_pending_edge_doc_on_derived(graph)
    elif poison_id == "e2_asymmetric":
        bad = poison_e2_asymmetric_edge_link(graph)
    elif poison_id == "e3_cycle":
        bad = poison_e3_deductive_cycle(graph)
    elif poison_id == "e4_bridge_deductive":
        bad = poison_e4_motivates_bridge_marked_deductive(graph)
    elif poison_id == "e5_missing_file":
        bad = poison_e5_missing_or_stale_locator(graph, isolated_workspace, mode="missing")
    elif poison_id == "e5_hash_mismatch":
        bad = poison_e5_missing_or_stale_locator(graph, isolated_workspace, mode="hash_mismatch")
    elif poison_id == "e9_stale_sha":
        bad = poison_e9_stale_statement_sha(graph)
    else:
        raise AssertionError(f"Unexpected poison_id: {poison_id}")

    res = validate_graph_invariants(bad, base_dir=isolated_workspace, verify_files=True)
    assert not res.ok, f"Poisoned graph {poison_id} unexpectedly passed"
    assert expected_code in res.codes(), f"Expected {expected_code}, got {res.codes()}"


def test_strict_non_bool_int_and_locator_negative_controls() -> None:
    """Verify bool-as-int rejection, unknown locator kind, and invalid external_uri scheme."""
    assert is_strict_int(1) is True
    assert is_strict_int(True) is False
    assert is_strict_int(False) is False

    graph = make_valid_dag_v2_graph()
    bad_node = dict(graph["nodes"][0])
    bad_node["revision"] = True  # bool masquerading as int!
    res = validate_dag_node_v2(bad_node)
    assert not res.ok
    assert "INVALID_STRICT_INT" in res.codes() or "SCHEMA_INVALID" in res.codes()

    bad_kind = validate_locator({"kind": "imaginary_store", "role": "doc_refs"})
    assert not bad_kind.ok
    assert "UNKNOWN_LOCATOR_KIND" in bad_kind.codes()

    bad_scheme = validate_locator(
        {
            "kind": "external_uri",
            "role": "ref",
            "scheme": "ftp_untrusted",
            "uri": "ftp://example.com/1",
            "identifier": "1",
        }
    )
    assert not bad_scheme.ok
    assert "INVALID_EXTERNAL_SCHEME" in bad_scheme.codes()


@pytest.mark.parametrize(
    ("case_id", "expected_code"),
    [
        ("failed_check_on_pass", "INCONSISTENT_PASS_RECEIPT"),
        ("missing_check", "MISSING_GATE_CHECKS"),
        ("lean_classical_choice", "FORBIDDEN_LEAN_AXIOM"),
        ("lean_sorry", "LEAN_SORRY_FORBIDDEN"),
    ],
    ids=[
        "failed_check_on_pass",
        "missing_check",
        "lean_classical_choice",
        "lean_sorry",
    ],
)
def test_gate_receipt_negative_controls_fail_closed(case_id: str, expected_code: str) -> None:
    """GateReceipt rejects PASS-with-failure, omitted checks, Classical.choice, and sorry."""
    base = make_valid_gate_receipt()
    if case_id == "failed_check_on_pass":
        bad = poison_gate_receipt_with_failed_check(base)
    elif case_id == "missing_check":
        bad = poison_gate_receipt_missing_check(base)
    elif case_id == "lean_classical_choice":
        bad = poison_gate_receipt_classical_choice(base)
    elif case_id == "lean_sorry":
        bad = poison_gate_receipt_sorry(base)
    else:
        raise AssertionError(f"Unknown case_id: {case_id}")

    res = validate_gate_receipt(bad, core_lean_only=True)
    assert not res.ok
    assert expected_code in res.codes()


def test_e6_oversized_blob_truncation_positive_and_negative() -> None:
    """E6 >256 KB payloads require body_omitted=True, is_truncated=True, and <=8 KB excerpt."""
    oversized = make_oversized_payload()
    rec = build_blob_record("blobs/large_dag_dump.json", oversized, content_type="application/json")
    validate_blob_truncation_envelope(rec, raw_bytes=oversized).raise_if_failed("E6 valid envelope")

    untruncated = dict(rec, body_omitted=False, is_truncated=False)
    bad_res = validate_blob_truncation_envelope(untruncated, raw_bytes=oversized)
    assert not bad_res.ok
    assert {"E6_BODY_NOT_OMITTED", "E6_NOT_MARKED_TRUNCATED"} <= bad_res.codes()


def test_workspace_isolation_and_cli_runner(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
) -> None:
    """Verify OMEGA_CODEX_ROOT isolation, port allocator, working Python CLI, and fail-closed Rust gate."""
    assert os.environ.get("OMEGA_CODEX_ROOT") == str(isolated_workspace)
    assert 1024 <= free_tcp_port <= 65535

    help_res = run_python_module(
        "apps.codex_papers",
        ("--help",),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("apps.codex_papers --help")
    assert "edition" in help_res.stdout

    # Missing Rust binary / non-zero Cargo invocation must fail closed with AssertionError
    with pytest.raises(AssertionError, match="nonexistent_dag_v2_bin_xyz"):
        run_cargo_bin(
            "nonexistent_dag_v2_bin_xyz",
            ("--help",),
            repo_root=repo_root,
            workspace_root=isolated_workspace,
        ).require_ok("missing Rust binary check")


def test_http_client_json_and_sse_against_ephemeral_server(ephemeral_http_server) -> None:
    """Verify CodexApiClient GET JSON + POST SSE parsing against a real local HTTP server."""
    graph = make_valid_dag_v2_graph()
    der52 = graph["nodes"][1]

    class StubHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: object) -> None:
            return

        def do_GET(self) -> None:  # noqa: N802
            if self.path == "/api/v2/nodes/DER-52":
                body = json.dumps(der52).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return
            self.send_response(404)
            self.end_headers()

        def do_POST(self) -> None:  # noqa: N802
            if self.path == "/api/v2/chat":
                self.send_response(200)
                self.send_header("Content-Type", "text/event-stream; charset=utf-8")
                self.end_headers()
                self.wfile.write(b'data: {"type": "token", "text": "DER-52 verified"}\n\n')
                self.wfile.write(b'data: {"type": "done"}\n\n')
                self.wfile.flush()
                return
            max_drain_bytes = 2_097_152
            transfer_encoding = (self.headers.get("Transfer-Encoding") or "").lower()
            is_chunked = "chunked" in transfer_encoding
            raw_len_hdr = self.headers.get("Content-Length")
            remaining = 0
            if not is_chunked and raw_len_hdr is not None:
                raw_len = raw_len_hdr.strip()
                if raw_len.isascii() and raw_len.isdigit():
                    remaining = min(int(raw_len), max_drain_bytes)
            elif is_chunked or select.select([self.connection], [], [], 0.0)[0]:
                remaining = max_drain_bytes

            if remaining > 0:
                old_timeout: float | None = None
                try:
                    old_timeout = self.connection.gettimeout()
                    self.connection.settimeout(0.05)
                    while remaining > 0:
                        ready, _, _ = select.select([self.connection], [], [], 0.02)
                        if not ready:
                            break
                        chunk_limit = min(16_384, remaining)
                        chunk = (
                            self.rfile.read1(chunk_limit)
                            if hasattr(self.rfile, "read1")
                            else self.rfile.read(chunk_limit)
                        )
                        if not chunk:
                            break
                        remaining -= len(chunk)
                except OSError:
                    pass
                finally:
                    try:
                        self.connection.settimeout(old_timeout)
                    except OSError:
                        pass
            self.close_connection = True
            self.send_response(404)
            self.send_header("Connection", "close")
            self.send_header("Content-Length", "0")
            self.end_headers()
            try:
                self.wfile.flush()
            except OSError:
                pass
            try:
                self.connection.shutdown(socket.SHUT_WR)
            except OSError:
                pass

    base_url = ephemeral_http_server(StubHandler)
    with CodexApiClient(base_url) as client:
        node_payload = client.require_json(client.get_node("DER-52"))
        validate_dag_node_v2(node_payload).raise_if_failed("HTTP node payload")
        events = client.stream_chat({"query": "Explain DER-52"})
        assert len(events) == 2
        assert events[0].data == {"type": "token", "text": "DER-52 verified"}
        assert events[1].data == {"type": "done"}
        resp_404 = client._client.post("/nonexistent", content=b"x" * 204_800)
        assert resp_404.status_code == 404


def test_db_probe_sqlite_fts5_e7_and_pg_fail_closed(
    sqlite_dag_db,
    repo_root: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Verify SQLite FTS5 E7 snapshot pinning + pre-LIMIT subject filtering, SQL audit, and fail-closed PG DSN."""
    # Insert unpublished/older snapshot + decoy rows, plus published rev-0002 with DER-52 in 68Q45
    graph_old = make_valid_dag_v2_graph()
    upsert_dag_v2_sqlite(sqlite_dag_db, graph_old, snapshot_revision="rev-0001", snapshot_seq=1, is_published=False)

    graph_new = make_valid_dag_v2_graph()
    # Add 5 decoy nodes mentioning 'retention' under another subject so pre-LIMIT filtering is exercised
    for i in range(5):
        stmt = f"Decoy retention note {i} outside 68Q45."
        graph_new["nodes"].append(
            {
                "schema_version": "2.0.0",
                "id": f"OWE-DECOY-{i}",
                "code": f"D0.{i}",
                "title": f"Decoy Retention {i}",
                "statement": stmt,
                "statement_sha256": compute_sha256_text(stmt),
                "bucket": "OWED",
                "status_detail": "OPEN_PROOF_OBLIGATION",
                "layer": "6_OWED_BRIDGES",
                "holds_on": ["S0_lean_core_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "03B38"}],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "OWED",
            }
        )
    upsert_dag_v2_sqlite(sqlite_dag_db, graph_new, snapshot_revision="rev-0002", snapshot_seq=2, is_published=True)

    hits = query_sqlite_fts_filtered(sqlite_dag_db, "retention", subject_code="68Q45", limit=1)
    assert len(hits) == 1
    assert hits[0]["claim_id"] == "DER-52"
    assert hits[0]["snapshot_revision"] == "rev-0002"

    sql_summary = inspect_sql_migrations(
        [
            repo_root / "apps/codex_search/atlas/supabase_research_memory_schema.sql",
            repo_root / "apps/codex_reader/sql/migrations/0001_codex_reader_schema.sql",
            repo_root / "apps/codex_reader/sql/migrations/0004_security_advisor_hardening.sql",
        ]
    )
    assert sql_summary["has_enable_rls"] is True
    assert sql_summary["has_security_invoker"] is True

    monkeypatch.delenv("OMEGA_TEST_PG_URI", raising=False)
    monkeypatch.delenv("DATABASE_URL", raising=False)
    with pytest.raises(AssertionError, match="Live PostgreSQL DSN required"):
        require_pg_dsn()


def test_ui_probe_static_and_playwright_webgl_fallback(
    repo_root: Path,
    ephemeral_http_server,
) -> None:
    """Verify static apps/codex_reader/web probe + real Playwright DOM, reduced-motion, and WebGL fallback."""
    static = probe_web_static(repo_root / "apps/codex_reader/web")
    assert static["has_root"] is True
    assert static["e11_top_level_db_leaks"] == []

    html_doc = """<!doctype html>
<html lang="en">
<head><meta charset="utf-8"><title>DAG v2 Probe</title></head>
<body>
  <div id="root"></div>
  <script>
    const root = document.getElementById('root');
    const c = document.createElement('canvas');
    const hasWebgl = !!(c.getContext('webgl2') || c.getContext('webgl'));
    const reduced = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
    if (hasWebgl) {
      root.appendChild(c);
      root.dataset.mode = 'webgl';
    } else {
      const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
      svg.setAttribute('data-fallback', '2d-dag');
      root.appendChild(svg);
      root.dataset.mode = '2d-fallback';
    }
    root.dataset.reduced = String(reduced);
  </script>
</body>
</html>""".encode("utf-8")

    class HtmlHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: object) -> None:
            return

        def do_GET(self) -> None:  # noqa: N802
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(html_doc)))
            self.end_headers()
            self.wfile.write(html_doc)

    url = ephemeral_http_server(HtmlHandler)
    spa = probe_spa_http(url, routes=("/",))
    assert spa["/"]["has_root"] is True

    # Normal render
    res_normal = probe_playwright_page(url, webgl_enabled=True, reduced_motion=False)
    assert res_normal.title == "DAG v2 Probe"
    assert res_normal.console_errors == ()
    assert res_normal.page_errors == ()
    assert res_normal.reduced_motion is False

    # E8 WebGL-disabled + prefers-reduced-motion fallback render
    res_fallback = probe_playwright_page(url, webgl_enabled=False, reduced_motion=True)
    assert res_fallback.webgl_available is False
    assert res_fallback.reduced_motion is True
    assert res_fallback.svg_count >= 1
    assert 'data-fallback="2d-dag"' in res_fallback.root_html


# --- Iteration 2 Challenger Regression Tests (Findings 1-8) ---


@pytest.mark.parametrize(
    ("mutation_id", "expected_code"),
    [
        ("edge_blocked", "UNAPPROVED_EDGE_TRANSITION"),
        ("edge_quarantined", "UNAPPROVED_EDGE_TRANSITION"),
        ("edge_legacy", "UNAPPROVED_EDGE_TRANSITION"),
        ("owed_from_blocked", "UNAPPROVED_UPSTREAM_NODE"),
        ("owed_from_quarantined", "UNAPPROVED_UPSTREAM_NODE"),
        ("owed_from_needs_re_review", "UNAPPROVED_UPSTREAM_NODE"),
        ("derived_from_legacy", "UNAPPROVED_UPSTREAM_NODE"),
    ],
    ids=[
        "edge_blocked",
        "edge_quarantined",
        "edge_legacy",
        "owed_from_blocked",
        "owed_from_quarantined",
        "owed_from_needs_re_review",
        "derived_from_legacy",
    ],
)
def test_e1_unapproved_edge_or_upstream_node_fails_closed(
    mutation_id: str,
    expected_code: str,
) -> None:
    """Finding 1: E1 rejects unapproved deductive edges and unapproved upstream nodes feeding DERIVED."""
    graph = make_valid_dag_v2_graph()
    if mutation_id == "edge_blocked":
        graph["edges"][1]["gate_status"] = "BLOCKED"
    elif mutation_id == "edge_quarantined":
        graph["edges"][1]["gate_status"] = "QUARANTINED_UNVERIFIED"
    elif mutation_id == "edge_legacy":
        graph["edges"][1]["gate_status"] = "LEGACY_UNATTESTED"
    elif mutation_id == "owed_from_blocked":
        graph["nodes"][0]["gate_status"] = "BLOCKED"
    elif mutation_id == "owed_from_quarantined":
        graph["nodes"][0]["gate_status"] = "QUARANTINED_UNVERIFIED"
    elif mutation_id == "owed_from_needs_re_review":
        graph["nodes"][0]["gate_status"] = "NEEDS_RE_REVIEW"
    elif mutation_id == "derived_from_legacy":
        graph["nodes"][1]["gate_status"] = "LEGACY_UNATTESTED"
    else:
        raise AssertionError(f"Unknown mutation_id: {mutation_id}")

    res = validate_graph_invariants(graph)
    assert not res.ok
    assert expected_code in res.codes(), f"Expected {expected_code}, got {res.codes()}"


def test_e1_supplied_host_terms_owed_source_preserved() -> None:
    """Finding 1 preservation: OWE-01 (SUPPLIED_HOST_TERMS, OWED) -> DER-52 via supplies_terms passes."""
    graph = make_valid_dag_v2_graph()
    graph["nodes"][0]["gate_status"] = "OWED"
    validate_graph_invariants(graph).raise_if_failed("OWE-01 OWED SUPPLIED_HOST_TERMS")


@pytest.mark.parametrize(
    ("bad_status", "expected_code"),
    [
        ("BLOCKED", "INVALID_DERIVED_GATE_STATUS"),
        ("OWED", "INVALID_DERIVED_GATE_STATUS"),
        ("QUARANTINED_UNVERIFIED", "INVALID_DERIVED_GATE_STATUS"),
        ("NEEDS_RE_REVIEW", "UNREVIEWED_DERIVED_NODE"),
    ],
    ids=["blocked", "owed", "quarantined", "needs_re_review"],
)
def test_derived_node_rejects_non_derived_gate_statuses(
    bad_status: str,
    expected_code: str,
) -> None:
    """Finding 2: DagNodeV2 DERIVED rejects BLOCKED, OWED, QUARANTINED_UNVERIFIED, and NEEDS_RE_REVIEW."""
    graph = make_valid_dag_v2_graph()
    der52 = copy.deepcopy(graph["nodes"][1])
    der52["gate_status"] = bad_status
    res = validate_dag_node_v2(der52)
    assert not res.ok
    assert expected_code in res.codes()

    der52_legacy = copy.deepcopy(graph["nodes"][1])
    der52_legacy["gate_status"] = "LEGACY_UNATTESTED"
    validate_dag_node_v2(der52_legacy).raise_if_failed("DERIVED LEGACY_UNATTESTED")


def test_ingestion_proposal_validates_and_quarantines_new_edges() -> None:
    """Finding 3: IngestionProposal validates new_edges and rejects gate_status='APPROVED'."""
    base_edge = copy.deepcopy(make_valid_dag_v2_graph()["edges"][1])

    prop_approved_edge = make_valid_ingestion_proposal()
    prop_approved_edge["new_edges"] = [copy.deepcopy(base_edge)]
    res_approved = validate_ingestion_proposal(prop_approved_edge)
    assert not res_approved.ok
    assert "UNVERIFIED_INGEST_APPROVED" in res_approved.codes()

    prop_bad_schema_edge = make_valid_ingestion_proposal()
    bad_edge = copy.deepcopy(base_edge)
    bad_edge["gate_status"] = "QUARANTINED_UNVERIFIED"
    bad_edge["kind"] = "motivates_bridge"
    bad_edge["is_deductive"] = True
    prop_bad_schema_edge["new_edges"] = [bad_edge]
    res_schema = validate_ingestion_proposal(prop_bad_schema_edge)
    assert not res_schema.ok
    assert "NON_DEDUCTIVE_CONFLATION" in res_schema.codes()

    prop_staged_edge = make_valid_ingestion_proposal()
    staged_edge = copy.deepcopy(base_edge)
    staged_edge["gate_status"] = "QUARANTINED_UNVERIFIED"
    prop_staged_edge["new_edges"] = [staged_edge]
    validate_ingestion_proposal(prop_staged_edge).raise_if_failed("staged edge proposal")


def test_e6_blob_truncation_verifies_content_sha256() -> None:
    """Finding 4: validate_blob_truncation_envelope rejects content_sha256 mismatch with raw_bytes."""
    oversized = make_oversized_payload()
    rec = build_blob_record("blobs/large_dag_dump.json", oversized, content_type="application/json")

    bad_hash_rec = dict(rec, content_sha256="0" * 64)
    res = validate_blob_truncation_envelope(bad_hash_rec, raw_bytes=oversized)
    assert not res.ok
    assert "BLOB_HASH_MISMATCH" in res.codes()

    malformed_hash_rec = dict(rec, content_sha256="not-a-sha")
    res_malformed = validate_blob_truncation_envelope(malformed_hash_rec)
    assert not res_malformed.ok
    assert "INVALID_SHA256" in res_malformed.codes()


@pytest.mark.parametrize(
    ("case_id", "locator", "expected_code"),
    [
        (
            "lean_ws_theorem",
            {
                "kind": "lean_decl",
                "role": "lean_theorems",
                "module": "OmegaCodex.Test",
                "file": "lean/Test.lean",
                "theorems": ["   "],
            },
            "INVALID_LEAN_THEOREMS",
        ),
        (
            "lean_bad_sha_no_verify",
            {
                "kind": "lean_decl",
                "role": "lean_theorems",
                "module": "OmegaCodex.Test",
                "file": "lean/Test.lean",
                "theorems": ["thm_ok"],
                "source_sha256": "not-a-sha",
            },
            "INVALID_SHA256",
        ),
        (
            "git_bad_commit_sha",
            {
                "kind": "git_blob",
                "role": "doc_refs",
                "repo": "omega_codex",
                "commit_sha": "not-a-sha",
                "path": "README.md",
            },
            "INVALID_GIT_SHA",
        ),
        (
            "git_bad_blob_sha",
            {
                "kind": "git_blob",
                "role": "doc_refs",
                "repo": "omega_codex",
                "commit_sha": "a" * 40,
                "git_blob_sha": "NOT_HEX",
                "path": "README.md",
            },
            "INVALID_GIT_SHA",
        ),
    ],
    ids=[
        "lean_ws_theorem",
        "lean_bad_sha_no_verify",
        "git_bad_commit_sha",
        "git_bad_blob_sha",
    ],
)
def test_locator_lean_decl_and_git_blob_validation(
    case_id: str,
    locator: dict[str, object],
    expected_code: str,
) -> None:
    """Finding 5: lean_decl rejects blank theorems & bad source_sha256; git_blob validates SHAs."""
    res = validate_locator(locator, verify_files=False)
    assert not res.ok, f"Case {case_id} unexpectedly passed"
    assert expected_code in res.codes()

    valid_git_64 = {
        "kind": "git_blob",
        "role": "doc_refs",
        "repo": "omega_codex",
        "commit_sha": "b" * 64,
        "git_blob_sha": "c" * 40,
        "path": "README.md",
    }
    validate_locator(valid_git_64, verify_files=False).raise_if_failed("git_blob 64-hex")


@pytest.mark.parametrize(
    ("case_id", "mutator", "expected_code"),
    [
        ("uses_sorry_str_true", {"uses_sorry": "true"}, "INVALID_LEAN_USES_SORRY"),
        ("uses_sorry_str_false", {"uses_sorry": "false"}, "INVALID_LEAN_USES_SORRY"),
        ("uses_sorry_int", {"uses_sorry": 0}, "INVALID_LEAN_USES_SORRY"),
        ("allowed_axioms_blank", {"allowed_axioms": ["   "]}, "INVALID_LEAN_AXIOMS"),
        (
            "used_axioms_classical_choice",
            {"used_axioms": ["propext", "Classical.choice"]},
            "FORBIDDEN_LEAN_AXIOM",
        ),
    ],
    ids=[
        "uses_sorry_str_true",
        "uses_sorry_str_false",
        "uses_sorry_int",
        "allowed_axioms_blank",
        "used_axioms_classical_choice",
    ],
)
def test_gate_receipt_lean_verification_strict_types(
    case_id: str,
    mutator: dict[str, object],
    expected_code: str,
) -> None:
    """Finding 6: GateReceipt requires strict bool uses_sorry and valid axiom lists."""
    receipt = make_valid_gate_receipt()
    receipt["lean_verification"].update(mutator)
    res = validate_gate_receipt(receipt, core_lean_only=True)
    assert not res.ok, f"Case {case_id} unexpectedly passed"
    assert expected_code in res.codes()


@pytest.mark.parametrize(
    ("target_kind", "field_name"),
    [
        ("node", "id"),
        ("node", "code"),
        ("node", "title"),
        ("node", "statement"),
        ("node", "layer"),
        ("edge", "edge_id"),
        ("edge", "from_id"),
        ("edge", "to_id"),
        ("edge", "note"),
        ("doc", "doc_id"),
        ("doc", "title"),
        ("doc", "rationale"),
        ("doc", "rule_ids"),
        ("doc", "terms_applied"),
        ("receipt", "target_id"),
        ("locator_req", "path"),
        ("locator_opt", "symbol"),
    ],
    ids=[
        "node_id",
        "node_code",
        "node_title",
        "node_statement",
        "node_layer",
        "edge_id",
        "edge_from_id",
        "edge_to_id",
        "edge_note",
        "doc_id",
        "doc_title",
        "doc_rationale",
        "doc_rule_ids",
        "doc_terms_applied",
        "receipt_target_id",
        "locator_req_path",
        "locator_opt_symbol",
    ],
)
def test_whitespace_only_strings_rejected(target_kind: str, field_name: str) -> None:
    """Finding 7: Whitespace-only strings are rejected across all required and locator text fields."""
    graph = make_valid_dag_v2_graph()
    if target_kind == "node":
        node = copy.deepcopy(graph["nodes"][0])
        node[field_name] = "   "
        res = validate_dag_node_v2(node, check_statement_hash=False)
    elif target_kind == "edge":
        edge = copy.deepcopy(graph["edges"][0])
        edge[field_name] = " \t "
        res = validate_edge_transition_v2(edge)
    elif target_kind == "doc":
        doc = copy.deepcopy(graph["edges"][0]["edge_terms_docs"][0])
        doc[field_name] = ["   "] if field_name in {"rule_ids", "terms_applied"} else "   "
        res = validate_edge_terms_doc(doc)
    elif target_kind == "receipt":
        receipt = make_valid_gate_receipt()
        receipt[field_name] = "   "
        res = validate_gate_receipt(receipt)
    elif target_kind in {"locator_req", "locator_opt"}:
        loc = copy.deepcopy(make_all_9_locators()[0])
        loc[field_name] = "   "
        res = validate_locator(loc, verify_files=False)
    else:
        raise AssertionError(f"Unknown target_kind: {target_kind}")

    assert not res.ok, f"{target_kind}.{field_name} accepted whitespace-only string"


def test_resolve_playwright_chromium_fails_closed_on_missing_override(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Finding 8: Explicit non-existent PLAYWRIGHT_CHROMIUM_EXECUTABLE raises FileNotFoundError."""
    missing_exe = tmp_path / "nonexistent_chromium_12345.exe"
    monkeypatch.setenv("PLAYWRIGHT_CHROMIUM_EXECUTABLE", str(missing_exe))
    with pytest.raises(FileNotFoundError, match="PLAYWRIGHT_CHROMIUM_EXECUTABLE"):
        resolve_playwright_chromium()

    real_dummy = tmp_path / "dummy_chromium.exe"
    real_dummy.write_bytes(b"stub")
    monkeypatch.setenv("PLAYWRIGHT_CHROMIUM_EXECUTABLE", str(real_dummy))
    assert resolve_playwright_chromium() == {"executable_path": str(real_dummy)}


# --- Iteration 3 Challenger Regression Tests (B1-B3 & Section C Hygiene) ---


@pytest.mark.parametrize(
    ("case_id", "expected_code"),
    [
        ("imagined_to_derived", "UNAPPROVED_UPSTREAM_NODE"),
        ("imagined_to_owed", "UNAPPROVED_UPSTREAM_NODE"),
        ("owed_open_proof_obligation", "UNAPPROVED_UPSTREAM_NODE"),
        ("owed_legacy_unattested", "UNAPPROVED_UPSTREAM_NODE"),
        ("owed_derives_to_derived", "UNAPPROVED_UPSTREAM_NODE"),
    ],
    ids=[
        "imagined_to_derived",
        "imagined_to_owed",
        "owed_open_proof_obligation",
        "owed_legacy_unattested",
        "owed_derives_to_derived",
    ],
)
def test_b1_e1_upstream_imagined_and_non_supplied_owed_rejected(
    case_id: str,
    expected_code: str,
) -> None:
    """B1: IMAGINED and non-SUPPLIED_HOST_TERMS/LEGACY_UNATTESTED OWED nodes cannot deductively feed DERIVED."""
    graph = make_valid_dag_v2_graph()
    node_map = {n["id"]: n for n in graph["nodes"]}

    if case_id in {"imagined_to_derived", "imagined_to_owed"}:
        target_id = "DER-102" if case_id == "imagined_to_derived" else "OWE-01"
        kind = "derives" if case_id == "imagined_to_derived" else "supplies_terms"
        eid = f"EDGE::IMG-01::{kind}::{target_id}"
        node_map["IMG-01"]["outgoing_edge_ids"].append(eid)
        node_map[target_id]["incoming_edge_ids"].append(eid)
        bad_edge = copy.deepcopy(graph["edges"][1])
        bad_edge["edge_id"] = eid
        bad_edge["from_id"] = "IMG-01"
        bad_edge["to_id"] = target_id
        bad_edge["kind"] = kind
        bad_edge["is_deductive"] = True
        bad_edge["gate_status"] = "APPROVED"
        graph["edges"].append(bad_edge)
    elif case_id == "owed_open_proof_obligation":
        node_map["OWE-01"]["status_detail"] = "OPEN_PROOF_OBLIGATION"
        node_map["OWE-01"]["gate_status"] = "OWED"
    elif case_id == "owed_legacy_unattested":
        node_map["OWE-01"]["gate_status"] = "LEGACY_UNATTESTED"
    elif case_id == "owed_derives_to_derived":
        old_eid = graph["edges"][0]["edge_id"]
        new_eid = "EDGE::OWE-01::derives::DER-52"
        graph["edges"][0]["kind"] = "derives"
        graph["edges"][0]["edge_id"] = new_eid
        node_map["OWE-01"]["outgoing_edge_ids"] = [
            new_eid if x == old_eid else x for x in node_map["OWE-01"]["outgoing_edge_ids"]
        ]
        node_map["DER-52"]["incoming_edge_ids"] = [
            new_eid if x == old_eid else x for x in node_map["DER-52"]["incoming_edge_ids"]
        ]
    else:
        raise AssertionError(f"Unknown case_id: {case_id}")

    res = validate_graph_invariants(graph)
    assert not res.ok, f"B1 case {case_id} unexpectedly passed"
    assert expected_code in res.codes(), f"Expected {expected_code}, got {res.codes()}"


def test_b2_standalone_edge_transition_enforces_approved_docs() -> None:
    """B2: Standalone validate_edge_transition_v2 enforces >=1 APPROVED EdgeTermsDoc for APPROVED deductive edges."""
    base_edge = copy.deepcopy(make_valid_dag_v2_graph()["edges"][1])

    empty_docs_edge = copy.deepcopy(base_edge)
    empty_docs_edge["edge_terms_docs"] = []
    res_empty = validate_edge_transition_v2(empty_docs_edge)
    assert not res_empty.ok
    assert "EMPTY_EDGE_TERMS_DOCS" in res_empty.codes()

    rejected_doc_edge = copy.deepcopy(base_edge)
    rejected_doc_edge["edge_terms_docs"][0]["approval_status"] = "REJECTED"
    res_rejected = validate_edge_transition_v2(rejected_doc_edge)
    assert not res_rejected.ok
    assert "UNAPPROVED_EDGE_TERMS_DOC" in res_rejected.codes()

    # Staged deductive edges (QUARANTINED_UNVERIFIED / BLOCKED) remain valid with empty/PENDING/REJECTED docs
    for staged_status in ("QUARANTINED_UNVERIFIED", "BLOCKED"):
        staged_empty = copy.deepcopy(empty_docs_edge)
        staged_empty["gate_status"] = staged_status
        validate_edge_transition_v2(staged_empty).raise_if_failed(f"staged empty {staged_status}")

        staged_rejected = copy.deepcopy(rejected_doc_edge)
        staged_rejected["gate_status"] = staged_status
        validate_edge_transition_v2(staged_rejected).raise_if_failed(f"staged rejected {staged_status}")


def test_b3_secondary_contract_gaps_closed() -> None:
    """B3: PaperCompileOutput, IngestionProposal, and GateReceipt axiom subset checks fail closed."""
    # PaperCompileOutput: blank paper_id + failed/sorry gate_52_receipt
    paper_blank = make_valid_paper_compile_output()
    paper_blank["paper_id"] = "   "
    res_blank = validate_paper_compile_output(paper_blank)
    assert not res_blank.ok
    assert "SCHEMA_INVALID" in res_blank.codes()

    paper_bad_receipt = make_valid_paper_compile_output()
    paper_bad_receipt["gate_52_receipt"]["lean_verification"]["uses_sorry"] = True
    paper_bad_receipt["gate_52_receipt"]["checks"][0]["status"] = "FAIL"
    res_receipt = validate_paper_compile_output(paper_bad_receipt)
    assert not res_receipt.ok
    assert {"LEAN_SORRY_FORBIDDEN", "INCONSISTENT_PASS_RECEIPT"} <= res_receipt.codes()

    # IngestionProposal: triage_status="APPROVED" and LEGACY_UNATTESTED new_node
    prop_approved = make_valid_ingestion_proposal()
    prop_approved["triage_status"] = "APPROVED"
    res_prop_app = validate_ingestion_proposal(prop_approved)
    assert not res_prop_app.ok
    assert "UNVERIFIED_INGEST_APPROVED" in res_prop_app.codes()

    prop_legacy = make_valid_ingestion_proposal()
    prop_legacy["new_nodes"][0]["gate_status"] = "LEGACY_UNATTESTED"
    res_prop_leg = validate_ingestion_proposal(prop_legacy)
    assert not res_prop_leg.ok
    assert "UNVERIFIED_INGEST_APPROVED" in res_prop_leg.codes()

    # GateReceipt: used_axioms must be subset of allowed_axioms when both declared
    receipt_bad_ax = make_valid_gate_receipt()
    receipt_bad_ax["lean_verification"]["allowed_axioms"] = ["propext"]
    receipt_bad_ax["lean_verification"]["used_axioms"] = ["propext", "Quot.sound"]
    res_ax = validate_gate_receipt(receipt_bad_ax, core_lean_only=True)
    assert not res_ax.ok
    assert "DISALLOWED_LEAN_AXIOM" in res_ax.codes()

    receipt_ok_ax = make_valid_gate_receipt(axioms=["propext"])
    receipt_ok_ax["lean_verification"]["allowed_axioms"] = ["propext"]
    receipt_ok_ax["lean_verification"]["used_axioms"] = ["propext"]
    validate_gate_receipt(receipt_ok_ax, core_lean_only=True).raise_if_failed("subset axioms ok")


def test_section_c_hygiene_invariants() -> None:
    """Section C: duplicate edge IDs, APPROVED IMAGINED node, small-blob truncation, whitespace snapshot_version."""
    graph = make_valid_dag_v2_graph()

    dup_out = copy.deepcopy(graph["nodes"][0])
    dup_out["outgoing_edge_ids"].append(dup_out["outgoing_edge_ids"][0])
    res_dup_out = validate_dag_node_v2(dup_out)
    assert not res_dup_out.ok
    assert "DUPLICATE_EDGE_ID" in res_dup_out.codes()

    dup_in = copy.deepcopy(graph["nodes"][1])
    dup_in["incoming_edge_ids"].append(dup_in["incoming_edge_ids"][0])
    res_dup_in = validate_dag_node_v2(dup_in)
    assert not res_dup_in.ok
    assert "DUPLICATE_EDGE_ID" in res_dup_in.codes()

    bad_img = copy.deepcopy(graph["nodes"][3])
    bad_img["gate_status"] = "APPROVED"
    res_img = validate_dag_node_v2(bad_img)
    assert not res_img.ok
    assert "INVALID_IMAGINED_GATE_STATUS" in res_img.codes()

    small_bytes = b"small-blob!"
    small_rec = build_blob_record("blobs/small.txt", small_bytes, content_type="text/plain")
    validate_blob_truncation_envelope(small_rec, raw_bytes=small_bytes).raise_if_failed("small blob valid")
    bad_small = dict(small_rec, body_omitted=True)
    res_small = validate_blob_truncation_envelope(bad_small, raw_bytes=small_bytes)
    assert not res_small.ok
    assert "UNEXPECTED_BLOB_TRUNCATION" in res_small.codes()

    bad_search = make_valid_hybrid_search_result("68Q45")
    bad_search["snapshot_version"] = "   "
    res_search = validate_hybrid_search_result(bad_search, expected_subject="68Q45")
    assert not res_search.ok
    assert "MISSING_SNAPSHOT" in res_search.codes()


# --- Iteration 4 Challenger Regression Tests (Section 1.C items 1-4 & P4-P8) ---


@pytest.mark.parametrize(
    ("case_id", "expected_code"),
    [
        ("non_dict", "SCHEMA_INVALID"),
        ("gate_52_blocked", "PAPER_GATE_52_NOT_PASSED"),
        ("gate_52_quarantined", "PAPER_GATE_52_NOT_PASSED"),
        ("lean_census_non_dict", "SCHEMA_INVALID"),
        ("lean_census_bool_sorry", "INVALID_STRICT_INT"),
        ("lean_census_nonzero_sorry", "LEAN_CENSUS_SORRY_NONZERO"),
        ("claim_cards_str", "SCHEMA_INVALID"),
        ("claim_cards_empty", "SCHEMA_INVALID"),
        ("claim_cards_non_dict_item", "SCHEMA_INVALID"),
        ("references_md_ws", "SCHEMA_INVALID"),
        ("claim_ledger_empty", "SCHEMA_INVALID"),
        ("monograph_md_ws", "SCHEMA_INVALID"),
        ("claim_ledger_yaml_ws", "SCHEMA_INVALID"),
    ],
    ids=[
        "non_dict",
        "gate_52_blocked",
        "gate_52_quarantined",
        "lean_census_non_dict",
        "lean_census_bool_sorry",
        "lean_census_nonzero_sorry",
        "claim_cards_str",
        "claim_cards_empty",
        "claim_cards_non_dict_item",
        "references_md_ws",
        "claim_ledger_empty",
        "monograph_md_ws",
        "claim_ledger_yaml_ws",
    ],
)
def test_p3_paper_compile_output_fail_closed(case_id: str, expected_code: str) -> None:
    """Section 1.C.1: validate_paper_compile_output enforces PASS 52-point receipt, 0 sorry_count, and payload types."""
    if case_id == "non_dict":
        res = validate_paper_compile_output("not-a-dict")  # type: ignore[arg-type]
        assert not res.ok
        assert expected_code in res.codes()
        return

    paper = make_valid_paper_compile_output()
    if case_id == "gate_52_blocked":
        paper["gate_52_receipt"]["status"] = "BLOCKED"
        paper["gate_52_receipt"]["checks"][0]["status"] = "FAIL"
    elif case_id == "gate_52_quarantined":
        paper["gate_52_receipt"]["status"] = "QUARANTINED"
    elif case_id == "lean_census_non_dict":
        paper["lean_census"] = "not-a-dict"
    elif case_id == "lean_census_bool_sorry":
        paper["lean_census"]["sorry_count"] = False
    elif case_id == "lean_census_nonzero_sorry":
        paper["lean_census"]["sorry_count"] = 5
    elif case_id == "claim_cards_str":
        paper["claim_cards"] = "not-a-list"
    elif case_id == "claim_cards_empty":
        paper["claim_cards"] = []
    elif case_id == "claim_cards_non_dict_item":
        paper["claim_cards"] = ["not-a-dict"]
    elif case_id == "references_md_ws":
        paper["references_md"] = "   "
    elif case_id == "claim_ledger_empty":
        paper["claim_ledger"] = {}
    elif case_id == "monograph_md_ws":
        paper["monograph_md"] = "  \t "
    elif case_id == "claim_ledger_yaml_ws":
        paper["claim_ledger_yaml"] = "   "
    else:
        raise AssertionError(f"Unknown case_id: {case_id}")

    res = validate_paper_compile_output(paper)
    assert not res.ok, f"Paper case {case_id} unexpectedly passed"
    assert expected_code in res.codes(), f"Expected {expected_code}, got {res.codes()}"


@pytest.mark.parametrize(
    ("case_id", "expected_code"),
    [
        ("non_dict", "SCHEMA_INVALID"),
        ("nondict_hit", "INVALID_SEARCH_HIT"),
        ("missing_hit_snapshot", "MISSING_SNAPSHOT"),
        ("empty_hit_snapshot", "MISSING_SNAPSHOT"),
        ("mismatched_hit_snapshot", "SNAPSHOT_MIXING"),
        ("str_subjects_substr", "INVALID_HIT_SUBJECTS"),
        ("missing_subjects_when_filtered", "INVALID_HIT_SUBJECTS"),
    ],
    ids=[
        "non_dict",
        "nondict_hit",
        "missing_hit_snapshot",
        "empty_hit_snapshot",
        "mismatched_hit_snapshot",
        "str_subjects_substr",
        "missing_subjects_when_filtered",
    ],
)
def test_p2_hybrid_search_result_fail_closed(case_id: str, expected_code: str) -> None:
    """Section 1.C.2: validate_hybrid_search_result rejects non-dict hits, unpinned hits, and non-list subjects."""
    if case_id == "non_dict":
        res = validate_hybrid_search_result("not-a-dict", expected_subject="68Q45")  # type: ignore[arg-type]
        assert not res.ok
        assert expected_code in res.codes()
        return

    search = make_valid_hybrid_search_result("68Q45")
    if case_id == "nondict_hit":
        search["hits"] = ["not-a-dict"]
    elif case_id == "missing_hit_snapshot":
        del search["hits"][0]["snapshot_version"]
    elif case_id == "empty_hit_snapshot":
        search["hits"][0]["snapshot_version"] = "   "
    elif case_id == "mismatched_hit_snapshot":
        search["hits"][0]["snapshot_version"] = "rev-9999"
    elif case_id == "str_subjects_substr":
        search["hits"][0]["subjects"] = "68Q45-OTHER"
    elif case_id == "missing_subjects_when_filtered":
        del search["hits"][0]["subjects"]
    else:
        raise AssertionError(f"Unknown case_id: {case_id}")

    res = validate_hybrid_search_result(search, expected_subject="68Q45")
    assert not res.ok, f"HybridSearch case {case_id} unexpectedly passed"
    assert expected_code in res.codes(), f"Expected {expected_code}, got {res.codes()}"


@pytest.mark.parametrize(
    ("case_id", "payload", "expected_code"),
    [
        ("non_dict", "not-a-dict", "SCHEMA_INVALID"),
        ("ws_snapshot", {"snapshot_version": "   ", "gaps": []}, "MISSING_SNAPSHOT"),
        ("int_snapshot", {"snapshot_version": 123, "gaps": []}, "MISSING_SNAPSHOT"),
        ("nondict_item", {"snapshot_version": "rev-0001", "gaps": ["bad"]}, "INVALID_GAP_ITEM"),
        ("missing_target_id", {"snapshot_version": "rev-0001", "gaps": [{"gap_kind": "OWED"}]}, "MISSING_GAP_TARGET"),
        (
            "ws_target_id",
            {"snapshot_version": "rev-0001", "gaps": [{"gap_kind": "OWED", "target_id": "   "}]},
            "MISSING_GAP_TARGET",
        ),
        (
            "ws_detail",
            {"snapshot_version": "rev-0001", "gaps": [{"gap_kind": "OWED", "target_id": "IMG-01", "detail": "  "}]},
            "SCHEMA_INVALID",
        ),
    ],
    ids=[
        "non_dict",
        "ws_snapshot",
        "int_snapshot",
        "nondict_item",
        "missing_target_id",
        "ws_target_id",
        "ws_detail",
    ],
)
def test_p1_gap_report_fail_closed(case_id: str, payload: object, expected_code: str) -> None:
    """Section 1.C.3: validate_gap_report rejects non-dict inputs, non-str/blank snapshot_version, and incomplete items."""
    res = validate_gap_report(payload)  # type: ignore[arg-type]
    assert not res.ok, f"GapReport case {case_id} unexpectedly passed"
    assert expected_code in res.codes(), f"Expected {expected_code}, got {res.codes()}"


@pytest.mark.parametrize(
    "bad_upstream_status",
    ["BLOCKED", "QUARANTINED_UNVERIFIED", "NEEDS_RE_REVIEW"],
    ids=["blocked", "quarantined_unverified", "needs_re_review"],
)
def test_p6_imagined_blocked_upstream_on_approved_deductive_edge_rejected(bad_upstream_status: str) -> None:
    """Section 1.C.4 (P6): APPROVED deductive edges reject BLOCKED/QUARANTINED_UNVERIFIED/NEEDS_RE_REVIEW upstreams."""
    graph = make_valid_dag_v2_graph()
    img_02 = copy.deepcopy(graph["nodes"][3])
    img_02["id"] = "IMG-02"
    img_02["code"] = "I7.2"
    img_02["incoming_edge_ids"] = []
    img_02["outgoing_edge_ids"] = []
    graph["nodes"].append(img_02)

    node_map = {n["id"]: n for n in graph["nodes"]}
    eid = "EDGE::IMG-01::derives::IMG-02"
    node_map["IMG-01"]["outgoing_edge_ids"].append(eid)
    node_map["IMG-02"]["incoming_edge_ids"].append(eid)

    deductive_edge = copy.deepcopy(graph["edges"][1])
    deductive_edge["edge_id"] = eid
    deductive_edge["from_id"] = "IMG-01"
    deductive_edge["to_id"] = "IMG-02"
    deductive_edge["kind"] = "derives"
    deductive_edge["is_deductive"] = True
    deductive_edge["gate_status"] = "APPROVED"
    graph["edges"].append(deductive_edge)

    # OWED upstream IMAGINED node -> IMAGINED target passes; BLOCKED/QUARANTINED/NEEDS_RE_REVIEW fails closed
    validate_graph_invariants(graph).raise_if_failed("IMG-01(OWED) -> IMG-02(IMAGINED)")

    node_map["IMG-01"]["gate_status"] = bad_upstream_status
    res = validate_graph_invariants(graph)
    assert not res.ok
    assert "UNAPPROVED_UPSTREAM_NODE" in res.codes()


def test_p4_p5_p7_p8_low_info_hardening(isolated_workspace: Path) -> None:
    """P4-P8: legacy triage rejection, GateReceipt axioms vs allowed_axioms, blob keys, line spans, object size."""
    # P4: IngestionProposal triage_status=LEGACY_UNATTESTED and non-dict
    assert not validate_ingestion_proposal("not-a-dict").ok  # type: ignore[arg-type]
    prop_legacy_triage = make_valid_ingestion_proposal()
    prop_legacy_triage["triage_status"] = "LEGACY_UNATTESTED"
    res_p4 = validate_ingestion_proposal(prop_legacy_triage)
    assert not res_p4.ok
    assert "UNVERIFIED_INGEST_APPROVED" in res_p4.codes()

    # P5: GateReceipt axioms exceeds allowed_axioms even when used_axioms is compliant
    receipt_p5 = make_valid_gate_receipt(axioms=["propext", "Quot.sound"])
    receipt_p5["lean_verification"]["allowed_axioms"] = ["propext"]
    receipt_p5["lean_verification"]["used_axioms"] = ["propext"]
    res_p5 = validate_gate_receipt(receipt_p5, core_lean_only=True)
    assert not res_p5.ok
    assert "DISALLOWED_LEAN_AXIOM" in res_p5.codes()

    # P7: validate_blob_truncation_envelope requires content_sha256 and non-blank storage_key
    res_p7 = validate_blob_truncation_envelope({"byte_size": 100})
    assert not res_p7.ok
    assert {"INVALID_SHA256", "E6_MISSING_STORAGE_KEY"} <= res_p7.codes()

    # P8: inverted or zero line_start/line_end on local_disk and git_blob
    locators = make_all_9_locators(isolated_workspace)
    bad_disk = copy.deepcopy(locators[0])
    bad_disk["line_start"] = 10
    bad_disk["line_end"] = 2
    res_disk = validate_locator(bad_disk, verify_files=False)
    assert not res_disk.ok
    assert "INVALID_LINE_SPAN" in res_disk.codes()

    bad_git = copy.deepcopy(locators[1])
    bad_git["line_start"] = 0
    bad_git["line_end"] = 3
    res_git = validate_locator(bad_git, verify_files=False)
    assert not res_git.ok
    assert "INVALID_LINE_SPAN" in res_git.codes()

    # P8: object_storage byte_size mismatch against actual CAS file when verify_files=True
    bad_obj = copy.deepcopy(locators[7])
    bad_obj["byte_size"] = 999999
    res_obj = validate_locator(bad_obj, base_dir=isolated_workspace, verify_files=True)
    assert not res_obj.ok
    assert "BLOB_SIZE_MISMATCH" in res_obj.codes()
