"""Tier 2 adversarial & boundary E2E tests for F5: Paper-from-DAG Compiler (E5, E9)."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from contextlib import contextmanager
import copy
import inspect
import json
from pathlib import Path
import threading
from typing import Any

import httpx
import pytest

from fixtures import (
    make_edge_terms_doc,
    make_synthetic_lean_module,
    make_taxonomy_manifest,
    make_valid_dag_v2_graph,
    make_valid_gate_receipt,
    poison_e5_missing_or_stale_locator,
    poison_e9_stale_statement_sha,
)
from harness import (
    DAG_V2_SCHEMA_VERSION,
    CodexApiClient,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    run_paper_compiler_cli,
    run_python_module,
    validate_paper_compile_output,
)

pytestmark = pytest.mark.tier2


def _materialize_dag_v2_workspace(
    workspace: Path,
    graph: dict[str, Any],
    *,
    write_lean_receipt: bool = True,
) -> Path:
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
    lean_receipt = dag_root / "receipts" / "lean_der52.json"
    if write_lean_receipt:
        lean_receipt.write_text(
            json.dumps(make_valid_gate_receipt("DER-52", "node"), indent=2),
            encoding="utf-8",
        )
    elif lean_receipt.exists():
        lean_receipt.unlink()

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


def _assert_cli_subcommand_recognized(res: Any, subcommand: str) -> None:
    """Negative-control guard: ensure CLI did NOT reject unknown subcommand (rc=2) or fail import."""
    assert "ModuleNotFoundError" not in res.stderr, (
        f"Pre-implementation guard: {subcommand!r} CLI failed on import (rc={res.returncode}): {res.stderr[:500]}"
    )
    assert res.returncode != 2 and "invalid choice" not in res.stderr.lower(), (
        f"Pre-implementation guard: {subcommand!r} CLI subcommand missing/unrecognized "
        f"(rc={res.returncode}): {res.stderr[:500]}"
    )


def _assert_nonempty_6_sections(output: dict[str, Any]) -> None:
    validate_paper_compile_output(output).raise_if_failed("F5 PaperCompileOutput")
    for idx, sec in enumerate(output["sections"]):
        assert isinstance(sec, dict), f"sections[{idx}] must be dict"
        title = sec.get("title")
        body = sec.get("markdown") if "markdown" in sec else sec.get("content")
        assert isinstance(title, str) and title.strip()
        assert isinstance(body, str) and body.strip()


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


def test_t2_f05_01_owed_dependency_blocks_established_unless_allow_conditional(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """Invariant (E5): OWED dependency in deductive closure blocks ESTABLISHED unless allow_conditional=true."""
    graph = copy.deepcopy(make_valid_dag_v2_graph(isolated_workspace))
    owe_stmt = "Open proof obligation awaiting Lean 4 mechanization."
    owe_99 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-99",
        "code": "O6.99",
        "title": "Unresolved Boundary Obligation",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "layer": "6_OWED_BRIDGES",
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": ["T_open_boundary"],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "label": "finite-state-behavior"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": copy.deepcopy(graph["nodes"][0]["artifacts"]),
        "revision": 1,
        "gate_status": "OWED",
    }
    der_stmt = "Conditional theorem assuming unresolved OWE-99 obligation."
    edge_id = make_edge_id("OWE-99", "derives", "DER-200")
    owe_99["outgoing_edge_ids"].append(edge_id)
    der_200 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-200",
        "code": "D6.200",
        "title": "Conditional Result Depending on OWE-99",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "CONDITIONAL_ON_OWED",
        "layer": "5_INTERNAL_METATHEORY",
        "holds_on": ["S0_lean_core_host", "T_open_boundary"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45", "label": "finite-state-behavior"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [edge_id],
        "artifacts": copy.deepcopy(graph["nodes"][1]["artifacts"]),
        "revision": 1,
        "gate_status": "OWED",
    }
    edge = {
        "edge_id": edge_id,
        "from_id": "OWE-99",
        "to_id": "DER-200",
        "kind": "derives",
        "is_deductive": True,
        "terms_applied": ["T_open_boundary"],
        "edge_terms_docs": [
            make_edge_terms_doc(
                "DOC-OWE99-DER200",
                ["T_open_boundary"],
                copy.deepcopy(graph["nodes"][0]["artifacts"]),
            )
        ],
        "gate_status": "APPROVED",
        "gate_receipt_sha256": compute_sha256_text(edge_id),
        "note": "Depends on open obligation OWE-99.",
    }
    graph["nodes"].extend([owe_99, der_200])
    graph["edges"].append(edge)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    strict_res = run_paper_compiler_cli(
        ["OWE-99", "DER-200"],
        tmp_path / "strict_out",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(strict_res, "compile-from-dag")
    assert strict_res.returncode != 0, "compile-from-dag must block ESTABLISHED output on OWED dependency"
    combined = f"{strict_res.stdout}\n{strict_res.stderr}".upper()
    assert "OWED" in combined or "ESTABLISHED_ON_OWED" in combined or "CONDITIONAL" in combined

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            resp_cond = _post_or_assert(
                client.compile_paper,
                {
                    "dag_ids": ["OWE-99", "DER-200"],
                    "out_dir": str(tmp_path / "cond_out"),
                    "allow_conditional": True,
                },
            )
            assert resp_cond.status_code != 404, "Endpoint /api/v2/papers/compile missing (HTTP 404)"
            cond_payload = CodexApiClient.require_json(resp_cond, expected_status=200)
            _assert_nonempty_6_sections(cond_payload)
            cards_by_id = {c.get("claim_id"): c for c in cond_payload["claim_cards"]}
            assert "DER-200" in cards_by_id, (
                f"Expected conditional claim card DER-200 in claim_cards, got {sorted(cards_by_id)}"
            )
            der_200_card = cards_by_id["DER-200"]
            assert der_200_card.get("has_owed_dependency") is True, (
                f"DER-200 depends on OWE-99 and must report has_owed_dependency=True, got {der_200_card!r}"
            )
            assert der_200_card.get("claim_strength") != "ESTABLISHED", (
                f"DER-200 depends on OWED OWE-99 and must not be marked ESTABLISHED, got {der_200_card!r}"
            )
            for card in cond_payload["claim_cards"]:
                assert not (
                    card.get("claim_strength") == "ESTABLISHED" and card.get("has_owed_dependency") is True
                )


def test_t2_f05_02_missing_receipt_or_lean_sorry_classical_choice_blocks_52_gate(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: missing Lean receipt, sorry, or Classical.choice blocks 52-point gate compilation."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    lean_file = isolated_workspace / "lean" / "OmegaCodex" / "RetentionState.lean"
    sorry_bytes = make_synthetic_lean_module(with_sorry=True).encode("utf-8")
    lean_file.write_bytes(sorry_bytes)
    for loc in graph["nodes"][1]["artifacts"]:
        if loc["kind"] == "lean_decl":
            loc["source_sha256"] = compute_sha256_bytes(sorry_bytes)
    _materialize_dag_v2_workspace(isolated_workspace, graph, write_lean_receipt=False)

    res_sorry = run_paper_compiler_cli(
        ["OWE-01", "DER-52"],
        tmp_path / "out_sorry",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_sorry, "compile-from-dag")
    assert res_sorry.returncode != 0, "Lean sorry + missing receipt must block paper compilation"
    sorry_diag = f"{res_sorry.stdout}\n{res_sorry.stderr}".lower()
    assert "sorry" in sorry_diag or "receipt" in sorry_diag or "blocked" in sorry_diag

    choice_bytes = make_synthetic_lean_module(with_classical_choice=True).encode("utf-8")
    lean_file.write_bytes(choice_bytes)
    for loc in graph["nodes"][1]["artifacts"]:
        if loc["kind"] == "lean_decl":
            loc["source_sha256"] = compute_sha256_bytes(choice_bytes)
    _materialize_dag_v2_workspace(isolated_workspace, graph, write_lean_receipt=True)

    res_choice = run_paper_compiler_cli(
        ["OWE-01", "DER-52"],
        tmp_path / "out_choice",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_choice, "compile-from-dag")
    assert res_choice.returncode != 0, "Classical.choice must block core Lean 52-point gate"
    choice_diag = f"{res_choice.stdout}\n{res_choice.stderr}"
    assert "Classical.choice" in choice_diag or "AXIOM" in choice_diag.upper()


def test_t2_f05_03_broken_sha256sums_fails_verify_deposit(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant: tampering a packaged file or SHA256SUMS fails verify_deposit / republication-gate."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    out_dir = tmp_path / "compiled_tamper"

    run_paper_compiler_cli(
        ["OWE-01", "DER-52", "DER-102"],
        out_dir,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("F5 compile before SHA256SUMS tamper")

    sums_path = out_dir / "SHA256SUMS"
    assert sums_path.is_file(), f"Missing SHA256SUMS in {out_dir}"
    lines = [ln for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(lines) >= 1, "SHA256SUMS must contain at least one recorded file"
    _, rel = lines[0].split(None, 1)
    tampered_target = out_dir / rel.lstrip("*").strip()
    tampered_target.write_bytes(tampered_target.read_bytes() + b"\n<!-- TAMPERED -->\n")

    gate_res = run_python_module(
        "apps.codex_papers.controllers.cli",
        ("republication-gate", "--paper-path", str(out_dir)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(gate_res, "republication-gate")
    assert gate_res.returncode != 0, "Broken SHA256SUMS must fail republication-gate"


def test_t2_f05_04_include_imagined_false_excludes_imagined_nodes(
    isolated_workspace: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """Invariant: include_imagined=false excludes IMAGINED (IMG-01) nodes from compiled claims."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)
    out_dir = tmp_path / "no_imagined_out"

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            resp = _post_or_assert(
                client.compile_paper,
                {
                    "dag_ids": ["OWE-01", "DER-52", "DER-102", "IMG-01"],
                    "out_dir": str(out_dir),
                    "include_imagined": False,
                },
            )
            assert resp.status_code != 404, "Endpoint /api/v2/papers/compile missing (HTTP 404)"
            if resp.status_code == 200:
                payload = CodexApiClient.require_json(resp, expected_status=200)
                _assert_nonempty_6_sections(payload)
                card_ids = {c.get("claim_id") for c in payload["claim_cards"]}
                assert "IMG-01" not in card_ids, "IMG-01 must be excluded when include_imagined=false"
            else:
                assert resp.status_code in (400, 422), f"Unexpected status {resp.status_code}: {resp.text}"
                body = resp.json()
                assert "IMG-01" in json.dumps(body) or "IMAGINED" in json.dumps(body).upper()


def test_t2_f05_05_empty_or_unknown_dag_ids_fails_closed(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
    tmp_path: Path,
) -> None:
    """Invariant: empty or unknown dag_ids[] fails closed without emitting PASS artifacts."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    _materialize_dag_v2_workspace(isolated_workspace, graph)

    empty_res = run_paper_compiler_cli(
        [],
        tmp_path / "empty_ids_out",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(empty_res, "compile-from-dag")
    assert empty_res.returncode != 0, "Empty dag_ids must fail closed"

    unk_res = run_paper_compiler_cli(
        ["DER-UNKNOWN-99999"],
        tmp_path / "unknown_id_out",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(unk_res, "compile-from-dag")
    assert unk_res.returncode != 0, "Unknown dag_id must fail closed"

    with _start_real_codex_server(isolated_workspace, free_tcp_port) as base_url:
        with CodexApiClient(base_url) as client:
            _require_v2_routes_available(client)
            resp = _post_or_assert(
                client.compile_paper,
                {"dag_ids": [], "out_dir": str(tmp_path / "http_empty")},
            )
            assert resp.status_code != 404, "Endpoint /api/v2/papers/compile missing (HTTP 404)"
            assert resp.status_code in (400, 422), f"Expected 400/422 on empty dag_ids, got {resp.status_code}"


def test_t2_f05_06_e5_e9_hash_mismatch_locator_or_stale_statement_sha_blocks_compile(
    isolated_workspace: Path,
    repo_root: Path,
    tmp_path: Path,
) -> None:
    """Invariant (E5, E9): tampered locator hash or stale statement_sha256 blocks compilation."""
    base_graph = make_valid_dag_v2_graph(isolated_workspace)
    bad_e5 = poison_e5_missing_or_stale_locator(base_graph, isolated_workspace, mode="hash_mismatch")
    _materialize_dag_v2_workspace(isolated_workspace, bad_e5)

    res_e5 = run_paper_compiler_cli(
        ["OWE-01", "DER-52"],
        tmp_path / "out_e5",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_e5, "compile-from-dag")
    assert res_e5.returncode != 0, "E5 locator hash mismatch must block compilation"
    diag_e5 = f"{res_e5.stdout}\n{res_e5.stderr}".upper()
    assert "HASH" in diag_e5 or "LOCATOR" in diag_e5

    fresh_graph = make_valid_dag_v2_graph(isolated_workspace)
    bad_e9 = poison_e9_stale_statement_sha(fresh_graph)
    _materialize_dag_v2_workspace(isolated_workspace, bad_e9)

    res_e9 = run_paper_compiler_cli(
        ["OWE-01", "DER-52"],
        tmp_path / "out_e9",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
    )
    _assert_cli_subcommand_recognized(res_e9, "compile-from-dag")
    assert res_e9.returncode != 0, "E9 stale statement_sha256 must block compilation"
    diag_e9 = f"{res_e9.stdout}\n{res_e9.stderr}".upper()
    assert "STATEMENT" in diag_e9 or "SHA" in diag_e9 or "RE_REVIEW" in diag_e9
