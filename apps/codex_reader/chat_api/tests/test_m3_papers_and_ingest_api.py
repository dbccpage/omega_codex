"""Unit and HTTP integration tests for M3 chat_api /papers/compile, /ingest/source, and disk proposal fallback."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import socket
import threading
from urllib import error, request

from chat_api.entrypoints.server import create_server
from chat_api.infrastructure.lease_and_proposal_repo import InMemoryProposalAndLeaseRepo


def _free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return int(s.getsockname()[1])


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def _http(url: str, body: dict[str, object]) -> tuple[int, dict[str, object]]:
    req = request.Request(
        url,
        data=json.dumps(body).encode("utf-8"),
        method="POST",
        headers={"Content-Type": "application/json"},
    )
    try:
        with request.urlopen(req, timeout=15) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except error.HTTPError as exc:
        return exc.code, json.loads(exc.read().decode("utf-8"))


def test_repo_get_proposal_disk_fallback(tmp_path: Path) -> None:
    pdir = tmp_path / "proposals"
    pdir.mkdir()
    repo = InMemoryProposalAndLeaseRepo()
    assert repo.load_proposals_from_dir(pdir) == 0

    prop = {
        "schema_version": "2.0.0",
        "proposal_id": "PROP-CLI-STAGED-1",
        "snapshot_revision": 1,
        "target_kind": "subgraph",
        "gate_status": "QUARANTINED_UNVERIFIED",
        "nodes": [],
        "edges": [],
    }
    (pdir / "PROP-CLI-STAGED-1.json").write_text(json.dumps(prop), encoding="utf-8")
    loaded = repo.get_proposal("PROP-CLI-STAGED-1")
    assert loaded.is_ok()
    assert loaded.value.proposal_id == "PROP-CLI-STAGED-1"
    assert loaded.value.authority_effect == "None"


def test_http_papers_compile_and_ingest_endpoints(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts"):
        (ws / "dag" / "v2" / sub).mkdir(parents=True, exist_ok=True)
    preview = ws / "preview"
    preview.mkdir()
    (preview / "manifest.json").write_text(
        json.dumps({"git_revision": "rev-0001", "node_count": 0, "open_obligation_count": 0}),
        encoding="utf-8",
    )
    (preview / "claims.json").write_text("[]", encoding="utf-8")
    (preview / "atlas_sections.json").write_text("[]", encoding="utf-8")
    dotenv = ws / ".env"
    dotenv.write_text("", encoding="utf-8")

    stmt = "Host claim."
    node = {
        "schema_version": "2.0.0",
        "id": "DER-01",
        "code": "D1",
        "title": "Demo Claim",
        "statement": stmt,
        "statement_sha256": _sha256_text(stmt),
        "bucket": "DERIVED",
        "status_detail": "RUST_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": [],
        "revision": 1,
        "gate_status": "APPROVED",
    }
    (ws / "dag" / "v2" / "manifest.json").write_text(
        json.dumps({"schema_version": "2.0.0", "snapshot_seq": 1, "snapshot_revision": "rev-0001"}),
        encoding="utf-8",
    )
    (ws / "dag" / "v2" / "nodes" / "DER-01.json").write_text(json.dumps(node), encoding="utf-8")

    srv = create_server("127.0.0.1", _free_port(), preview, dotenv, workspace_root=ws, scratch_dir=tmp_path)
    port = srv.server_address[1]
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    try:
        base = f"http://127.0.0.1:{port}"
        st_empty, _ = _http(f"{base}/api/v2/papers/compile", {"dag_ids": [], "out_dir": str(tmp_path / "o0")})
        assert st_empty == 400

        st_ok, compiled = _http(
            f"{base}/api/v2/papers/compile",
            {"dag_ids": ["DER-01"], "out_dir": str(tmp_path / "o1")},
        )
        assert st_ok == 200
        assert len(compiled["sections"]) == 6
        assert compiled["gate_52_receipt"]["status"] == "PASS"

        def _ingest(idx: int) -> int:
            body = f"# Note {idx}\n"
            st, _ = _http(
                f"{base}/api/v2/ingest/source",
                {
                    "scheme": "url",
                    "identifier": f"doc-{idx}",
                    "uri": f"https://example.org/doc-{idx}",
                    "content": body,
                    "content_sha256": hashlib.sha256(body.encode("utf-8")).hexdigest(),
                    "attach_to": "DER-01",
                    "snapshot_revision": "rev-0001",
                },
            )
            return st

        with ThreadPoolExecutor(max_workers=2) as pool:
            statuses = list(pool.map(_ingest, (1, 2)))
        assert sorted(statuses) == [201, 409]

        # Negative-control: proposal_id path traversal rejected with 400
        st_trav_prop, _ = _http(f"{base}/api/v2/proposals/..%2FDER-01/verify", {})
        assert st_trav_prop == 400

        # Negative-control: strict typing & traversal/symlink rejection on /papers/compile
        for bad_compile in (
            {"dag_ids": ["DER-01"], "out_dir": False},
            {"dag_ids": ["DER-01"], "out_dir": 0},
            {"dag_ids": ["DER-01"], "out_dir": []},
            {"dag_ids": ["DER-01"], "out_dir": str(tmp_path / "ok_t"), "paper_id": True},
            {"dag_ids": ["DER-01"], "out_dir": str(tmp_path / "ok_t2"), "title": {"bad": 1}},
            {"dag_ids": ["DER-01"], "out_dir": "../../escaped_out_dir"},
        ):
            st_bad, _ = _http(f"{base}/api/v2/papers/compile", bad_compile)
            assert st_bad == 400, f"Expected 400 for {bad_compile!r}, got {st_bad}"

        # Negative-control: HTTP source_path and non-string ingest fields rejected with 400
        secret_file = tmp_path / "host_secret.txt"
        secret_file.write_text("SECRET", encoding="utf-8")
        st_src_path, _ = _http(
            f"{base}/api/v2/ingest/source",
            {"attach_to": "DER-01", "source_path": str(secret_file)},
        )
        assert st_src_path == 400

        st_bad_content, _ = _http(
            f"{base}/api/v2/ingest/source",
            {"attach_to": "DER-01", "content": False},
        )
        assert st_bad_content == 400

        st_bad_scheme, _ = _http(
            f"{base}/api/v2/ingest/source",
            {"attach_to": "DER-01", "content": "# ok\n", "scheme": True},
        )
        assert st_bad_scheme == 400

        # Negative-control: int snapshot_revision=1 after "rev-0001" already consumed -> 409
        st_int_after_str, _ = _http(
            f"{base}/api/v2/ingest/source",
            {
                "attach_to": "DER-01",
                "scheme": "url",
                "identifier": "doc-race",
                "uri": "https://example.org/doc-race",
                "content": "# Race\n",
                "snapshot_revision": 1,
            },
        )
        assert st_int_after_str == 409
    finally:
        srv.shutdown()
        srv.server_close()
        t.join(timeout=2.0)


def test_repo_get_proposal_blocks_path_traversal(tmp_path: Path) -> None:
    dag_v2 = tmp_path / "dag" / "v2"
    (dag_v2 / "proposals").mkdir(parents=True)
    (dag_v2 / "nodes").mkdir(parents=True)
    (dag_v2 / "nodes" / "DER-SECRET.json").write_text(
        json.dumps({"proposal_id": "DER-SECRET", "snapshot_revision": 1}),
        encoding="utf-8",
    )
    repo = InMemoryProposalAndLeaseRepo()
    repo.load_proposals_from_dir(dag_v2 / "proposals")
    res = repo.get_proposal("../nodes/DER-SECRET")
    assert res.is_err()
    assert res.error.http_status == 400


def test_ingest_preserves_snapshot_seq_in_proposal_record_and_blocks_symlink_out_dir(tmp_path: Path) -> None:
    from chat_api.domain.v2_models import IngestSourceRequest, PaperCompileRequest
    from chat_api.infrastructure.codex_papers_adapter import CodexPapersAdapter
    from chat_api.use_cases.papers_and_ingest import IngestExternalSourceUseCase

    ws = tmp_path / "ws"
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts"):
        (ws / "dag" / "v2" / sub).mkdir(parents=True, exist_ok=True)
    stmt = "Host claim."
    (ws / "dag" / "v2" / "manifest.json").write_text(
        json.dumps({"schema_version": "2.0.0", "snapshot_seq": 7, "snapshot_revision": "rev-0007"}),
        encoding="utf-8",
    )
    (ws / "dag" / "v2" / "nodes" / "DER-01.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "DER-01",
                "code": "D1",
                "title": "Demo Claim",
                "statement": stmt,
                "statement_sha256": _sha256_text(stmt),
                "bucket": "DERIVED",
                "status_detail": "RUST_VERIFIED",
                "layer": "1_CORE",
                "holds_on": ["S0_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )

    adapter = CodexPapersAdapter(workspace_root=ws, scratch_dir=tmp_path)
    repo = InMemoryProposalAndLeaseRepo()
    uc = IngestExternalSourceUseCase(adapter, repo)
    res = uc.execute(
        IngestSourceRequest(
            attach_to="DER-01",
            scheme="url",
            identifier="doc-seq",
            uri="https://example.org/doc-seq",
            content="# Seq 7\n",
            snapshot_revision="rev-0007",
        )
    )
    assert res.is_ok()
    pid = str(res.value["proposal_id"])
    stored = repo.get_proposal(pid)
    assert stored.is_ok()
    assert stored.value.snapshot_revision == 7

    # Verify symlink out_dir rejection
    outside = tmp_path / "outside_target"
    outside.mkdir()
    sym = tmp_path / "sym_out"
    try:
        os.symlink(outside, sym, target_is_directory=True)
        created_sym = True
    except OSError:
        created_sym = False

    if created_sym:
        comp_res = adapter.compile_from_dag(PaperCompileRequest(dag_ids=("DER-01",), out_dir=str(sym)))
        assert comp_res.is_err()
        assert comp_res.error.http_status == 400

    # Verify Windows drive-relative and root-relative out_dir rejection
    root_rel_res = adapter.compile_from_dag(PaperCompileRequest(dag_ids=("DER-01",), out_dir="\\escaped_root_rel"))
    assert root_rel_res.is_err()
    assert root_rel_res.error.http_status == 400
    if os.name == "nt":
        drive_rel_res = adapter.compile_from_dag(
            PaperCompileRequest(dag_ids=("DER-01",), out_dir="C:escaped_drive_rel")
        )
        assert drive_rel_res.is_err()
        assert drive_rel_res.error.http_status == 400


def test_repo_load_proposals_from_dir_skips_symlinks_and_invalid_ids(tmp_path: Path) -> None:
    pdir = tmp_path / "proposals"
    pdir.mkdir()
    outside = tmp_path / "outside"
    outside.mkdir()
    secret_file = outside / "SECRET.json"
    secret_file.write_text(
        json.dumps({"proposal_id": "PROP-SYM-SECRET", "snapshot_revision": 1}),
        encoding="utf-8",
    )
    (outside / "PROP-SUB-SECRET.json").write_text(
        json.dumps({"proposal_id": "PROP-SUB-SECRET", "snapshot_revision": 1}),
        encoding="utf-8",
    )
    (pdir / "BAD-ID.json").write_text(
        json.dumps({"proposal_id": "../evil", "snapshot_revision": 1}),
        encoding="utf-8",
    )
    (pdir / "PROP-VALID.json").write_text(
        json.dumps({"proposal_id": "PROP-VALID", "snapshot_revision": 1}),
        encoding="utf-8",
    )

    sym_file = pdir / "PROP-SYM-SECRET.json"
    sym_dir = pdir / "sym_sub"
    created_sym_file = False
    created_sym_dir = False
    try:
        os.symlink(secret_file, sym_file)
        created_sym_file = True
    except OSError:
        pass
    try:
        os.symlink(outside, sym_dir, target_is_directory=True)
        created_sym_dir = True
    except OSError:
        pass

    repo = InMemoryProposalAndLeaseRepo()
    loaded = repo.load_proposals_from_dir(pdir)
    assert loaded == 1
    assert repo.get_proposal("PROP-VALID").is_ok()
    assert repo.get_proposal("../evil").is_err()
    if created_sym_file:
        res_sym = repo.get_proposal("PROP-SYM-SECRET")
        assert res_sym.is_err()
        assert res_sym.error.http_status == 404
    if created_sym_dir:
        res_sub = repo.get_proposal("PROP-SUB-SECRET")
        assert res_sub.is_err()
        assert res_sub.error.http_status == 404


def test_p1_4_http_ingest_preserves_rights_disclosure_unplaced_and_fails_closed(tmp_path: Path) -> None:
    """P1 #4: HTTP /api/v2/ingest/source preserves rights_policy, disclosure_terms, work/edition/result, allow_unplaced."""
    ws = tmp_path / "ws_p1_4"
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts"):
        (ws / "dag" / "v2" / sub).mkdir(parents=True, exist_ok=True)
    preview = ws / "preview"
    preview.mkdir()
    (preview / "manifest.json").write_text(
        json.dumps({"git_revision": "rev-0001", "node_count": 0, "open_obligation_count": 0}),
        encoding="utf-8",
    )
    (preview / "claims.json").write_text("[]", encoding="utf-8")
    (preview / "atlas_sections.json").write_text("[]", encoding="utf-8")
    dotenv = ws / ".env"
    dotenv.write_text("", encoding="utf-8")
    (ws / "dag" / "v2" / "manifest.json").write_text(
        json.dumps({"schema_version": "2.0.0", "snapshot_seq": 1, "snapshot_revision": "rev-0001"}),
        encoding="utf-8",
    )

    srv = create_server("127.0.0.1", _free_port(), preview, dotenv, workspace_root=ws, scratch_dir=tmp_path)
    port = srv.server_address[1]
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    try:
        base = f"http://127.0.0.1:{port}"
        secret_body = "CONFIDENTIAL_RESTRICTED_DRAFT_BODY\n"
        st1, p1 = _http(
            f"{base}/api/v2/ingest/source",
            {
                "allow_unplaced": True,
                "scheme": "url",
                "identifier": "priv-work-1",
                "uri": "https://example.org/priv-1",
                "filename": "priv.md",
                "content": secret_body,
                "rights_policy": {
                    "prose_rights": "OPEN_LICENSE",
                    "code_rights": "OPEN_LICENSE",
                    "data_rights": "OPEN_LICENSE",
                    "disclosure_terms": "RESTRICTED",
                },
                "external_work": {
                    "work_id": "W-PRIV-1",
                    "title": "Private Draft",
                    "original_creators": ["Bob Author"],
                },
                "external_edition": {"edition_id": "ED-1", "version_or_commit": "v1"},
                "external_result": {
                    "result_id": "RES-1",
                    "pinpoint_citation": "Sec 2",
                    "result_creators": ["Bob Author"],
                    "title": "Private Result",
                },
                "local_contribution": {"role": "compares", "contributors": ["Reviewer A"]},
            },
        )
        assert st1 == 201, p1
        assert p1["storage_object"]["metadata_only"] is True
        node1 = p1["new_nodes"][0]
        assert "CONFIDENTIAL_RESTRICTED_DRAFT_BODY" not in node1["statement"]
        assert node1["rights_policy"]["disclosure_terms"] == "RESTRICTED"
        assert node1["external_attribution"]["work_id"] == "W-PRIV-1"
        assert node1["external_attribution"]["local_contribution_role"] == "compares"
        cas1 = (ws / p1["storage_object"]["storage_key"]).read_text(encoding="utf-8")
        assert "CONFIDENTIAL_RESTRICTED_DRAFT_BODY" not in cas1

        # Omitted rights_policy defaults fail-closed to metadata_only=True
        secret_default = "OMITTED_RIGHTS_MUST_BE_METADATA_ONLY\n"
        st2, p2 = _http(
            f"{base}/api/v2/ingest/source",
            {
                "allow_unplaced": True,
                "scheme": "url",
                "identifier": "omit-rights-1",
                "uri": "https://example.org/omit-1",
                "filename": "omit.md",
                "content": secret_default,
            },
        )
        assert st2 == 201, p2
        assert p2["storage_object"]["metadata_only"] is True
        assert "OMITTED_RIGHTS_MUST_BE_METADATA_ONLY" not in p2["new_nodes"][0]["statement"]
        cas2 = (ws / p2["storage_object"]["storage_key"]).read_text(encoding="utf-8")
        assert "OMITTED_RIGHTS_MUST_BE_METADATA_ONLY" not in cas2
    finally:
        srv.shutdown()
        srv.server_close()
        t.join(timeout=2.0)
