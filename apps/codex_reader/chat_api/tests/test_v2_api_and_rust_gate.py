"""Integration tests for all 12 /api/v2/* endpoints and real Rust dag_v2_gate verification."""

from __future__ import annotations

from datetime import datetime, timedelta, timezone
import hashlib
import http.client
import json
from pathlib import Path
import socket
import tempfile
import threading
import time
from urllib import error, request
from urllib.parse import quote

from chat_api.domain.v2_models import (
    ApiError,
    ApiErrorCode,
    ContextPacketRequest,
    ContextPacketResult,
    EdgeDetailV2,
    Err,
    GapsReport,
    GraphOverview,
    HybridSearchRequest,
    HybridSearchResult,
    LeaseClaimRequest,
    LeaseClaimResult,
    NodeDetailV2,
    Ok,
    PrerequisiteChainResult,
    ProposalEdgeInput,
    ProposalNodeInput,
    ProposalRecord,
    compute_doc_sha256,
)
from chat_api.entrypoints.server import create_server
from chat_api.infrastructure.dag_v2_store_adapter import ShardedDagV2ReadAdapter
from chat_api.infrastructure.lease_and_proposal_repo import InMemoryProposalAndLeaseRepo
from chat_api.infrastructure.rust_gate_adapter import SubprocessRustGateAdapter
from chat_api.use_cases.proposals_and_leases import VerifyProposalUseCase

REPO_ROOT = Path(__file__).resolve().parents[4]


def _sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _shard_path(root: Path, sub: str, identifier: str) -> Path:
    prefix = _sha256_hex(identifier.encode("utf-8"))[:2]
    stem = identifier.lower().replace("::", "__").replace(":", "__")
    return root / sub / prefix / f"{stem}.json"


def _build_synthetic_v2_repo(base: Path) -> tuple[Path, Path, Path]:
    """Create a minimal valid sharded dag/v2 store + taxonomy + preview dir for real dag_v2_gate."""
    v2_root = base / "dag" / "v2"
    tax_dir = base / "dag" / "taxonomy"
    preview_dir = base / "preview"
    for d in (v2_root / "indexes", v2_root / "receipts" / "gates", tax_dir, preview_dir):
        d.mkdir(parents=True, exist_ok=True)

    # Preview JSON for v1 compatibility in create_server
    (preview_dir / "manifest.json").write_text(
        json.dumps({"git_revision": "a" * 40, "node_count": 0, "open_obligation_count": 0}),
        encoding="utf-8",
    )
    (preview_dir / "claims.json").write_text("[]", encoding="utf-8")
    (preview_dir / "atlas_sections.json").write_text("[]", encoding="utf-8")

    # Taxonomy registries
    (tax_dir / "subject_systems.json").write_text(
        json.dumps(
            [
                {
                    "system": "MSC2020",
                    "domain": "Mathematics",
                    "label": "MSC 2020",
                    "url": "https://msc2020.org",
                    "code_pattern": "^[0-9]{2}[A-Z][0-9]{2}$",
                    "cross_domain_default_edge": "derives",
                },
                {
                    "system": "ATLA",
                    "domain": "Theology",
                    "label": "ATLA Religion",
                    "url": "https://atla.com",
                    "code_pattern": "^[A-Za-z0-9_]+$",
                    "cross_domain_default_edge": "motivates_bridge",
                },
            ]
        ),
        encoding="utf-8",
    )
    (tax_dir / "vocabulary.json").write_text(
        json.dumps(
            [
                {
                    "key": "automata",
                    "system": "MSC2020",
                    "code": "68Q45",
                    "label": "Automata",
                    "url": "https://msc2020.org",
                    "title_pattern": ".*",
                },
                {
                    "key": "systheo",
                    "system": "ATLA",
                    "code": "Systematic_Theology",
                    "label": "Systematic Theology",
                    "url": "https://atla.com",
                    "title_pattern": ".*",
                },
            ]
        ),
        encoding="utf-8",
    )

    # Lean file + receipt on disk inside synthetic repo root
    lean_rel = "lean4/DemoCore.lean"
    rec_rel = "dag/derivations/demo_rec.json"
    (base / "lean4").mkdir(parents=True, exist_ok=True)
    (base / "dag" / "derivations").mkdir(parents=True, exist_ok=True)
    lean_bytes = b"theorem demo_base : True := trivial\n"
    (base / lean_rel).write_bytes(lean_bytes)
    lean_sha = _sha256_hex(lean_bytes)
    (base / rec_rel).write_text(
        json.dumps(
            {
                "verified": True,
                "source": lean_rel,
                "source_sha256": lean_sha,
                "direct_imports": {},
                "import_closure": {},
                "allowed_axioms": ["propext", "Quot.sound"],
                "dependencies": {"demo_base": ["propext"]},
            }
        ),
        encoding="utf-8",
    )

    # Terms catalog + nodes
    (v2_root / "indexes" / "terms_catalog.json").write_text(
        json.dumps({"T_HOST": "OWE-01"}), encoding="utf-8"
    )
    (v2_root / "indexes" / "lean_inventory.json").write_text("{}", encoding="utf-8")
    (v2_root / "indexes" / "source_graphs_tfqm.json").write_text("{}", encoding="utf-8")

    s_owe = "Host terms on finite carrier."
    s_der1 = "Derived base theorem on finite carrier."
    s_der2 = "Follow-on theorem on finite carrier."
    s_the1 = "Theological bridge obligation."

    e_sup_1 = "EDGE::OWE-01::supplies_terms::DER-01"
    e_sup_2 = "EDGE::OWE-01::supplies_terms::DER-02"
    e_sup_3 = "EDGE::OWE-01::supplies_terms::THE-01"
    e_mot = "EDGE::DER-01::motivates_bridge::THE-01"

    def make_node(
        nid: str,
        bucket: str,
        status_detail: str,
        stmt: str,
        holds_on: list[str],
        defines_terms: list[str],
        subjects: list[dict[str, object]],
        out_ids: list[str],
        in_ids: list[str],
        artifacts: list[dict[str, object]],
        gate_status: str,
        reviewed_sha_override: str | None = None,
    ) -> dict[str, object]:
        stmt_sha = _sha256_hex(stmt.encode("utf-8"))
        return {
            "schema_version": "2.0.0",
            "id": nid,
            "code": nid,
            "title": f"Title {nid}",
            "statement": stmt,
            "statement_sha256": stmt_sha,
            "bucket": bucket,
            "status_detail": status_detail,
            "layer": "1_CORE",
            "holds_on": holds_on,
            "defines_terms": defines_terms,
            "subjects": subjects,
            "outgoing_edge_ids": out_ids,
            "incoming_edge_ids": in_ids,
            "artifacts": artifacts,
            "revision": 1,
            "gate_status": gate_status,
            "taxonomy_review": {
                "reviewed_statement_sha256": reviewed_sha_override or stmt_sha,
                "topic_review": "statement-reviewed",
                "slug": nid.lower(),
                "status": "CURRENT",
                "rationale": "Test node.",
            },
        }

    subj_math = [{"system": "MSC2020", "code": "68Q45", "key": "automata", "label": "Automata", "role": "primary"}]
    subj_the = [{"system": "ATLA", "code": "Systematic_Theology", "key": "systheo", "label": "Systematic Theology", "role": "primary"}]

    nodes = [
        make_node("OWE-01", "OWED", "SUPPLIED_HOST_TERMS", s_owe, ["T_HOST"], ["T_HOST"], subj_math, [e_sup_1, e_sup_2, e_sup_3], [], [], "OWED"),
        make_node(
            "DER-01",
            "DERIVED",
            "LEAN4_VERIFIED",
            s_der1,
            ["T_HOST"],
            [],
            subj_math,
            [e_mot],
            [e_sup_1],
            [{"kind": "lean_decl", "role": "primary_lean_proof", "module": "DemoCore", "file": lean_rel, "theorems": ["demo_base"], "receipt_path": rec_rel, "allowed_axioms": ["propext", "Quot.sound"], "source_sha256": lean_sha}],
            "APPROVED",
        ),
        make_node(
            "DER-02",
            "DERIVED",
            "LEAN4_VERIFIED",
            s_der2,
            ["T_HOST"],
            [],
            subj_math,
            [],
            [e_sup_2],
            [{"kind": "lean_decl", "role": "primary_lean_proof", "module": "DemoCore", "file": lean_rel, "theorems": ["demo_base"], "receipt_path": rec_rel, "allowed_axioms": ["propext", "Quot.sound"], "source_sha256": lean_sha}],
            "APPROVED",
        ),
        make_node(
            "THE-01",
            "OWED",
            "OPEN_PROOF_OBLIGATION",
            s_the1,
            ["T_HOST"],
            [],
            subj_the,
            [],
            [e_sup_3, e_mot],
            [{"kind": "local_disk", "role": "missing_doc", "path": "missing/file.md"}],
            "LEGACY_UNATTESTED",
            reviewed_sha_override="0" * 64,
        ),
    ]
    for n in nodes:
        p = _shard_path(v2_root, "nodes", str(n["id"]))
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(n, indent=2), encoding="utf-8")

    def make_doc(doc_id: str) -> dict[str, object]:
        doc: dict[str, object] = {
            "doc_id": doc_id,
            "title": "Approved host terms transfer",
            "rule_ids": ["RULE-01"],
            "terms_applied": ["T_HOST"],
            "rationale": "Transfers T_HOST cleanly.",
            "countermodels_and_excluded_scope": ["None on finite carrier."],
            "witness_locators": [
                {"kind": "local_disk", "role": "witness", "path": lean_rel, "content_sha256": lean_sha}
            ],
            "approval_status": "APPROVED",
            "reviewer_ref": "human:jeremy",
        }
        doc["doc_sha256"] = compute_doc_sha256(doc)
        return doc

    docs = [make_doc("DOC-SUP-1"), make_doc("DOC-SUP-2"), make_doc("DOC-SUP-3")]
    for d in docs:
        p = _shard_path(v2_root, "terms_docs", str(d["doc_id"]))
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(d, indent=2), encoding="utf-8")

    edges = [
        {"schema_version": "2.0.0", "edge_id": e_sup_1, "from_id": "OWE-01", "to_id": "DER-01", "kind": "supplies_terms", "is_deductive": True, "terms_applied": ["T_HOST"], "edge_terms_docs": ["DOC-SUP-1"], "gate_status": "APPROVED", "note": "sup 1"},
        {"schema_version": "2.0.0", "edge_id": e_sup_2, "from_id": "OWE-01", "to_id": "DER-02", "kind": "supplies_terms", "is_deductive": True, "terms_applied": ["T_HOST"], "edge_terms_docs": ["DOC-SUP-2"], "gate_status": "APPROVED", "note": "sup 2"},
        {"schema_version": "2.0.0", "edge_id": e_sup_3, "from_id": "OWE-01", "to_id": "THE-01", "kind": "supplies_terms", "is_deductive": True, "terms_applied": ["T_HOST"], "edge_terms_docs": ["DOC-SUP-3"], "gate_status": "APPROVED", "note": "sup 3"},
        {"schema_version": "2.0.0", "edge_id": e_mot, "from_id": "DER-01", "to_id": "THE-01", "kind": "motivates_bridge", "is_deductive": False, "terms_applied": [], "edge_terms_docs": [], "gate_status": "LEGACY_UNATTESTED", "note": "bridge"},
    ]
    for e in edges:
        p = _shard_path(v2_root, "edges", str(e["edge_id"]))
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(e, indent=2), encoding="utf-8")

    manifest = {
        "schema_version": "2.0.0",
        "title": "Synthetic Test DAG v2",
        "description": "Synthetic test store",
        "migrated_from_v1_sha256": "0" * 64,
        "snapshot_seq": 5,
        "sharding_spec": {"algorithm": "sha256_prefix", "prefix_hex_chars": 2, "max_stem_chars": 80, "colon_replacement": "__"},
        "buckets": {},
        "claim_hygiene_scope": {
            "supports": "synthetic test",
            "does_not_support": "general claim",
            "narrowest_defensible_claim": "synthetic test",
            "next_test_needed": "none",
        },
        "review_checkpoints": [],
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "source_graphs_ref": "indexes/source_graphs_tfqm.json",
        "terms_catalog_ref": "indexes/terms_catalog.json",
        "lean_inventory_ref": "indexes/lean_inventory.json",
        "counts": {
            "nodes": len(nodes),
            "edges": len(edges),
            "terms_docs": len(docs),
            "terms_catalog": 1,
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    }
    (v2_root / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    return v2_root, preview_dir, base / ".env"


def _http_json(url: str, method: str = "GET", body: dict[str, object] | None = None) -> tuple[int, dict[str, object]]:
    data = json.dumps(body).encode("utf-8") if body is not None else None
    headers = {"Content-Type": "application/json"} if data is not None else {}
    req = request.Request(url, data=data, method=method, headers=headers)
    try:
        with request.urlopen(req, timeout=30) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except error.HTTPError as exc:
        return exc.code, json.loads(exc.read().decode("utf-8"))


def test_all_12_v2_endpoints_and_sovereign_rust_gate_end_to_end() -> None:
    dag_bin = REPO_ROOT / "code" / "rust" / "target" / "debug" / "dag_v2_gate.exe"
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        v2_root, preview_dir, dotenv_path = _build_synthetic_v2_repo(base)
        server = create_server(
            "127.0.0.1",
            0,
            preview_dir=preview_dir,
            dotenv_path=dotenv_path,
            v2_root=v2_root,
            repo_root=base,
            binary_path=dag_bin if dag_bin.is_file() else None,
            scratch_dir=base / "scratch",
        )
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{port}"

            # Preserve v1 health & providers
            st, h = _http_json(f"{url}/api/health")
            assert st == 200 and h["status"] == "ok"
            st, p = _http_json(f"{url}/api/providers")
            assert st == 200 and len(p["providers"]) >= 1

            # 1. GET /api/v2/graph/overview
            st, ov = _http_json(f"{url}/api/v2/graph/overview")
            assert st == 200
            assert ov["snapshot_seq"] == 5
            assert ov["total_nodes"] == 4
            assert ov["total_edges"] == 4

            # 2. GET /api/v2/nodes/:id
            st, nd = _http_json(f"{url}/api/v2/nodes/DER-01")
            assert st == 200
            assert nd["node"]["id"] == "DER-01"
            assert len(nd["incoming_edges"]) == 1

            # 3. GET /api/v2/edges/:edgeId
            eid_q = quote("EDGE::OWE-01::supplies_terms::DER-01", safe="")
            st, ed = _http_json(f"{url}/api/v2/edges/{eid_q}")
            assert st == 200
            assert ed["edge"]["edge_id"] == "EDGE::OWE-01::supplies_terms::DER-01"
            assert len(ed["edge_terms_docs"]) == 1

            # 4. GET /api/v2/nodes/:id/chain (deductive vs motivates_bridge)
            st, ch_ded = _http_json(f"{url}/api/v2/nodes/THE-01/chain")
            assert st == 200
            assert ch_ded["prerequisiteChain"] == ["OWE-01", "THE-01"]
            assert ch_ded["requires"] == ["OWE-01"]
            assert len(ch_ded["motivates_bridges"]) == 1

            st, ch_all = _http_json(f"{url}/api/v2/nodes/THE-01/chain?include_non_deductive=true")
            assert st == 200
            assert "DER-01" in ch_all["prerequisiteChain"]

            # 5. POST /api/v2/search/hybrid (pre-LIMIT subject_filter)
            st, sr = _http_json(
                f"{url}/api/v2/search/hybrid",
                method="POST",
                body={"query": "bridge", "subject_filter": "ATLA:Systematic_Theology", "limit": 5},
            )
            assert st == 200
            assert [hit["id"] for hit in sr["hits"]] == ["THE-01"]

            # 6. POST /api/v2/packets/build
            st, pkt = _http_json(
                f"{url}/api/v2/packets/build",
                method="POST",
                body={"question": "finite carrier", "token_budget": 180},
            )
            assert st == 200
            assert pkt["estimated_tokens_used"] <= 180
            assert "omitted_count" in pkt

            # 7. GET /api/v2/gaps
            st, gaps = _http_json(f"{url}/api/v2/gaps")
            assert st == 200
            assert gaps["counts"]["owed_nodes"] >= 1
            assert gaps["counts"]["broken_locators"] == 1
            assert gaps["counts"]["stale_statement_reviews"] == 1

            # 11. POST /api/v2/leases/claim + 409 LEASE_CONFLICT
            st, lease1 = _http_json(
                f"{url}/api/v2/leases/claim",
                method="POST",
                body={"claim_id": "THE-01", "snapshot_revision": 5, "holder_id": "agent-alpha", "queue_kind": "Q4"},
            )
            assert st == 200 and lease1["acquired"] is True
            st, lease_conflict = _http_json(
                f"{url}/api/v2/leases/claim",
                method="POST",
                body={"claim_id": "THE-01", "snapshot_revision": 5, "holder_id": "agent-beta", "queue_kind": "Q4"},
            )
            assert st == 409 and lease_conflict["error"] == "LEASE_CONFLICT"

            # 8. POST /api/v2/proposals/node (AuthorityEffect: None + 409 stale snapshot_revision)
            st, stale_prop = _http_json(
                f"{url}/api/v2/proposals/node",
                method="POST",
                body={
                    "snapshot_revision": 999,
                    "node": {"id": "OWE-99", "title": "Stale", "statement": "Stale rev."},
                },
            )
            assert st == 409 and stale_prop["error"] == "OPTIMISTIC_CONCURRENCY_MISMATCH"

            st, node_prop = _http_json(
                f"{url}/api/v2/proposals/node",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "agent-alpha",
                    "node": {
                        "id": "THE-02",
                        "title": "Candidate Theology Node",
                        "statement": "Staged candidate only.",
                        "bucket": "DERIVED",  # Must be forced to OWED / QUARANTINED_UNVERIFIED!
                    },
                },
            )
            assert st == 201
            assert node_prop["gate_status"] == "QUARANTINED_UNVERIFIED"
            assert node_prop["authority_effect"] == "None"
            assert node_prop["payload"]["nodes"][0]["bucket"] == "OWED"
            assert node_prop["payload"]["nodes"][0]["gate_status"] == "QUARANTINED_UNVERIFIED"

            # 9 + 10 Negative Control: Edge proposal with empty edge_terms_docs[] -> dag_v2_gate BLOCKED (422)
            st, bad_edge_prop = _http_json(
                f"{url}/api/v2/proposals/edge",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "edge": {
                        "from_id": "DER-01",
                        "to_id": "DER-02",
                        "kind": "derives",
                        "note": "Missing edge_terms_docs",
                    },
                    "terms_docs": [],
                },
            )
            assert st == 201 and bad_edge_prop["gate_status"] == "QUARANTINED_UNVERIFIED"

            st, bad_ver = _http_json(
                f"{url}/api/v2/proposals/{bad_edge_prop['proposal_id']}/verify",
                method="POST",
                body={},
            )
            assert st == 422
            assert bad_ver["error"] == "GATE_BLOCKED"
            assert bad_ver["details"]["gate_receipt"]["status"] == "BLOCKED"

            # 9 + 10 Positive Control: Valid edge proposal with APPROVED EdgeTermsDoc -> dag_v2_gate PASS (200)
            lean_sha_val = _sha256_hex((base / "lean4" / "DemoCore.lean").read_bytes())
            valid_doc: dict[str, object] = {
                "doc_id": "DOC-NEW-1",
                "title": "Valid derivation witness",
                "rule_ids": ["RULE-01"],
                "terms_applied": ["T_HOST"],
                "rationale": "DER-01 implies DER-02 under T_HOST.",
                "countermodels_and_excluded_scope": ["Infinite carrier excluded."],
                "witness_locators": [
                    {"kind": "local_disk", "role": "witness", "path": "lean4/DemoCore.lean", "content_sha256": lean_sha_val}
                ],
                "approval_status": "APPROVED",
                "reviewer_ref": "human:jeremy",
            }
            valid_doc["doc_sha256"] = compute_doc_sha256(valid_doc)
            st, good_edge_prop = _http_json(
                f"{url}/api/v2/proposals/edge",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "human:jeremy",
                    "edge": {
                        "from_id": "DER-01",
                        "to_id": "DER-02",
                        "kind": "derives",
                        "terms_applied": ["T_HOST"],
                        "edge_terms_docs": ["DOC-NEW-1"],
                        "gate_status": "APPROVED",
                        "note": "Verified derivation step",
                    },
                    "terms_docs": [valid_doc],
                },
            )
            assert st == 201 and good_edge_prop["gate_status"] == "QUARANTINED_UNVERIFIED"
            assert good_edge_prop["payload"]["edges"][0]["gate_status"] == "QUARANTINED_UNVERIFIED"
            assert good_edge_prop["authority_effect"] == "None"

            st, good_ver = _http_json(
                f"{url}/api/v2/proposals/{good_edge_prop['proposal_id']}/verify",
                method="POST",
                body={},
            )
            failed_checks = [
                c
                for c in (good_ver.get("details", {}).get("gate_receipt", {}).get("checks") or [])
                if not c.get("passed")
            ]
            assert st == 200, f"failed_checks={failed_checks} full={good_ver}"
            assert good_ver["gate_status"] == "APPROVED"
            assert good_ver["gate_receipt"]["status"] == "PASS"

            # 9 + 10 Unspoofed edge proposal (omitting edge.gate_status) passes verify when terms_docs APPROVED
            st, clean_edge_prop = _http_json(
                f"{url}/api/v2/proposals/edge",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "human:jeremy",
                    "edge": {
                        "from_id": "DER-01",
                        "to_id": "DER-02",
                        "kind": "derives",
                        "terms_applied": ["T_HOST"],
                        "edge_terms_docs": ["DOC-NEW-1"],
                        "note": "Unspoofed quarantined edge",
                    },
                    "terms_docs": [valid_doc],
                },
            )
            assert st == 201
            assert clean_edge_prop["payload"]["edges"][0]["gate_status"] == "QUARANTINED_UNVERIFIED"
            st, clean_ver = _http_json(
                f"{url}/api/v2/proposals/{clean_edge_prop['proposal_id']}/verify",
                method="POST",
                body={},
            )
            assert st == 200, clean_ver
            assert clean_ver["gate_status"] == "APPROVED"
            assert clean_ver["gate_receipt"]["status"] == "PASS"

            # Negative control: edge omitting gate_status with PENDING doc -> 422 GATE_BLOCKED
            pending_doc = dict(valid_doc)
            pending_doc["doc_id"] = "DOC-PEND-1"
            pending_doc["approval_status"] = "PENDING"
            pending_doc["doc_sha256"] = compute_doc_sha256(pending_doc)
            st, pend_edge_prop = _http_json(
                f"{url}/api/v2/proposals/edge",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "edge": {
                        "from_id": "DER-01",
                        "to_id": "DER-02",
                        "kind": "derives",
                        "terms_applied": ["T_HOST"],
                        "edge_terms_docs": ["DOC-PEND-1"],
                        "note": "Pending doc edge",
                    },
                    "terms_docs": [pending_doc],
                },
            )
            assert st == 201
            st, pend_ver = _http_json(
                f"{url}/api/v2/proposals/{pend_edge_prop['proposal_id']}/verify",
                method="POST",
                body={},
            )
            assert st == 422 and pend_ver["error"] == "GATE_BLOCKED"

            # 12. POST /api/v2/chat (SSE grounded stream)
            chat_req = request.Request(
                f"{url}/api/v2/chat",
                data=json.dumps({"query": "DER-01", "provider": "local_index"}).encode("utf-8"),
                method="POST",
                headers={"Content-Type": "application/json"},
            )
            with request.urlopen(chat_req, timeout=15) as resp:
                assert resp.status == 200
                sse_body = resp.read().decode("utf-8")
            assert '"type": "META"' in sse_body
            assert '"type": "FINAL_RESPONSE"' in sse_body
            assert '"type": "DONE"' in sse_body

            # Verify-time stale snapshot_revision negative control directly through VerifyProposalUseCase
            repo = InMemoryProposalAndLeaseRepo()
            gate = SubprocessRustGateAdapter(
                v2_root=v2_root,
                repo_root=base,
                binary_path=dag_bin if dag_bin.is_file() else None,
                scratch_dir=base / "scratch",
            )
            stale_payload = dict(good_edge_prop["payload"])
            stale_payload["snapshot_revision"] = 4
            repo.save_proposal(
                ProposalRecord(
                    proposal_id="PROP-STALE-VERIFY",
                    snapshot_revision=4,
                    target_kind="edge",
                    actor_ref="test",
                    gate_status="QUARANTINED_UNVERIFIED",
                    payload=stale_payload,
                )
            )
            occ_res = VerifyProposalUseCase(repo, gate).execute("PROP-STALE-VERIFY")
            assert occ_res.is_err()
            assert occ_res.error.code == ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH
            assert occ_res.error.http_status == 409
        finally:
            server.shutdown()
            server.server_close()


def test_lease_enforcement_no_bypass_and_deterministic_ttl_expiry() -> None:
    dag_bin = REPO_ROOT / "code" / "rust" / "target" / "debug" / "dag_v2_gate.exe"
    now = [datetime(2026, 11, 25, 12, 0, 0, tzinfo=timezone.utc)]

    def _clock() -> datetime:
        return now[0]

    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        v2_root, preview_dir, dotenv_path = _build_synthetic_v2_repo(base)
        server = create_server(
            "127.0.0.1",
            0,
            preview_dir=preview_dir,
            dotenv_path=dotenv_path,
            v2_root=v2_root,
            repo_root=base,
            binary_path=dag_bin if dag_bin.is_file() else None,
            scratch_dir=base / "scratch",
            clock=_clock,
        )
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{port}"
            st, l_res = _http_json(
                f"{url}/api/v2/leases/claim",
                method="POST",
                body={
                    "claim_id": "THE-01",
                    "snapshot_revision": 5,
                    "holder_id": "agent-alpha",
                    "ttl_seconds": 30,
                },
            )
            assert st == 200 and l_res["acquired"] is True
            token_a = str(l_res["lease_token"])

            # Tokenless bypass rejected on node proposal (even with spoofed actor_ref)
            st, b_node = _http_json(
                f"{url}/api/v2/proposals/node",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "agent-alpha",
                    "node": {"id": "THE-01", "title": "Bypass", "statement": "No token"},
                },
            )
            assert st == 409 and b_node["error"] == "LEASE_CONFLICT"

            # Tokenless bypass rejected on edge proposal when THE-01 is to_id OR from_id
            st, b_edge_to = _http_json(
                f"{url}/api/v2/proposals/edge",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "edge": {"from_id": "DER-01", "to_id": "THE-01", "kind": "derives", "note": "to leased"},
                    "terms_docs": [],
                },
            )
            assert st == 409 and b_edge_to["error"] == "LEASE_CONFLICT"

            st, b_edge_from = _http_json(
                f"{url}/api/v2/proposals/edge",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "edge": {"from_id": "THE-01", "to_id": "DER-02", "kind": "derives", "note": "from leased"},
                    "terms_docs": [],
                },
            )
            assert st == 409 and b_edge_from["error"] == "LEASE_CONFLICT"

            # Valid lease_token succeeds for node and edge proposals
            st, ok_node = _http_json(
                f"{url}/api/v2/proposals/node",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "agent-alpha",
                    "lease_token": token_a,
                    "node": {"id": "THE-01", "title": "Leased edit", "statement": "Valid token"},
                },
            )
            assert st == 201
            st, ok_edge = _http_json(
                f"{url}/api/v2/proposals/edge",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "agent-alpha",
                    "lease_token": token_a,
                    "edge": {"from_id": "THE-01", "to_id": "DER-02", "kind": "derives", "note": "valid leased edge"},
                    "terms_docs": [],
                },
            )
            assert st == 201

            # Advance deterministic clock past TTL (30s + 1s)
            now[0] = now[0] + timedelta(seconds=31)

            # Stale lease_token still fails 409 LEASE_CONFLICT
            st, stale_tok = _http_json(
                f"{url}/api/v2/proposals/node",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "lease_token": token_a,
                    "node": {"id": "THE-01", "title": "Expired", "statement": "Expired token"},
                },
            )
            assert st == 409 and stale_tok["error"] == "LEASE_CONFLICT"

            # Agent B can now acquire lease after expiry
            st, l_beta = _http_json(
                f"{url}/api/v2/leases/claim",
                method="POST",
                body={
                    "claim_id": "THE-01",
                    "snapshot_revision": 5,
                    "holder_id": "agent-beta",
                    "ttl_seconds": 60,
                },
            )
            assert st == 200 and l_beta["acquired"] is True and l_beta["holder_id"] == "agent-beta"
        finally:
            server.shutdown()
            server.server_close()


def test_path_containment_extended_locators_strict_int_payload_limit_and_vo_equality() -> None:
    dag_bin = REPO_ROOT / "code" / "rust" / "target" / "debug" / "dag_v2_gate.exe"
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        v2_root, preview_dir, dotenv_path = _build_synthetic_v2_repo(base)

        # Add node with escaping paths + rust_check, and edge with broken witness_locators
        escape_node = {
            "schema_version": "2.0.0",
            "id": "ESC-01",
            "code": "ESC-01",
            "title": "Escape Locator Node",
            "statement": "Tests containment.",
            "statement_sha256": _sha256_hex(b"Tests containment."),
            "bucket": "OWED",
            "status_detail": "OPEN_PROOF_OBLIGATION",
            "layer": "1_CORE",
            "holds_on": [],
            "defines_terms": [],
            "subjects": [],
            "outgoing_edge_ids": [],
            "incoming_edge_ids": [],
            "artifacts": [
                {"kind": "local_disk", "role": "doc", "path": "../../escape.txt"},
                {"kind": "local_disk", "role": "doc", "path": "C:/Windows/System32/drivers/etc/hosts"},
                {
                    "kind": "rust_check",
                    "role": "check",
                    "crate": "checks_g03",
                    "target": "dag_v2_gate",
                    "receipt_path": "missing_rust_receipt.json",
                },
            ],
            "revision": 1,
            "gate_status": "OWED",
        }
        p_esc = _shard_path(v2_root, "nodes", "ESC-01")
        p_esc.parent.mkdir(parents=True, exist_ok=True)
        p_esc.write_text(json.dumps(escape_node), encoding="utf-8")

        witness_doc: dict[str, object] = {
            "doc_id": "DOC-BAD-WITNESS",
            "title": "Broken witness",
            "rule_ids": ["R1"],
            "terms_applied": ["T_HOST"],
            "rationale": "Test witness check.",
            "countermodels_and_excluded_scope": [],
            "witness_locators": [
                {"kind": "local_disk", "role": "witness", "path": "missing/witness.md"},
                {"kind": "local_disk", "role": "witness", "path": "../outside.md"},
            ],
            "approval_status": "APPROVED",
            "reviewer_ref": "human:jeremy",
        }
        witness_doc["doc_sha256"] = compute_doc_sha256(witness_doc)
        p_wdoc = _shard_path(v2_root, "terms_docs", "DOC-BAD-WITNESS")
        p_wdoc.parent.mkdir(parents=True, exist_ok=True)
        p_wdoc.write_text(json.dumps(witness_doc), encoding="utf-8")
        bad_w_edge = {
            "schema_version": "2.0.0",
            "edge_id": "EDGE::OWE-01::derives::ESC-01",
            "from_id": "OWE-01",
            "to_id": "ESC-01",
            "kind": "derives",
            "is_deductive": True,
            "terms_applied": ["T_HOST"],
            "edge_terms_docs": ["DOC-BAD-WITNESS"],
            "gate_status": "APPROVED",
            "note": "broken witness test",
        }
        p_we = _shard_path(v2_root, "edges", str(bad_w_edge["edge_id"]))
        p_we.parent.mkdir(parents=True, exist_ok=True)
        p_we.write_text(json.dumps(bad_w_edge), encoding="utf-8")

        reader = ShardedDagV2ReadAdapter(v2_root=v2_root, repo_root=base)
        gaps_res = reader.get_gaps(limit=100)
        assert gaps_res.is_ok()
        broken = gaps_res.value.broken_locators
        outside_hits = [b for b in broken if b.get("reason") == "PATH_OUTSIDE_REPO_ROOT"]
        assert len(outside_hits) == 3  # 2 on ESC-01 + 1 on DOC-BAD-WITNESS
        assert any(b.get("kind") == "rust_check" and b.get("path") == "missing_rust_receipt.json" for b in broken)
        assert any(b.get("edge_id") == "EDGE::OWE-01::derives::ESC-01" and b.get("path") == "missing/witness.md" for b in broken)

        server = create_server(
            "127.0.0.1",
            0,
            preview_dir=preview_dir,
            dotenv_path=dotenv_path,
            v2_root=v2_root,
            repo_root=base,
            binary_path=dag_bin if dag_bin.is_file() else None,
            scratch_dir=base / "scratch",
        )
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{port}"
            for endpoint, payload in (
                ("/api/v2/search/hybrid", {"query": "x", "limit": "abc"}),
                ("/api/v2/search/hybrid", {"query": "x", "limit": True}),
                ("/api/v2/search/hybrid", {"query": "x", "limit": 1.5}),
                ("/api/v2/search/hybrid", {"query": "x", "snapshot_revision": "5"}),
                ("/api/v2/packets/build", {"question": "x", "token_budget": False}),
                ("/api/v2/leases/claim", {"claim_id": "THE-01", "snapshot_revision": 5, "holder_id": "a", "ttl_seconds": True}),
                ("/api/v2/proposals/node", {"snapshot_revision": 5, "node": {"id": "N1", "title": "T", "statement": "S", "revision": "bad"}}),
                ("/api/v2/proposals/node", {"snapshot_revision": 5, "node": {"id": "N1", "title": "T", "statement": "S", "revision": True}}),
                ("/api/v2/proposals/node", {"snapshot_revision": 5, "node": "not-a-dict"}),
                ("/api/v2/proposals/node", {"snapshot_revision": 5, "node": {"id": "N1", "title": "T", "statement": "S", "holds_on": 123}}),
                ("/api/v2/proposals/node", {"snapshot_revision": 5, "node": {"id": "N1", "title": "T", "statement": "S", "holds_on": "bad"}}),
                ("/api/v2/proposals/node", {"snapshot_revision": 5, "node": {"id": "N1", "title": "T", "statement": "S", "defines_terms": True}}),
                ("/api/v2/proposals/node", {"snapshot_revision": 5, "node": {"id": "N1", "title": "T", "statement": "S", "artifacts": {}}}),
                ("/api/v2/proposals/edge", {"snapshot_revision": 5, "edge": "not-a-dict"}),
                ("/api/v2/proposals/edge", {"snapshot_revision": 5, "edge": {"from_id": "DER-01", "to_id": "DER-02", "note": "n"}, "terms_docs": "bad"}),
                ("/api/v2/proposals/edge", {"snapshot_revision": 5, "edge": {"from_id": "DER-01", "to_id": "DER-02", "note": "n", "edge_terms_docs": 123}}),
                ("/api/v2/proposals/edge", {"snapshot_revision": 5, "edge": {"from_id": "DER-01", "to_id": "DER-02", "note": "n", "edge_terms_docs": "bad"}, "terms_docs": []}),
                ("/api/v2/proposals/edge", {"snapshot_revision": 5, "edge": {"from_id": "DER-01", "to_id": "DER-02", "note": "n", "terms_applied": 123}, "terms_docs": []}),
                ("/api/v2/proposals/edge", {"snapshot_revision": 5, "edge": {"from_id": "DER-01", "to_id": "DER-02", "note": "n", "terms_applied": {}}, "terms_docs": []}),
                ("/api/v2/chat", {"query": "DER-01", "history": 123}),
                ("/api/v2/chat", {"query": "DER-01", "history": "bad"}),
                ("/api/v2/chat", {"query": "DER-01", "history": [123]}),
            ):
                st, err_body = _http_json(f"{url}{endpoint}", method="POST", body=payload)
                assert st == 400 and err_body["error"] == "VALIDATION_ERROR", (endpoint, payload, st, err_body)

            st, err_q = _http_json(f"{url}/api/v2/gaps?limit=abc")
            assert st == 400 and err_q["error"] == "VALIDATION_ERROR"

            # Raw HTTP checks for invalid Content-Length and > max_bytes 413 PAYLOAD_TOO_LARGE
            conn = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
            try:
                conn.request("POST", "/api/v2/search/hybrid", body=b"{}", headers={"Content-Length": "abc"})
                resp = conn.getresponse()
                body_bytes = resp.read()
                assert resp.status == 400
                assert json.loads(body_bytes)["error"] == "VALIDATION_ERROR"
            finally:
                conn.close()

            conn2 = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
            try:
                oversized = b'{"query":"' + (b"a" * 131_200) + b'"}'
                conn2.request("POST", "/api/v2/chat", body=oversized, headers={"Content-Type": "application/json", "Content-Length": str(len(oversized))})
                resp2 = conn2.getresponse()
                body2 = resp2.read()
                assert resp2.status == 413
                assert json.loads(body2)["error"] == "PAYLOAD_TOO_LARGE"
            finally:
                conn2.close()
        finally:
            server.shutdown()
            server.server_close()

    # Exact-type equality across all 17 dataclass value objects in v2_models.py
    samples = [
        Ok(1),
        Err("e"),
        ApiError(ApiErrorCode.VALIDATION_ERROR, "m", 400),
        GraphOverview("2.0.0", 1, 0, 0, {}, {}, (), (), ()),
        NodeDetailV2(1, {}, (), (), None),
        EdgeDetailV2(1, {}, (), None, None, None),
        PrerequisiteChainResult(1, "DER-01", False, (), (), (), (), ()),
        HybridSearchRequest("q"),
        HybridSearchResult(1, "q", None, None, ()),
        ContextPacketRequest("q"),
        ContextPacketResult(1, "q", 3000, 48, "m", "COMPLETE_WITHIN_BUDGET", (), (), (), 0, ()),
        GapsReport(1, (), (), (), (), (), {}),
        ProposalNodeInput({}, 1),
        ProposalEdgeInput({}, (), 1),
        ProposalRecord("p", 1, "node", None, "QUARANTINED_UNVERIFIED", {}),
        LeaseClaimRequest("c", 1, "h"),
        LeaseClaimResult(True, "c", 1, "h", "t", "curation", "2026-11-25T00:00:00Z"),
    ]
    for obj in samples:
        sub_cls = type(f"Sub{type(obj).__name__}", (type(obj),), {})
        sub_obj = sub_cls(**obj.__dict__)
        assert obj == obj
        assert obj != sub_obj
        assert sub_obj != obj


def test_e2e_public_contract_alignments_proposals_search_gaps_and_leases() -> None:
    dag_bin = REPO_ROOT / "code" / "rust" / "target" / "debug" / "dag_v2_gate.exe"
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        v2_root, preview_dir, dotenv_path = _build_synthetic_v2_repo(base)

        # Seed a pre-existing staged proposal in dag/v2/proposals/sub/PROP-DISK-01.json
        lean_sha_val = _sha256_hex((base / "lean4" / "DemoCore.lean").read_bytes())
        disk_doc: dict[str, object] = {
            "doc_id": "DOC-DISK-1",
            "title": "Disk staged proposal witness",
            "rule_ids": ["RULE-01"],
            "terms_applied": ["T_HOST"],
            "rationale": "DER-01 implies DER-02 on finite carrier.",
            "countermodels_and_excluded_scope": ["None."],
            "witness_locators": [
                {"kind": "local_disk", "role": "witness", "path": "lean4/DemoCore.lean", "content_sha256": lean_sha_val}
            ],
            "approval_status": "APPROVED",
            "reviewer_ref": "human:jeremy",
        }
        disk_doc["doc_sha256"] = compute_doc_sha256(disk_doc)
        der01_path = _shard_path(v2_root, "nodes", "DER-01")
        der02_path = _shard_path(v2_root, "nodes", "DER-02")
        der01_node = json.loads(der01_path.read_text(encoding="utf-8"))
        der02_node = json.loads(der02_path.read_text(encoding="utf-8"))
        disk_eid = "EDGE::DER-01::derives::DER-02"
        der01_node["outgoing_edge_ids"] = [*der01_node["outgoing_edge_ids"], disk_eid]
        der02_node["incoming_edge_ids"] = [*der02_node["incoming_edge_ids"], disk_eid]
        disk_prop = {
            "schema_version": "2.0.0",
            "proposal_id": "PROP-DISK-01",
            "snapshot_revision": 5,
            "actor_ref": "agent:disk",
            "target_kind": "subgraph",
            "gate_status": "PENDING",
            "nodes": [der01_node, der02_node],
            "edges": [
                {
                    "schema_version": "2.0.0",
                    "edge_id": disk_eid,
                    "from_id": "DER-01",
                    "to_id": "DER-02",
                    "kind": "derives",
                    "is_deductive": True,
                    "terms_applied": ["T_HOST"],
                    "edge_terms_docs": [disk_doc],
                    "gate_status": "APPROVED",
                    "note": "Disk staged edge",
                }
            ],
            "terms_docs": [],
        }
        disk_prop_path = v2_root / "proposals" / "nested" / "PROP-DISK-01.json"
        disk_prop_path.parent.mkdir(parents=True, exist_ok=True)
        disk_prop_path.write_text(json.dumps(disk_prop), encoding="utf-8")

        server = create_server(
            "127.0.0.1",
            0,
            preview_dir=preview_dir,
            dotenv_path=dotenv_path,
            v2_root=v2_root,
            binary_path=dag_bin if dag_bin.is_file() else None,
            scratch_dir=base / "scratch",
            workspace_root=base,
        )
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{port}"

            # 1. Pre-existing disk proposal is discoverable & verifiable via /verify
            st, ver = _http_json(f"{url}/api/v2/proposals/PROP-DISK-01/verify", method="POST", body={})
            assert st == 200, ver
            assert ver["authority_effect"] == "None"
            assert ver["gate_status"] == "APPROVED"

            # 2. /api/v2/search/hybrid exposes snapshot_version, hits[].claim_id, flat subject codes, and "subject" alias
            st, sr = _http_json(
                f"{url}/api/v2/search/hybrid",
                method="POST",
                body={"query": "bridge", "subject": "Systematic_Theology", "limit": 5},
            )
            assert st == 200, sr
            assert isinstance(sr.get("snapshot_version"), str) and sr["snapshot_version"].strip()
            assert sr["hits"][0]["claim_id"] == "THE-01"
            assert sr["hits"][0]["snapshot_version"] == sr["snapshot_version"]
            assert "Systematic_Theology" in sr["hits"][0]["subjects"]
            assert "ATLA:Systematic_Theology" in sr["hits"][0]["subjects"]

            # 3. /api/v2/gaps exposes snapshot_version and gaps[] with gap_kind/target_id/detail
            st, gaps = _http_json(f"{url}/api/v2/gaps")
            assert st == 200, gaps
            assert isinstance(gaps.get("snapshot_version"), str) and gaps["snapshot_version"].strip()
            assert isinstance(gaps.get("gaps"), list) and len(gaps["gaps"]) >= 1
            assert any(g["target_id"] == "THE-01" and g["gap_kind"] == "STALE_STATEMENT_SHA" for g in gaps["gaps"])

            # 4. /api/v2/leases/claim accepts canonical target_id/queue/agent_id without snapshot_revision
            st, lease = _http_json(
                f"{url}/api/v2/leases/claim",
                method="POST",
                body={"target_id": "THE-01", "queue": "Q4", "agent_id": "worker-e2e", "ttl_seconds": 120},
            )
            assert st == 200, lease
            assert lease["target_id"] == "THE-01"
            assert lease["queue"] == "Q4"
            assert lease["agent_id"] == "worker-e2e"
            assert isinstance(lease.get("lease_id"), str) and lease["lease_id"].strip()
            assert isinstance(lease.get("snapshot_revision"), str) and lease["snapshot_revision"].strip()

            # Strict type validation on canonical lease aliases
            for bad_body in (
                {"target_id": 123, "queue": "Q4", "agent_id": "worker-e2e"},
                {"target_id": "THE-01", "queue": True, "agent_id": "worker-e2e"},
                {"target_id": "THE-01", "queue": "Q4", "agent_id": ["worker-e2e"]},
            ):
                st, err_b = _http_json(f"{url}/api/v2/leases/claim", method="POST", body=bad_body)
                assert st == 400 and err_b["error"] == "VALIDATION_ERROR", (bad_body, st, err_b)
        finally:
            server.shutdown()
            server.server_close()


def test_large_payload_drain_chunked_and_fake_content_length_without_connection_abort() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        v2_root, preview_dir, dotenv_path = _build_synthetic_v2_repo(base)
        server = create_server(
            "127.0.0.1",
            0,
            preview_dir=preview_dir,
            dotenv_path=dotenv_path,
            v2_root=v2_root,
            repo_root=base,
            scratch_dir=base / "scratch",
        )
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            # 1. 2.5 MiB /api/v2/proposals/node (> default 2 MiB drain cap in older code)
            p25 = b'{"snapshot_revision":5,"node":{"id":"BIG-1","title":"T","statement":"' + (b"x" * 2_621_440) + b'"}}'
            conn = http.client.HTTPConnection("127.0.0.1", port, timeout=15)
            try:
                conn.request("POST", "/api/v2/proposals/node", body=p25, headers={"Content-Type": "application/json"})
                resp = conn.getresponse()
                body = json.loads(resp.read().decode("utf-8"))
                assert resp.status == 413
                assert body["error"] == "PAYLOAD_TOO_LARGE"
            finally:
                conn.close()

            # 2. 4.5 MiB /api/v2/ingest/source (max_bytes=4 MiB)
            p45 = b'{"attach_to":"DER-01","content":"' + (b"y" * 4_718_592) + b'"}'
            conn2 = http.client.HTTPConnection("127.0.0.1", port, timeout=15)
            try:
                conn2.request("POST", "/api/v2/ingest/source", body=p45, headers={"Content-Type": "application/json"})
                resp2 = conn2.getresponse()
                body2 = json.loads(resp2.read().decode("utf-8"))
                assert resp2.status == 413
                assert body2["error"] == "PAYLOAD_TOO_LARGE"
            finally:
                conn2.close()

            # 3. Transfer-Encoding: chunked (small 200, 1.2 MiB framed 413, 1.2 MiB raw unframed 400)
            def _encode_chunked(raw: bytes, chunk_size: int = 32_768) -> bytes:
                buf = bytearray()
                for off in range(0, len(raw), chunk_size):
                    part = raw[off : off + chunk_size]
                    buf.extend(f"{len(part):x}\r\n".encode("ascii"))
                    buf.extend(part)
                    buf.extend(b"\r\n")
                buf.extend(b"0\r\n\r\n")
                return bytes(buf)

            def _raw_chunked_post(path: str, wire_body: bytes) -> int:
                with socket.create_connection(("127.0.0.1", port), timeout=15.0) as sock:
                    hdr = (
                        f"POST {path} HTTP/1.1\r\n"
                        "Host: 127.0.0.1\r\n"
                        "Transfer-Encoding: chunked\r\n"
                        "Content-Type: application/json\r\n\r\n"
                    ).encode("ascii")
                    sock.sendall(hdr + wire_body)
                    chunks: list[bytes] = []
                    while True:
                        data = sock.recv(4096)
                        if not data:
                            break
                        chunks.append(data)
                status_line = b"".join(chunks).split(b"\r\n", 1)[0].decode("ascii", errors="replace")
                return int(status_line.split()[1])

            assert _raw_chunked_post("/api/v2/search/hybrid", _encode_chunked(b'{"query":"DER-01"}')) == 200
            assert _raw_chunked_post("/api/v2/proposals/node", _encode_chunked(b'{"a":"' + (b"z" * 1_258_291) + b'"}')) == 413
            assert _raw_chunked_post("/api/v2/proposals/node", b"z" * 1_258_291) == 400

            # 4. Fake Content-Length: 9999999999 with NO body bytes must return 413 quickly without hanging
            t0 = time.perf_counter()
            with socket.create_connection(("127.0.0.1", port), timeout=5.0) as sock:
                sock.sendall(
                    b"POST /api/v2/proposals/node HTTP/1.1\r\n"
                    b"Host: 127.0.0.1\r\n"
                    b"Content-Length: 9999999999\r\n\r\n"
                )
                buf = bytearray()
                while True:
                    d = sock.recv(4096)
                    if not d:
                        break
                    buf.extend(d)
            elapsed_s = time.perf_counter() - t0
            assert b" 413 " in buf.split(b"\r\n", 1)[0]
            assert elapsed_s < 0.25, f"Fake Content-Length took {elapsed_s:.3f}s"
        finally:
            server.shutdown()
            server.server_close()


def test_generative_ui_handles_non_list_holds_on_and_escapes_xss() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        v2_root, preview_dir, dotenv_path = _build_synthetic_v2_repo(base)
        for cid, title, stmt, holds in (
            ("DER-SCALAR", "Scalar holds", "Statement", 42),
            ("DER-ZERO", "Zero holds", "Statement", 0),
            (
                "DER-XSS",
                "<script>alert(1)</script>",
                "<img src=x onerror=alert(2)>",
                ['<svg onload=alert(3)>', '" onmouseover="alert(4)'],
            ),
        ):
            node = {
                "schema_version": "2.0.0",
                "id": cid,
                "code": cid,
                "title": title,
                "statement": stmt,
                "statement_sha256": _sha256_hex(stmt.encode("utf-8")),
                "bucket": "OWED",
                "status_detail": "OPEN_PROOF_OBLIGATION",
                "layer": "1_CORE",
                "holds_on": holds,
                "defines_terms": [],
                "subjects": [],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "OWED",
            }
            p_node = _shard_path(v2_root, "nodes", cid)
            p_node.parent.mkdir(parents=True, exist_ok=True)
            p_node.write_text(json.dumps(node), encoding="utf-8")

        server = create_server(
            "127.0.0.1",
            0,
            preview_dir=preview_dir,
            dotenv_path=dotenv_path,
            v2_root=v2_root,
            repo_root=base,
            scratch_dir=base / "scratch",
        )
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            with request.urlopen(f"http://127.0.0.1:{port}/generative_ui?claim_id=DER-SCALAR", timeout=5) as r1:
                html1 = r1.read().decode("utf-8")
                assert r1.status == 200
                assert ">42<" in html1

            with request.urlopen(f"http://127.0.0.1:{port}/generative_ui?claim_id=DER-ZERO", timeout=5) as r2:
                html2 = r2.read().decode("utf-8")
                assert r2.status == 200
                assert ">0<" in html2

            with request.urlopen(f"http://127.0.0.1:{port}/generative_ui?claim_id=DER-XSS", timeout=5) as r3:
                html3 = r3.read().decode("utf-8")
                assert r3.status == 200
                assert "<script>" not in html3
                assert "<img " not in html3
                assert "<svg " not in html3
                assert '" onmouseover="' not in html3
                assert "&lt;script&gt;alert(1)&lt;/script&gt;" in html3
        finally:
            server.shutdown()
            server.server_close()


def test_sharded_dag_v2_read_adapter_concurrent_ensure_loaded_single_scan() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        v2_root, _, _ = _build_synthetic_v2_repo(base)
        adapter = ShardedDagV2ReadAdapter(v2_root=v2_root, repo_root=base)
        load_calls = 0
        orig_load = adapter._load_unlocked

        def _counting_load() -> None:
            nonlocal load_calls
            load_calls += 1
            time.sleep(0.02)
            orig_load()

        adapter._load_unlocked = _counting_load  # type: ignore[method-assign]
        barrier = threading.Barrier(8)
        errors: list[BaseException] = []

        def _worker() -> None:
            try:
                barrier.wait(timeout=5)
                res = adapter.get_overview(limit=10)
                assert res.is_ok()
                assert res.value.total_nodes >= 3
            except BaseException as exc:  # pragma: no cover
                errors.append(exc)

        threads = [threading.Thread(target=_worker) for _ in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=10)
        assert errors == []
        assert load_calls == 1


def test_v2_proposals_preserve_g1_correspondence_and_discharged_terms_through_rust_gate() -> None:
    """Verify HTTP /api/v2/proposals/* preserves claim_alignment, discrepancy_record, and discharged_terms into dag_v2_gate."""
    dag_bin = REPO_ROOT / "code" / "rust" / "target" / "debug" / "dag_v2_gate.exe"
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        v2_root, preview_dir, dotenv_path = _build_synthetic_v2_repo(base)
        server = create_server(
            "127.0.0.1",
            0,
            preview_dir=preview_dir,
            dotenv_path=dotenv_path,
            v2_root=v2_root,
            repo_root=base,
            binary_path=dag_bin if dag_bin.is_file() else None,
            scratch_dir=base / "scratch",
        )
        port = server.server_address[1]
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            url = f"http://127.0.0.1:{port}"

            # 1. Node proposal with claim_alignment.status = MISMATCH must preserve claim_alignment & fail TAXONOMY_REVIEW_CURRENT
            st, mis_prop = _http_json(
                f"{url}/api/v2/proposals/node",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "reviewer-1",
                    "node": {
                        "id": "THE-MIS",
                        "title": "Mismatched Proposal",
                        "statement": "Broad statement exceeding finite check.",
                        "holds_on": ["T_HOST"],
                        "claim_alignment": {"status": "MISMATCH", "note": "DER-49 class discrepancy."},
                    },
                },
            )
            assert st == 201
            assert mis_prop["payload"]["nodes"][0]["claim_alignment"]["status"] == "MISMATCH"
            st, mis_ver = _http_json(f"{url}/api/v2/proposals/{mis_prop['proposal_id']}/verify", method="POST", body={})
            assert st == 422 and mis_ver["error"] == "GATE_BLOCKED"
            tax_chk = next(
                c
                for c in mis_ver["details"]["gate_receipt"]["checks"]
                if c["id"] == "TAXONOMY_REVIEW_CURRENT"
            )
            assert tax_chk["passed"] is False
            assert any("CLAIM_CORRESPONDENCE_MISMATCH" in f for f in tax_chk["failures"])

            # 2. Node proposal with unresolved discrepancy_record must preserve discrepancy_record & fail TAXONOMY_REVIEW_CURRENT
            st, disc_prop = _http_json(
                f"{url}/api/v2/proposals/node",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "reviewer-1",
                    "node": {
                        "id": "THE-DISC",
                        "title": "Discrepancy Proposal",
                        "statement": "Unresolved discrepancy statement.",
                        "holds_on": ["T_HOST"],
                        "discrepancy_record": {
                            "recorded": "2026-11-27",
                            "previous_statement": "Old broad claim.",
                            "finding": "Checks only three finite cases.",
                        },
                    },
                },
            )
            assert st == 201
            assert "discrepancy_record" in disc_prop["payload"]["nodes"][0]
            st, disc_ver = _http_json(f"{url}/api/v2/proposals/{disc_prop['proposal_id']}/verify", method="POST", body={})
            assert st == 422 and disc_ver["error"] == "GATE_BLOCKED"
            tax_chk2 = next(
                c
                for c in disc_ver["details"]["gate_receipt"]["checks"]
                if c["id"] == "TAXONOMY_REVIEW_CURRENT"
            )
            assert tax_chk2["passed"] is False
            assert any("UNRESOLVED_DISCREPANCY_RECORD" in f for f in tax_chk2["failures"])

            # 3. Edge proposal with discharged_terms must preserve discharged_terms into staged payload & pass/block through dag_v2_gate
            lean_sha_val = _sha256_hex((base / "lean4" / "DemoCore.lean").read_bytes())
            valid_doc: dict[str, object] = {
                "doc_id": "DOC-DISCH-API",
                "title": "Discharged terms edge doc",
                "rule_ids": ["RULE-01"],
                "terms_applied": ["T_HOST"],
                "rationale": "Edge discharging T_HOST.",
                "countermodels_and_excluded_scope": ["None."],
                "witness_locators": [
                    {"kind": "local_disk", "role": "witness", "path": "lean4/DemoCore.lean", "content_sha256": lean_sha_val}
                ],
                "approval_status": "APPROVED",
                "reviewer_ref": "human:jeremy",
            }
            valid_doc["doc_sha256"] = compute_doc_sha256(valid_doc)
            st, disch_edge = _http_json(
                f"{url}/api/v2/proposals/edge",
                method="POST",
                body={
                    "snapshot_revision": 5,
                    "actor_ref": "human:jeremy",
                    "edge": {
                        "from_id": "DER-01",
                        "to_id": "DER-02",
                        "kind": "derives",
                        "terms_applied": ["T_HOST"],
                        "discharged_terms": ["T_HOST"],
                        "edge_terms_docs": ["DOC-DISCH-API"],
                        "note": "Discharges T_HOST on DER-01 -> DER-02.",
                    },
                    "terms_docs": [valid_doc],
                },
            )
            assert st == 201
            assert disch_edge["payload"]["edges"][0]["discharged_terms"] == ["T_HOST"]
            st, disch_ver = _http_json(f"{url}/api/v2/proposals/{disch_edge['proposal_id']}/verify", method="POST", body={})
            # DER-02 still holds on T_HOST, and discharging T_HOST on the ungrouped route removes T_HOST -> TERMS_SUPPLIED fails!
            assert st == 422 and disch_ver["error"] == "GATE_BLOCKED"
            terms_chk = next(
                c
                for c in disch_ver["details"]["gate_receipt"]["checks"]
                if c["id"] == "TERMS_SUPPLIED"
            )
            assert terms_chk["passed"] is False
        finally:
            server.shutdown()
            server.server_close()


def test_p2_7_http_packet_build_matches_wire_bytes_token_estimate() -> None:
    """P2 #7: Real HTTP /api/v2/packets/build wire body matches estimated_tokens_used and never exceeds token_budget."""
    from chat_api.domain.v2_models import estimate_tokens

    dag_bin = REPO_ROOT / "code" / "rust" / "target" / "debug" / "dag_v2_gate.exe"
    with tempfile.TemporaryDirectory(dir=str(REPO_ROOT)) as td:
        base = Path(td)
        v2_root, preview_dir, dotenv_path = _build_synthetic_v2_repo(base)
        server = create_server(
            "127.0.0.1",
            0,
            preview_dir=preview_dir,
            dotenv_path=dotenv_path,
            v2_root=v2_root,
            repo_root=base,
            binary_path=dag_bin if dag_bin.is_file() else None,
            scratch_dir=base / "scratch",
        )
        port = int(server.server_address[1])
        t = threading.Thread(target=server.serve_forever, daemon=True)
        t.start()
        try:
            url = f"http://127.0.0.1:{port}"
            for budget in (1200, 180):
                req = request.Request(
                    f"{url}/api/v2/packets/build",
                    data=json.dumps({"question": "Host basis", "token_budget": budget}).encode("utf-8"),
                    method="POST",
                    headers={"Content-Type": "application/json"},
                )
                with request.urlopen(req, timeout=15) as resp:
                    assert resp.status == 200
                    raw_text = resp.read().decode("utf-8")
                parsed = json.loads(raw_text)
                wire_tokens = estimate_tokens(raw_text)
                assert wire_tokens <= budget, f"wire={wire_tokens} > budget={budget}: {raw_text}"
                assert wire_tokens == parsed["estimated_tokens_used"]
        finally:
            server.shutdown()
            server.server_close()
            t.join(timeout=2.0)
