"""Tier 1 E2E tests for F3: 100% Fail-Closed Approval & Promotion Gate."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import time
from typing import Any

from jsonschema import Draft202012Validator
import pytest

from fixtures import make_valid_gate_receipt
from harness import (
    CORE_ALLOWED_LEAN_AXIOMS,
    DAG_V2_SCHEMA_VERSION,
    REQUIRED_GATE_CHECKS,
    CodexApiClient,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    run_cargo_bin,
    run_dag_v2_gate,
    validate_gate_receipt,
)

pytestmark = pytest.mark.tier1


def _shard_prefix(identifier: str) -> str:
    return hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:2]


def _fs_stem(identifier: str) -> str:
    lowered = identifier.lower().replace("::", "__").replace(":", "__")
    cleaned = "".join(ch if (ch.isalnum() and ch.isascii()) or ch in "-_" else "_" for ch in lowered).strip("_") or "id"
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


def _receipt_schema_validator(repo_root: Path) -> Draft202012Validator:
    schema = json.loads((repo_root / "dag/v2/schemas/dag_v2.schema.json").read_text(encoding="utf-8"))
    return Draft202012Validator({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/GateReceipt",
    })


def _build_attested_store(
    ws: Path,
    repo_root: Path,
    *,
    axioms: list[str] | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())

    used_axioms = axioms if axioms is not None else ["propext", "Quot.sound"]

    lean_rel = "lean4/GateCheck.lean"
    lean_text = "theorem gate_check_sound : True := trivial\n"
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_text(lean_text, encoding="utf-8", newline="\n")
    lean_sha = compute_sha256_bytes(lean_text.encode("utf-8"))
    _write_json(ws / "dag/v2/receipts/lean_gate_check.json", {
        "verified": True,
        "source": lean_rel,
        "source_sha256": lean_sha,
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"gate_check_sound": used_axioms},
    })

    rust_rel = "code/rust/src/checks/checks_g03/src/gate_witness.rs"
    rust_text = "#[test]\nfn check_gate_witness() { assert_eq!(1 + 1, 2); }\n"
    (ws / rust_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / rust_rel).write_text(rust_text, encoding="utf-8", newline="\n")
    rust_sha = compute_sha256_bytes(rust_text.encode("utf-8"))
    _write_json(ws / "dag/v2/receipts/rust_gate_check.json", {
        "schema": "omega_codex.gated_execution_receipt/2",
        "exit_code": 0,
        "result": "PASS",
        "tests_run": 1,
        "failures": 0,
        "errors": 0,
        "skipped": 0,
        "bound_sha256": {rust_rel: rust_sha},
    })

    lean_loc = {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "GateCheck",
        "file": lean_rel,
        "theorems": ["gate_check_sound"],
        "receipt_path": "dag/v2/receipts/lean_gate_check.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }
    rust_loc = {
        "kind": "rust_check",
        "role": "rust_checks",
        "crate": "checks_g03",
        "target": "gate_witness",
        "test_name": "check_gate_witness",
        "file": rust_rel,
        "receipt_path": "dag/v2/receipts/rust_gate_check.json",
    }

    eid = make_edge_id("OWE-01", "supplies_terms", "DER-01")
    owe_stmt = "Host terms S0_gate_host on finite Lean 4.33.0 kernel."
    der_stmt = "Finite kernel separation derived under S0_gate_host."
    owe_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-01",
        "code": "O0.1",
        "title": "Gate Host Terms",
        "statement": owe_stmt,
        "statement_sha256": compute_sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_gate_host"],
        "defines_terms": ["S0_gate_host"],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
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
        "id": "DER-01",
        "code": "D1.1",
        "title": "Gate Witnessed Result",
        "statement": der_stmt,
        "statement_sha256": compute_sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_gate_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid],
        "artifacts": [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(der_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    doc = {
        "doc_id": "DOC-GATE-01",
        "title": "Gate Supply Evidence",
        "rule_ids": ["RULE_GATE_01"],
        "terms_applied": ["S0_gate_host"],
        "rationale": "Transfers S0_gate_host with Lean and Rust receipts.",
        "countermodels_and_excluded_scope": ["Outside finite kernel."],
        "witness_locators": [lean_loc, rust_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "OWE-01",
        "to_id": "DER-01",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_gate_host"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Attested edge transition.",
    }

    for node in (owe_node, der_node):
        nid = node["id"]
        _write_json(ws / f"dag/v2/nodes/{_shard_prefix(nid)}/{_fs_stem(nid)}.json", node)
    _write_json(ws / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    _write_json(ws / "dag/v2/indexes/terms_catalog.json", {"S0_gate_host": "OWE-01"})
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(ws / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "Attested F3 Store",
        "description": "Strict gate verification test store.",
        "migrated_from_v1_sha256": "0" * 64,
        "snapshot_seq": 1,
        "sharding_spec": {
            "algorithm": "sha256_prefix",
            "prefix_hex_chars": 2,
            "max_stem_chars": 80,
            "colon_replacement": "__",
        },
        "buckets": {"DERIVED": "Derived", "OWED": "Owed", "IMAGINED": "Imagined"},
        "claim_hygiene_scope": {
            "supports": "Synthetic F3 store",
            "does_not_support": "Unattested claims",
            "narrowest_defensible_claim": "Gate receipt generation",
            "next_test_needed": "Tier 2 blocking checks",
        },
        "review_checkpoints": [],
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
        "source_graphs_ref": "indexes/source_graphs_tfqm.json",
        "terms_catalog_ref": "indexes/terms_catalog.json",
        "counts": {
            "nodes": 2,
            "edges": 1,
            "terms_docs": 0,
            "terms_catalog": 1,
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })
    return lean_loc, rust_loc


def test_python_gate_receipt_covers_all_9_required_checks() -> None:
    """F3: GateReceipt includes all 9 REQUIRED_GATE_CHECKS with PASS status and Lean 4.33.0 core axioms."""
    receipt = make_valid_gate_receipt("DER-52", "node")
    validate_gate_receipt(receipt, core_lean_only=True).raise_if_failed("valid GateReceipt")
    assert [c["name"] for c in receipt["checks"]] == list(REQUIRED_GATE_CHECKS)
    assert set(receipt["lean_verification"]["axioms"]) <= CORE_ALLOWED_LEAN_AXIOMS


def test_rust_dag_v2_gate_strict_pass_and_receipt_out_deterministic(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3: dag_v2_gate --mode strict --json --receipt-out writes schema-valid PASS receipt."""
    _build_attested_store(isolated_workspace, repo_root)
    receipt_out = isolated_workspace / "dag/v2/receipts/gate_out.json"
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=(
            "--repo-root",
            str(isolated_workspace),
            "--mode",
            "strict",
            "--receipt-out",
            str(receipt_out),
            "--json",
        ),
    ).require_ok("dag_v2_gate strict pass")

    stdout_receipt = res.json()
    file_receipt = json.loads(receipt_out.read_text(encoding="utf-8"))
    assert stdout_receipt["status"] == "PASS"
    assert stdout_receipt["receipt_sha256"] == file_receipt["receipt_sha256"]
    assert [c["id"] for c in stdout_receipt["checks"]] == list(REQUIRED_GATE_CHECKS)
    assert all(c["passed"] is True for c in stdout_receipt["checks"])

    errs = list(_receipt_schema_validator(repo_root).iter_errors(stdout_receipt))
    assert not errs, [e.message for e in errs]


def test_rust_dag_v2_gate_proposal_verification_pass(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3: dag_v2_gate verify --proposal passes strict checks when snapshot_revision matches."""
    lean_loc, rust_loc = _build_attested_store(isolated_workspace, repo_root)
    prop_stmt = "Proposed finite extension derived from OWE-01 under S0_gate_host."
    prop_edge_id = make_edge_id("OWE-01", "supplies_terms", "DER-02")
    prop_doc = {
        "doc_id": "DOC-PROP-01",
        "title": "Proposal Supply Evidence",
        "rule_ids": ["RULE_PROP_01"],
        "terms_applied": ["S0_gate_host"],
        "rationale": "Transfers S0_gate_host to proposed node DER-02.",
        "countermodels_and_excluded_scope": ["Outside finite host."],
        "witness_locators": [lean_loc, rust_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    prop_doc["doc_sha256"] = _canonical_doc_sha256(prop_doc)

    owe_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    owe_updated = json.loads(owe_path.read_text(encoding="utf-8"))
    owe_updated["outgoing_edge_ids"].append(prop_edge_id)

    prop_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-02",
        "code": "D1.2",
        "title": "Proposed Finite Extension",
        "statement": prop_stmt,
        "statement_sha256": compute_sha256_text(prop_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_gate_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [prop_edge_id],
        "artifacts": [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(prop_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    prop_edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": prop_edge_id,
        "from_id": "OWE-01",
        "to_id": "DER-02",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_gate_host"],
        "edge_terms_docs": [prop_doc],
        "gate_status": "APPROVED",
        "note": "Supplies host terms to proposed DER-02.",
    }
    proposal = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "proposal_id": "PROP-2026-001",
        "snapshot_revision": 1,
        "actor_ref": "agent:e2e-test",
        "target_kind": "subgraph",
        "gate_status": "PENDING",
        "nodes": [owe_updated, prop_node],
        "edges": [prop_edge],
        "terms_docs": [],
    }
    prop_path = isolated_workspace / "dag/v2/proposals/prop_001.json"
    _write_json(prop_path, proposal)

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=(
            "--repo-root",
            str(isolated_workspace),
            "--proposal",
            str(prop_path),
            "--json",
        ),
    ).require_ok("dag_v2_gate proposal pass")
    receipt = res.json()
    assert receipt["target_kind"] == "proposal"
    assert receipt["target_id"] == "PROP-2026-001"
    assert receipt["status"] == "PASS"


def test_rust_dag_v2_gate_migrated_baseline_passes_real_dag_v2(repo_root: Path) -> None:
    """F3: Real 4,796-node / 11,216-edge dag/v2 baseline passes dag_v2_gate --mode migrated-baseline."""
    res = run_cargo_bin(
        "dag_v2_gate",
        (
            "verify",
            "--root",
            str(repo_root / "dag/v2"),
            "--repo-root",
            str(repo_root),
            "--mode",
            "migrated-baseline",
            "--json",
        ),
        repo_root=repo_root,
        workspace_root=repo_root,
        timeout_s=600.0,
    ).require_ok("real dag/v2 migrated-baseline")
    receipt = res.json()
    assert receipt["status"] == "PASS"
    assert receipt["summary"]["nodes_total"] == 4796
    assert receipt["summary"]["edges_total"] == 11216
    errs = list(_receipt_schema_validator(repo_root).iter_errors(receipt))
    assert not errs, [e.message for e in errs]


@pytest.mark.parametrize(
    "axioms",
    [
        pytest.param(["propext"], id="propext-only"),
        pytest.param(["Quot.sound"], id="quot-sound-only"),
        pytest.param(["propext", "Quot.sound"], id="propext-and-quot-sound"),
    ],
)
def test_lean_core_allowed_axioms_propext_and_quot_sound_accepted(
    axioms: list[str],
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F3: Lean 4.33.0 core axioms propext and Quot.sound are accepted in Python and Rust gate."""
    validate_gate_receipt(make_valid_gate_receipt("DER-52", axioms=axioms)).raise_if_failed("Python axioms")
    _build_attested_store(isolated_workspace, repo_root, axioms=axioms)
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("Rust axioms")
    assert res.json()["status"] == "PASS"


def test_m2_proposal_verify_emits_packet_only_under_human_promotion_firewall(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
) -> None:
    """F3 (M2 + human-promotion-firewall): /api/v2/proposals/:id/verify emits packet only; never auto-promotes."""
    lean_loc, rust_loc = _build_attested_store(isolated_workspace, repo_root)
    prop_stmt = "Proposed finite extension derived from OWE-01 under S0_gate_host."
    prop_edge_id = make_edge_id("OWE-01", "supplies_terms", "DER-02")
    prop_doc = {
        "doc_id": "DOC-PROP-01",
        "title": "Proposal Supply Evidence",
        "rule_ids": ["RULE_PROP_01"],
        "terms_applied": ["S0_gate_host"],
        "rationale": "Transfers S0_gate_host to proposed node DER-02.",
        "countermodels_and_excluded_scope": ["Outside finite host."],
        "witness_locators": [lean_loc, rust_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    prop_doc["doc_sha256"] = _canonical_doc_sha256(prop_doc)

    owe_path = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('OWE-01')}/{_fs_stem('OWE-01')}.json"
    owe_updated = json.loads(owe_path.read_text(encoding="utf-8"))
    owe_updated["outgoing_edge_ids"].append(prop_edge_id)

    prop_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-02",
        "code": "D1.2",
        "title": "Proposed Finite Extension",
        "statement": prop_stmt,
        "statement_sha256": compute_sha256_text(prop_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "1_CORE",
        "holds_on": ["S0_gate_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [prop_edge_id],
        "artifacts": [lean_loc, rust_loc],
        "revision": 1,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(prop_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    prop_edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": prop_edge_id,
        "from_id": "OWE-01",
        "to_id": "DER-02",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_gate_host"],
        "edge_terms_docs": [prop_doc],
        "gate_status": "APPROVED",
        "note": "Supplies host terms to proposed DER-02.",
    }
    proposal = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "proposal_id": "PROP-2026-001",
        "snapshot_revision": 1,
        "actor_ref": "agent:e2e-test",
        "target_kind": "subgraph",
        "gate_status": "PENDING",
        "nodes": [owe_updated, prop_node],
        "edges": [prop_edge],
        "terms_docs": [],
    }
    _write_json(isolated_workspace / "dag/v2/proposals/PROP-2026-001.json", proposal)

    der01 = json.loads(
        (isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-01')}/{_fs_stem('DER-01')}.json").read_text(
            encoding="utf-8"
        )
    )
    preview_dir = isolated_workspace / "apps/codex_reader/web/public/preview"
    _write_json(preview_dir / "manifest.json", {"git_revision": "rev-0001", "node_count": 2, "open_obligation_count": 1})
    _write_json(preview_dir / "claims.json", [owe_updated, der01])
    _write_json(preview_dir / "atlas_sections.json", [])
    dotenv_path = isolated_workspace / ".env"
    dotenv_path.write_text("", encoding="utf-8")

    proc = subprocess.Popen(
        [
            "py",
            "-3.12",
            "-m",
            "apps.codex_reader.chat_api.entrypoints.server",
            "--host",
            "127.0.0.1",
            "--port",
            str(free_tcp_port),
            "--preview-dir",
            str(preview_dir),
            "--dotenv",
            str(dotenv_path),
            "--v2-root",
            str(isolated_workspace / "dag/v2"),
        ],
        cwd=str(repo_root),
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
    )
    try:
        base_url = f"http://127.0.0.1:{free_tcp_port}"
        with CodexApiClient(base_url, timeout_s=5.0) as client:
            deadline = time.monotonic() + 10.0
            while time.monotonic() < deadline:
                rc = proc.poll()
                if rc is not None:
                    stderr_tail = proc.stderr.read().decode("utf-8", errors="replace")[-1000:] if proc.stderr else ""
                    raise AssertionError(
                        f"chat_api server exited early with code {rc} on {base_url}: {stderr_tail}"
                    )
                try:
                    if client.health().status_code == 200:
                        break
                except Exception:
                    time.sleep(0.1)
            else:
                raise AssertionError(f"chat_api server failed to become healthy on {base_url}")

            resp = client.verify_proposal("PROP-2026-001")
            data = client.require_json(resp, expected_status=200)
            assert data.get("authority_effect") == "None"
            assert data.get("promotion_status") != "PROMOTED"
            der02_shard = isolated_workspace / f"dag/v2/nodes/{_shard_prefix('DER-02')}/{_fs_stem('DER-02')}.json"
            assert not der02_shard.exists()
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)
        if proc.stderr is not None:
            proc.stderr.close()
