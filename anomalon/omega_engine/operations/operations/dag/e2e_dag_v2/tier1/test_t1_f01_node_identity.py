"""Tier 1 E2E tests for F1: Canonical Node Identity & Multi-Domain Classification."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator
import pytest

from fixtures import make_all_9_locators, make_valid_dag_v2_graph
from harness import (
    BUCKETS,
    DAG_V2_SCHEMA_VERSION,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    run_dag_v2_gate,
    run_python_module,
    validate_dag_node_v2,
)

pytestmark = pytest.mark.tier1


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


def _load_schema_validator(repo_root: Path, def_name: str) -> Draft202012Validator:
    schema = json.loads((repo_root / "dag/v2/schemas/dag_v2.schema.json").read_text(encoding="utf-8"))
    subschema = {
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": f"#/$defs/{def_name}",
    }
    return Draft202012Validator(subschema)


def _materialize_compliant_sharded_store(ws: Path, repo_root: Path) -> None:
    # Copy real subject_systems + vocabulary + extensions into isolated workspace
    for rel in (
        "dag/taxonomy/subject_systems.json",
        "dag/taxonomy/vocabulary.json",
    ):
        src = repo_root / rel
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())
    ext_src = repo_root / "dag/taxonomy/vocabulary_extensions"
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in ext_src.glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())

    lean_rel = "lean4/DomainProof.lean"
    lean_text = "theorem domain_sound : True := trivial\n"
    _write_json(ws / "dag/v2/receipts/lean_domain.json", {
        "verified": True,
        "source": lean_rel,
        "source_sha256": compute_sha256_bytes(lean_text.encode("utf-8")),
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"domain_sound": ["propext", "Quot.sound"]},
    })
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_text(lean_text, encoding="utf-8", newline="\n")

    lean_loc = {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "DomainProof",
        "file": lean_rel,
        "theorems": ["domain_sound"],
        "receipt_path": "dag/v2/receipts/lean_domain.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": compute_sha256_bytes(lean_text.encode("utf-8")),
    }

    med_stmt = "Finite host terms S0_domain_host for clinical trial carrier."
    eng_stmt = "Control system discretization bound derived under S0_domain_host."
    theo_stmt = "Constructive coherence target extending finite carrier bounds."

    eid_med_eng = make_edge_id("MED-001", "supplies_terms", "ENG-001")
    eid_eng_theo = make_edge_id("ENG-001", "motivates_bridge", "THEO-001")

    med_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "MED-001",
        "code": "M1.001",
        "title": "Clinical Carrier Terms",
        "statement": med_stmt,
        "statement_sha256": compute_sha256_text(med_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_domain_host"],
        "defines_terms": ["S0_domain_host"],
        "subjects": [{"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"}],
        "outgoing_edge_ids": [eid_med_eng],
        "incoming_edge_ids": [],
        "artifacts": [lean_loc],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(med_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    eng_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "ENG-001",
        "code": "E1.001",
        "title": "Discretized Control Bound",
        "statement": eng_stmt,
        "statement_sha256": compute_sha256_text(eng_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_VERIFIED",
        "layer": "2_DOMAIN_DERIVATIONS",
        "holds_on": ["S0_domain_host"],
        "defines_terms": [],
        "subjects": [{"system": "IEEE", "code": "Control_Systems", "key": "control-systems-engineering"}],
        "outgoing_edge_ids": [eid_eng_theo],
        "incoming_edge_ids": [eid_med_eng],
        "artifacts": [lean_loc],
        "revision": 2,
        "gate_status": "APPROVED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(eng_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    theo_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "THEO-001",
        "code": "T1.001",
        "title": "Coherence Horizon Analogy",
        "statement": theo_stmt,
        "statement_sha256": compute_sha256_text(theo_stmt),
        "bucket": "IMAGINED",
        "status_detail": "PLANNED_STAGE",
        "layer": "7_IMAGINED_EXTENSIONS",
        "holds_on": ["T_theo_horizon"],
        "defines_terms": ["T_theo_horizon"],
        "subjects": [{"system": "ATLA", "code": "ATLA:Systematic_Theology", "key": "systematic-theology"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [eid_eng_theo],
        "artifacts": [],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": compute_sha256_text(theo_stmt),
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }

    doc = {
        "doc_id": "DOC-MED-ENG-01",
        "title": "Supply Domain Host Terms",
        "rule_ids": ["RULE_TERMS_SUPPLY_001"],
        "terms_applied": ["S0_domain_host"],
        "rationale": "Transfers declared S0_domain_host terms to ENG-001.",
        "countermodels_and_excluded_scope": ["Outside finite carrier."],
        "witness_locators": [lean_loc],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:reviewer:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)

    e1 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid_med_eng,
        "from_id": "MED-001",
        "to_id": "ENG-001",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_domain_host"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Supplies host terms to ENG-001.",
    }
    e2 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid_eng_theo,
        "from_id": "ENG-001",
        "to_id": "THEO-001",
        "kind": "motivates_bridge",
        "is_deductive": False,
        "terms_applied": [],
        "edge_terms_docs": [],
        "gate_status": "APPROVED",
        "note": "Non-deductive cross-domain motivation.",
    }

    for node in (med_node, eng_node, theo_node):
        nid = node["id"]
        _write_json(ws / f"dag/v2/nodes/{_shard_prefix(nid)}/{_fs_stem(nid)}.json", node)
    for edge in (e1, e2):
        eid = edge["edge_id"]
        _write_json(ws / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)

    _write_json(ws / "dag/v2/indexes/terms_catalog.json", {
        "S0_domain_host": "MED-001",
        "T_theo_horizon": "THEO-001",
    })
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(ws / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "Isolated Domain Agnostic DAG v2",
        "description": "Synthetic domain-agnostic test store.",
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
            "supports": "Bounded synthetic test subgraph",
            "does_not_support": "Empirical claims",
            "narrowest_defensible_claim": "Schema and gate mechanics",
            "next_test_needed": "Tier 2 adversarial mutations",
        },
        "review_checkpoints": [],
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
        "source_graphs_ref": "indexes/source_graphs_tfqm.json",
        "terms_catalog_ref": "indexes/terms_catalog.json",
        "counts": {
            "nodes": 3,
            "edges": 2,
            "terms_docs": 0,
            "terms_catalog": 2,
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })


def test_valid_nodes_pass_harness_and_dag_v2_schema_json(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: DagNodeV2 fixture nodes pass both Python validator and JSON Schema Draft 2020-12."""
    graph = make_valid_dag_v2_graph(isolated_workspace)
    schema_val = _load_schema_validator(repo_root, "DagNodeV2")

    ids = [node["id"] for node in graph["nodes"]]
    assert ids == ["OWE-01", "DER-52", "DER-102", "IMG-01"]
    assert {node["bucket"] for node in graph["nodes"]} == set(BUCKETS)

    for node in graph["nodes"]:
        validate_dag_node_v2(node, base_dir=isolated_workspace, verify_files=True).raise_if_failed(
            f"node {node['id']}"
        )
        errors = list(schema_val.iter_errors(node))
        assert not errors, f"DagNodeV2 schema errors on {node['id']}: {[e.message for e in errors]}"


def test_real_migrated_v2_nodes_conform_to_schema_and_statement_sha(repo_root: Path) -> None:
    """F1: Real migrated dag/v2/manifest.json and sampled DER/OWE/IMG nodes satisfy schema."""
    manifest_path = repo_root / "dag/v2/manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    manifest_val = _load_schema_validator(repo_root, "ManifestV2")
    manifest_errors = list(manifest_val.iter_errors(manifest))
    assert not manifest_errors, [e.message for e in manifest_errors]
    assert manifest["counts"]["nodes"] == 4796
    assert manifest["counts"]["edges"] == 11216

    node_val = _load_schema_validator(repo_root, "DagNodeV2")
    sampled: dict[str, dict[str, Any]] = {}
    for nf in sorted((repo_root / "dag/v2/nodes").rglob("*.json")):
        obj = json.loads(nf.read_text(encoding="utf-8"))
        bucket = obj["bucket"]
        if bucket not in sampled:
            sampled[bucket] = obj
        if len(sampled) == 3:
            break

    assert set(sampled) == {"DERIVED", "OWED", "IMAGINED"}
    for bucket, node in sampled.items():
        validate_dag_node_v2(node, check_statement_hash=True).raise_if_failed(f"real {bucket} node")
        errs = list(node_val.iter_errors(node))
        assert not errs, f"Real node {node['id']} schema errors: {[e.message for e in errs]}"


def test_statement_sha256_crlf_lf_normalization(isolated_workspace: Path) -> None:
    """F1: statement_sha256 normalizes CRLF to LF for deterministic cross-platform hashing."""
    lf_stmt = "Finite state carrier.\nPreserves record separation."
    crlf_stmt = "Finite state carrier.\r\nPreserves record separation."
    assert compute_sha256_text(crlf_stmt) == compute_sha256_text(lf_stmt)

    graph = make_valid_dag_v2_graph(isolated_workspace)
    node = graph["nodes"][2]
    node["statement"] = crlf_stmt
    node["statement_sha256"] = compute_sha256_text(lf_stmt)
    validate_dag_node_v2(node, check_statement_hash=True).raise_if_failed("CRLF/LF normalization")


def test_holds_on_defines_terms_and_multi_domain_subjects(isolated_workspace: Path) -> None:
    """F1: OWED/IMAGINED may define terms; DERIVED clears defines_terms; subjects[] span domains."""
    locators = make_all_9_locators(isolated_workspace)
    stmt = "Multi-domain node across mathematics, physics, philosophy, engineering, medicine, theology, CS."
    node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "DER-777",
        "code": "D7.777",
        "title": "Multi-Domain Classification Node",
        "statement": stmt,
        "statement_sha256": compute_sha256_text(stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_AND_RUST_VERIFIED",
        "layer": "5_INTERNAL_METATHEORY",
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": [],
        "subjects": [
            {"system": "MSC2020", "code": "68Q45"},
            {"system": "PhySH", "code": "01f70d47-cbac-4b5a-8ff9-0768e722511b"},
            {"system": "PhilPapers", "code": "epistemology"},
            {"system": "IEEE", "code": "Control_Systems"},
            {"system": "MeSH", "code": "D004813"},
            {"system": "ATLA", "code": "ATLA:Systematic_Theology"},
            {"system": "ACM_CCS", "code": "10003752"},
        ],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": [locators[2], locators[3]],
        "revision": 1,
        "gate_status": "APPROVED",
    }
    validate_dag_node_v2(node, base_dir=isolated_workspace, verify_files=True).raise_if_failed("multi-domain")
    assert {s["system"] for s in node["subjects"]} == {
        "MSC2020",
        "PhySH",
        "PhilPapers",
        "IEEE",
        "MeSH",
        "ATLA",
        "ACM_CCS",
    }


def test_domain_agnostic_node_ids_and_revision_pass_rust_gate(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: Domain-agnostic IDs (MED-001, ENG-001, THEO-001) and revision >= 1 pass dag_v2_gate."""
    _materialize_compliant_sharded_store(isolated_workspace, repo_root)
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    res.require_ok("dag_v2_gate strict domain-agnostic IDs")
    receipt = res.json()
    assert receipt["status"] == "PASS"
    receipt_val = _load_schema_validator(repo_root, "GateReceipt")
    errs = list(receipt_val.iter_errors(receipt))
    assert not errs, [e.message for e in errs]
    checks = {c["id"]: c for c in receipt["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is True


def test_v1_to_v2_migrator_preserves_buckets_and_manifest(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F1: Deterministic v1->v2 migrator produces valid sharded nodes, edges, manifest, and receipt."""
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = isolated_workspace / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = isolated_workspace / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())
    _write_json(isolated_workspace / "dag/taxonomy/reviews.json", [])
    _write_json(isolated_workspace / "dag/taxonomy/inherited_discharges.json", [])

    v1_path = isolated_workspace / "dag/derivation_dag.json"
    v1_payload = {
        "schema_version": "1.0.0",
        "title": "Synthetic Mini v1 DAG",
        "description": "Minimal synthetic v1 DAG for migrator E2E check.",
        "buckets": {"DERIVED": "Derived", "OWED": "Owed", "IMAGINED": "Imagined"},
        "claim_hygiene_scope": {
            "supports": "Synthetic migration slice",
            "does_not_support": "External physics",
            "narrowest_defensible_claim": "Migration structure",
            "next_test_needed": "Full gate attestation",
        },
        "review_checkpoints": [],
        "nodes": [
            {
                "id": "OWE-01",
                "code": "O0.1",
                "title": "Host Admission",
                "statement": "Host carries S0_lean_core_host terms.",
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "0_HOST_AND_ADMISSIONS",
                "holds_on": ["S0_lean_core_host"],
                "defines_terms": ["S0_lean_core_host"],
            },
            {
                "id": "DER-01",
                "code": "D1.1",
                "title": "Finite Separation",
                "statement": "Under S0_lean_core_host, finite separation holds.",
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "1_CORE",
                "holds_on": ["S0_lean_core_host"],
            },
        ],
        "edges": [
            {
                "from": "OWE-01",
                "to": "DER-01",
                "kind": "supplies_terms",
                "note": "Supplies S0_lean_core_host to DER-01.",
            }
        ],
        "terms_catalog": {"S0_lean_core_host": "OWE-01"},
        "source_graphs": {},
    }
    _write_json(v1_path, v1_payload)

    out_dir = isolated_workspace / "dag/v2_migrated"
    mig = run_python_module(
        "anomalon.omega_engine.operations.operations.dag.v2_tools.migrate_v1_to_v2",
        (
            "--v1-path",
            str(v1_path),
            "--taxonomy-dir",
            str(isolated_workspace / "dag/taxonomy"),
            "--out-dir",
            str(out_dir),
            "--repo-root",
            str(isolated_workspace),
        ),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("migrate_v1_to_v2")
    mig_receipt = mig.json()
    assert mig_receipt["status"] == "PASS"
    assert mig_receipt["counts"]["nodes"] == 2
    assert mig_receipt["counts"]["edges"] == 1
    assert (out_dir / "manifest.json").is_file()
    assert (out_dir / "receipts/migration_v1_to_v2_receipt.json").is_file()

    gate_res = run_dag_v2_gate(
        out_dir,
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "migrated-baseline", "--json"),
    ).require_ok("dag_v2_gate migrated-baseline on synthetic v2")
    assert gate_res.json()["status"] == "PASS"
