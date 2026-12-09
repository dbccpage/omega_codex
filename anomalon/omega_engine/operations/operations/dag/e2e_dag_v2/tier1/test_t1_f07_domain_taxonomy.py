"""Tier 1 E2E tests for F7: Pluggable Subject & Domain Schema Registry."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import time
from typing import Any

from jsonschema import Draft202012Validator
import pytest

from harness import (
    DAG_V2_SCHEMA_VERSION,
    CodexApiClient,
    compute_sha256_bytes,
    compute_sha256_text,
    make_edge_id,
    query_sqlite_fts_filtered,
    run_dag_v2_gate,
    run_python_module,
    upsert_dag_v2_sqlite,
    validate_hybrid_search_result,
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


def _copy_base_taxonomy(ws: Path, repo_root: Path) -> None:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())


def _write_lean_witness(ws: Path) -> dict[str, Any]:
    lean_rel = "lean4/TaxonomyWitness.lean"
    lean_bytes = b"theorem tax_sound : True := trivial\n"
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_bytes(lean_bytes)
    lean_sha = compute_sha256_bytes(lean_bytes)
    _write_json(ws / "dag/v2/receipts/lean_tax.json", {
        "verified": True,
        "source": lean_rel,
        "source_sha256": lean_sha,
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"tax_sound": ["propext"]},
    })
    return {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "TaxonomyWitness",
        "file": lean_rel,
        "theorems": ["tax_sound"],
        "receipt_path": "dag/v2/receipts/lean_tax.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }


def _make_node(
    nid: str,
    code: str,
    bucket: str,
    *,
    stmt: str,
    holds_on: list[str],
    defines_terms: list[str],
    subjects: list[dict[str, Any]],
    outgoing: list[str],
    incoming: list[str],
    artifacts: list[dict[str, Any]],
) -> dict[str, Any]:
    stmt_sha = compute_sha256_text(stmt)
    return {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": nid,
        "code": code,
        "title": f"Claim {nid}",
        "statement": stmt,
        "statement_sha256": stmt_sha,
        "bucket": bucket,
        "status_detail": "LEAN4_VERIFIED" if bucket == "DERIVED" else "SUPPLIED_HOST_TERMS",
        "layer": "1_CORE",
        "holds_on": holds_on,
        "defines_terms": defines_terms,
        "subjects": subjects,
        "outgoing_edge_ids": outgoing,
        "incoming_edge_ids": incoming,
        "artifacts": artifacts,
        "revision": 1,
        "gate_status": "APPROVED" if bucket == "DERIVED" else "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": stmt_sha,
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }


def test_taxonomy_registries_and_extensions_conform_to_schema(repo_root: Path) -> None:
    """F7: Real subject_systems.json and 4 vocabulary_extensions/*.json satisfy taxonomy_extension.schema.json."""
    schema = json.loads((repo_root / "dag/v2/schemas/taxonomy_extension.schema.json").read_text(encoding="utf-8"))
    validator = Draft202012Validator(schema)

    systems = json.loads((repo_root / "dag/taxonomy/subject_systems.json").read_text(encoding="utf-8"))
    errs = list(validator.iter_errors(systems))
    assert not errs, [e.message for e in errs]
    assert {s["system"] for s in systems} == {
        "MSC2020",
        "PhySH",
        "PhilPapers",
        "IEEE",
        "MeSH",
        "ATLA",
        "ACM_CCS",
    }

    ext_files = sorted((repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"))
    assert len(ext_files) >= 4
    for ext_path in ext_files:
        ext_data = json.loads(ext_path.read_text(encoding="utf-8"))
        ext_errs = list(validator.iter_errors(ext_data))
        assert not ext_errs, f"Schema error in {ext_path.name}: {[e.message for e in ext_errs]}"


def test_catalogue_cli_check_v2_root_supports_custom_domain_extension(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F7: anomalon/omega_engine/operations/operations/dag/taxonomy/catalogue.py check --v2-root registers and verifies a custom domain extension."""
    _copy_base_taxonomy(isolated_workspace, repo_root)
    systems_path = isolated_workspace / "dag/taxonomy/subject_systems.json"
    systems = json.loads(systems_path.read_text(encoding="utf-8"))
    systems.append({
        "system": "LEGAL",
        "domain": "Law",
        "label": "Legal Subject Registry",
        "url": "https://example.org/legal",
        "code_pattern": r"^LEGAL-[0-9]{4}$",
        "cross_domain_default_edge": "motivates_bridge",
    })
    _write_json(systems_path, systems)
    _write_json(isolated_workspace / "dag/taxonomy/vocabulary_extensions/legal.json", [
        {
            "key": "contract-law",
            "system": "LEGAL",
            "code": "LEGAL-0101",
            "label": "Contract Law",
            "url": "https://example.org/legal/0101",
            "title_pattern": "contract",
        }
    ])

    stmt = "Contractual offer and acceptance under finite registry terms."
    node = _make_node(
        "LAW-001",
        "L1.001",
        "OWED",
        stmt=stmt,
        holds_on=["S0_legal"],
        defines_terms=["S0_legal"],
        subjects=[{"system": "LEGAL", "code": "LEGAL-0101", "key": "contract-law"}],
        outgoing=[],
        incoming=[],
        artifacts=[],
    )
    _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix('LAW-001')}/{_fs_stem('LAW-001')}.json", node)
    _write_json(isolated_workspace / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
    })

    res = run_python_module(
        "anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue",
        ("check", "--v2-root", str(isolated_workspace / "dag/v2"), "--repo-root", str(isolated_workspace)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    ).require_ok("catalogue check --v2-root with custom LEGAL domain")
    summary = res.json()
    assert "LEGAL" in summary["registered_subject_systems"]
    assert summary["systems_used"] == {"LEGAL": 1}


def test_rust_gate_validates_all_7_domains_and_custom_extension(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F7: dag_v2_gate verifies nodes across all 7 registered systems plus a custom CUSTOM_BIO system."""
    _copy_base_taxonomy(isolated_workspace, repo_root)
    systems_path = isolated_workspace / "dag/taxonomy/subject_systems.json"
    systems = json.loads(systems_path.read_text(encoding="utf-8"))
    systems.append({
        "system": "CUSTOM_BIO",
        "domain": "SyntheticBiology",
        "label": "Custom Bio Registry",
        "url": "https://example.org/bio",
        "code_pattern": r"^BIO-[0-9]{4}$",
        "cross_domain_default_edge": "motivates_bridge",
    })
    _write_json(systems_path, systems)
    _write_json(isolated_workspace / "dag/taxonomy/vocabulary_extensions/custom_bio.json", [
        {
            "key": "synthetic-circuits",
            "system": "CUSTOM_BIO",
            "code": "BIO-0042",
            "label": "Synthetic Genetic Circuits",
            "url": "https://example.org/bio/0042",
            "title_pattern": "genetic circuit",
        }
    ])

    witness = _write_lean_witness(isolated_workspace)
    eid = make_edge_id("BIO-001", "supplies_terms", "DER-700")
    doc = {
        "doc_id": "DOC-BIO-01",
        "title": "Custom Bio Terms Supply",
        "rule_ids": ["RULE_TAX_01"],
        "terms_applied": ["S0_bio"],
        "rationale": "Transfers S0_bio terms with approved multi-domain evidence.",
        "countermodels_and_excluded_scope": ["Outside declared synthetic circuit."],
        "witness_locators": [witness],
        "approval_status": "APPROVED",
        "reviewer_ref": "human:jeremy:2026-11-25",
    }
    doc["doc_sha256"] = _canonical_doc_sha256(doc)

    n1 = _make_node(
        "BIO-001",
        "B1.001",
        "OWED",
        stmt="Custom synthetic biology host terms S0_bio.",
        holds_on=["S0_bio"],
        defines_terms=["S0_bio"],
        subjects=[
            {"system": "CUSTOM_BIO", "code": "BIO-0042", "key": "synthetic-circuits"},
            {"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"},
            {"system": "IEEE", "code": "Control_Systems", "key": "control-systems-engineering"},
            {"system": "ATLA", "code": "ATLA:Systematic_Theology", "key": "systematic-theology"},
        ],
        outgoing=[eid],
        incoming=[],
        artifacts=[witness],
    )
    n2 = _make_node(
        "DER-700",
        "D7.700",
        "DERIVED",
        stmt="Derived formal verification across math, physics, epistemology, and CS.",
        holds_on=["S0_bio"],
        defines_terms=[],
        subjects=[
            {"system": "MSC2020", "code": "68Q45", "key": "finite-state-behavior"},
            {"system": "PhySH", "code": "01f70d47-cbac-4b5a-8ff9-0768e722511b"},
            {"system": "PhilPapers", "code": "epistemology"},
            {"system": "ACM_CCS", "code": "10003752", "key": "formal-verification-and-type-systems"},
        ],
        outgoing=[],
        incoming=[eid],
        artifacts=[witness],
    )
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "BIO-001",
        "to_id": "DER-700",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_bio"],
        "edge_terms_docs": [doc],
        "gate_status": "APPROVED",
        "note": "Approved cross-domain supply.",
    }
    for n in (n1, n2):
        _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix(n['id'])}/{_fs_stem(n['id'])}.json", n)
    _write_json(isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    _write_json(isolated_workspace / "dag/v2/indexes/terms_catalog.json", {"S0_bio": "BIO-001"})
    _write_json(isolated_workspace / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(isolated_workspace / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "Multi-Domain Store",
        "description": "Covers 7 base systems plus CUSTOM_BIO.",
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
            "supports": "Multi-domain taxonomy validation",
            "does_not_support": "External empirical validation",
            "narrowest_defensible_claim": "Registry and gate taxonomy check",
            "next_test_needed": "Tier 2 invalid taxonomy tests",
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

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("dag_v2_gate multi-domain")
    receipt = res.json()
    assert receipt["status"] == "PASS"
    checks = {c["id"]: c for c in receipt["checks"]}
    assert checks["TAXONOMY_REVIEW_CURRENT"]["passed"] is True


def test_cross_domain_motivates_bridge_passes_without_deductive_conflation(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F7/E4: Cross-domain MeSH -> PhySH motivates_bridge (is_deductive=false) passes dag_v2_gate."""
    _copy_base_taxonomy(isolated_workspace, repo_root)
    witness = _write_lean_witness(isolated_workspace)
    eid = make_edge_id("MED-010", "motivates_bridge", "PHY-010")
    n1 = _make_node(
        "MED-010",
        "M1.010",
        "OWED",
        stmt="Epidemiological compartment boundary.",
        holds_on=["S0_med"],
        defines_terms=["S0_med"],
        subjects=[{"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"}],
        outgoing=[eid],
        incoming=[],
        artifacts=[witness],
    )
    n2 = _make_node(
        "PHY-010",
        "P1.010",
        "OWED",
        stmt="Analogous discrete transport model in statistical physics.",
        holds_on=["S0_phy"],
        defines_terms=["S0_phy"],
        subjects=[{"system": "PhySH", "code": "01f70d47-cbac-4b5a-8ff9-0768e722511b"}],
        outgoing=[],
        incoming=[eid],
        artifacts=[],
    )
    edge = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "edge_id": eid,
        "from_id": "MED-010",
        "to_id": "PHY-010",
        "kind": "motivates_bridge",
        "is_deductive": False,
        "terms_applied": [],
        "edge_terms_docs": [],
        "gate_status": "APPROVED",
        "note": "Non-deductive analogical bridge between MeSH and PhySH.",
    }
    for n in (n1, n2):
        _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix(n['id'])}/{_fs_stem(n['id'])}.json", n)
    _write_json(isolated_workspace / f"dag/v2/edges/{_shard_prefix(eid)}/{_fs_stem(eid)}.json", edge)
    _write_json(isolated_workspace / "dag/v2/indexes/terms_catalog.json", {"S0_med": "MED-010", "S0_phy": "PHY-010"})
    _write_json(isolated_workspace / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(isolated_workspace / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "Cross-Domain Bridge Store",
        "description": "Tests non-deductive cross-domain bridge.",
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
            "supports": "Non-deductive cross-domain link",
            "does_not_support": "Deductive transfer",
            "narrowest_defensible_claim": "Bridge distinction",
            "next_test_needed": "Tier 2 deductive bridge rejection",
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
            "terms_catalog": 2,
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })

    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    ).require_ok("cross-domain motivates_bridge")
    assert res.json()["status"] == "PASS"


def test_e7_sqlite_fts5_pre_limit_subject_filtering_and_snapshot_pinning(
    sqlite_dag_db: sqlite3.Connection,
) -> None:
    """F7/E7: SQLite FTS5 filters by subject_code BEFORE LIMIT and pins latest published snapshot."""
    decoys = [
        {
            "id": f"DEC-{i:03d}",
            "code": f"D.{i:03d}",
            "title": "Biostatistics Retention Carrier",
            "statement": "Biostatistics retention decoy record in MSC2020.",
            "statement_sha256": compute_sha256_text("Biostatistics retention decoy record in MSC2020."),
            "bucket": "DERIVED",
            "status_detail": "LEAN4_VERIFIED",
            "layer": "1_CORE",
            "gate_status": "APPROVED",
            "subjects": [{"system": "MSC2020", "code": "03B38"}],
            "artifacts": [],
        }
        for i in range(120)
    ]
    targets = [
        {
            "id": "MED-002",
            "code": "M.002",
            "title": "Biostatistics Cohort Separation",
            "statement": "Biostatistics cohort separation holds on finite trial records.",
            "statement_sha256": compute_sha256_text("Biostatistics cohort separation holds on finite trial records."),
            "bucket": "DERIVED",
            "status_detail": "LEAN4_VERIFIED",
            "layer": "1_CORE",
            "gate_status": "APPROVED",
            "subjects": [{"system": "MeSH", "code": "D004813"}],
            "artifacts": [],
        },
        {
            "id": "MED-001",
            "code": "M.001",
            "title": "Biostatistics Cohort Separation",
            "statement": "Biostatistics cohort separation holds on finite trial records.",
            "statement_sha256": compute_sha256_text("Biostatistics cohort separation holds on finite trial records."),
            "bucket": "DERIVED",
            "status_detail": "LEAN4_VERIFIED",
            "layer": "1_CORE",
            "gate_status": "APPROVED",
            "subjects": [{"system": "MeSH", "code": "D004813"}],
            "artifacts": [],
        },
    ]
    upsert_dag_v2_sqlite(sqlite_dag_db, {"nodes": decoys + targets, "edges": []}, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)
    upsert_dag_v2_sqlite(sqlite_dag_db, {"nodes": decoys + targets, "edges": []}, snapshot_revision="rev-0002", snapshot_seq=2, is_published=False)

    hits = query_sqlite_fts_filtered(sqlite_dag_db, "Biostatistics", subject_code="D004813", limit=2)
    assert [h["claim_id"] for h in hits] == ["MED-001", "MED-002"]
    assert all(h["snapshot_revision"] == "rev-0001" for h in hits)


def test_m2_hybrid_search_api_pre_limit_subject_filter(
    isolated_workspace: Path,
    repo_root: Path,
    free_tcp_port: int,
) -> None:
    """F7 (M2): POST /api/v2/search/hybrid filters by subject_code pre-LIMIT and returns HybridSearchResult."""
    _copy_base_taxonomy(isolated_workspace, repo_root)
    witness = _write_lean_witness(isolated_workspace)
    decoy_nodes = [
        _make_node(
            f"DEC-{i:03d}",
            f"D0.{i:03d}",
            "DERIVED",
            stmt=f"Epidemiology decoy mathematical bound {i} in MSC2020.",
            holds_on=["S0_search_host"],
            defines_terms=[],
            subjects=[{"system": "MSC2020", "code": "03B38", "key": "type-theory"}],
            outgoing=[],
            incoming=[],
            artifacts=[witness],
        )
        for i in range(25)
    ]
    target_nodes = [
        _make_node(
            "MED-001",
            "M1.001",
            "DERIVED",
            stmt="Epidemiology cohort separation holds under MeSH D004813 terms.",
            holds_on=["S0_search_host"],
            defines_terms=[],
            subjects=[{"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"}],
            outgoing=[],
            incoming=[],
            artifacts=[witness],
        ),
        _make_node(
            "MED-002",
            "M1.002",
            "DERIVED",
            stmt="Epidemiology finite trial control bound under MeSH D004813.",
            holds_on=["S0_search_host"],
            defines_terms=[],
            subjects=[{"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"}],
            outgoing=[],
            incoming=[],
            artifacts=[witness],
        ),
    ]
    all_nodes = decoy_nodes + target_nodes
    for n in all_nodes:
        nid = n["id"]
        _write_json(isolated_workspace / f"dag/v2/nodes/{_shard_prefix(nid)}/{_fs_stem(nid)}.json", n)
    _write_json(isolated_workspace / "dag/v2/indexes/terms_catalog.json", {})
    _write_json(isolated_workspace / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(isolated_workspace / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "F7 Search Store",
        "description": "Seeded store with 25 MSC2020 decoys and 2 MeSH D004813 targets.",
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
            "supports": "Pre-LIMIT subject filter E2E check",
            "does_not_support": "External empirical data",
            "narrowest_defensible_claim": "Filtered hybrid search returns MeSH D004813 hits",
            "next_test_needed": "Tier 2 snapshot mixing checks",
        },
        "review_checkpoints": [],
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
        "source_graphs_ref": "indexes/source_graphs_tfqm.json",
        "terms_catalog_ref": "indexes/terms_catalog.json",
        "counts": {
            "nodes": len(all_nodes),
            "edges": 0,
            "terms_docs": 0,
            "terms_catalog": 0,
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })

    preview_dir = isolated_workspace / "apps/codex_reader/web/public/preview"
    _write_json(preview_dir / "manifest.json", {
        "git_revision": "rev-0001",
        "node_count": len(all_nodes),
        "open_obligation_count": 0,
    })
    _write_json(preview_dir / "claims.json", all_nodes)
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

            resp = client.search_hybrid({"query": "epidemiology", "subject_filter": "D004813", "limit": 5})
            data = client.require_json(resp, expected_status=200)
            assert "hits" in data
            assert len(data["hits"]) >= 1
            assert all(
                any(
                    s == "D004813" or (isinstance(s, dict) and s.get("code") == "D004813")
                    for s in hit.get("subjects", [])
                )
                for hit in data["hits"]
            )
            validate_hybrid_search_result(data, expected_subject="D004813").raise_if_failed(
                "POST /api/v2/search/hybrid"
            )
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait(timeout=5)
        if proc.stderr is not None:
            proc.stderr.close()
