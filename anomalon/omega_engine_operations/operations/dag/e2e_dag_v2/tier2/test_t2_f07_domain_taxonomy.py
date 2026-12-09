"""Tier 2 boundary & adversarial E2E tests for F7: Domain Taxonomy (E4, E7, E9, M2 SQL)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sqlite3
from typing import Any

from jsonschema import Draft202012Validator
import pytest

from fixtures import make_valid_hybrid_search_result
from harness import (
    DAG_V2_SCHEMA_VERSION,
    compute_sha256_bytes,
    compute_sha256_text,
    inspect_sql_migrations,
    make_edge_id,
    query_sqlite_fts_filtered,
    run_dag_v2_gate,
    run_python_module,
    upsert_dag_v2_sqlite,
    validate_hybrid_search_result,
)

pytestmark = pytest.mark.tier2


def _shard_prefix(identifier: str) -> str:
    return hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:2]


def _fs_stem(identifier: str) -> str:
    lowered = identifier.lower().replace("::", "__").replace(":", "__")
    cleaned = "".join(ch if (ch.isalnum() and ch.isascii()) or ch in "-_" else "_" for ch in lowered).strip("_") or "id"
    if len(cleaned) > 80:
        digest = hashlib.sha256(identifier.encode("utf-8")).hexdigest()[:12]
        cleaned = f"{cleaned[:64].rstrip('_')}_{digest}"
    return cleaned


def _write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")


def _copy_taxonomy(ws: Path, repo_root: Path) -> None:
    for rel in ("dag/taxonomy/subject_systems.json", "dag/taxonomy/vocabulary.json"):
        dst = ws / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes((repo_root / rel).read_bytes())
    ext_dst = ws / "dag/taxonomy/vocabulary_extensions"
    ext_dst.mkdir(parents=True, exist_ok=True)
    for f in (repo_root / "dag/taxonomy/vocabulary_extensions").glob("*.json"):
        (ext_dst / f.name).write_bytes(f.read_bytes())


def _materialize_tax_store(
    ws: Path,
    repo_root: Path,
    *,
    subject: dict[str, Any],
    reviewed_sha_override: str | None = None,
    cross_domain_deductive_unattested: bool = False,
) -> None:
    _copy_taxonomy(ws, repo_root)
    lean_rel = "lean4/TaxNeg.lean"
    lean_bytes = b"theorem tax_neg : True := trivial\n"
    (ws / lean_rel).parent.mkdir(parents=True, exist_ok=True)
    (ws / lean_rel).write_bytes(lean_bytes)
    lean_sha = compute_sha256_bytes(lean_bytes)
    _write_json(ws / "dag/v2/receipts/lean_tax_neg.json", {
        "verified": True,
        "source": lean_rel,
        "source_sha256": lean_sha,
        "direct_imports": {},
        "import_closure": {},
        "allowed_axioms": ["propext", "Quot.sound"],
        "dependencies": {"tax_neg": ["propext"]},
    })
    lean_loc = {
        "kind": "lean_decl",
        "role": "lean_theorems",
        "module": "TaxNeg",
        "file": lean_rel,
        "theorems": ["tax_neg"],
        "receipt_path": "dag/v2/receipts/lean_tax_neg.json",
        "allowed_axioms": ["propext", "Quot.sound"],
        "source_sha256": lean_sha,
    }

    stmt1 = "Clinical trial carrier terms S0_tax_neg."
    sha1 = compute_sha256_text(stmt1)
    n1 = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "MED-001",
        "code": "M1.001",
        "title": "Taxonomy Test Node",
        "statement": stmt1,
        "statement_sha256": sha1,
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST_AND_ADMISSIONS",
        "holds_on": ["S0_tax_neg"],
        "defines_terms": ["S0_tax_neg"],
        "subjects": [subject],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": [lean_loc],
        "revision": 1,
        "gate_status": "OWED",
        "taxonomy_review": {
            "reviewed_statement_sha256": reviewed_sha_override or sha1,
            "topic_review": "statement-reviewed",
            "status": "CURRENT",
        },
    }
    nodes = [n1]
    edges: list[dict[str, Any]] = []
    if cross_domain_deductive_unattested:
        eid = make_edge_id("MED-001", "derives", "ENG-001")
        n1["outgoing_edge_ids"].append(eid)
        stmt2 = "Engineering node across domain boundary without formal edge doc."
        sha2 = compute_sha256_text(stmt2)
        n2 = {
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "id": "ENG-001",
            "code": "E1.001",
            "title": "Cross-Domain Target",
            "statement": stmt2,
            "statement_sha256": sha2,
            "bucket": "OWED",
            "status_detail": "OPEN_PROOF_OBLIGATION",
            "layer": "2_DOMAIN",
            "holds_on": ["S0_tax_neg"],
            "defines_terms": [],
            "subjects": [{"system": "IEEE", "code": "Control_Systems", "key": "control-systems-engineering"}],
            "outgoing_edge_ids": [],
            "incoming_edge_ids": [eid],
            "artifacts": [],
            "revision": 1,
            "gate_status": "OWED",
            "taxonomy_review": {
                "reviewed_statement_sha256": sha2,
                "topic_review": "statement-reviewed",
                "status": "CURRENT",
            },
        }
        nodes.append(n2)
        edges.append({
            "schema_version": DAG_V2_SCHEMA_VERSION,
            "edge_id": eid,
            "from_id": "MED-001",
            "to_id": "ENG-001",
            "kind": "derives",
            "is_deductive": True,
            "terms_applied": ["S0_tax_neg"],
            "edge_terms_docs": [],
            "gate_status": "LEGACY_UNATTESTED",
            "note": "Unattested cross-domain deductive edge.",
        })

    for n in nodes:
        _write_json(ws / f"dag/v2/nodes/{_shard_prefix(n['id'])}/{_fs_stem(n['id'])}.json", n)
    for e in edges:
        _write_json(ws / f"dag/v2/edges/{_shard_prefix(e['edge_id'])}/{_fs_stem(e['edge_id'])}.json", e)
    _write_json(ws / "dag/v2/indexes/terms_catalog.json", {"S0_tax_neg": "MED-001"})
    _write_json(ws / "dag/v2/indexes/source_graphs_tfqm.json", {})
    _write_json(ws / "dag/v2/manifest.json", {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "title": "F7 Negative Store",
        "description": "Negative taxonomy checks.",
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
            "supports": "F7 negative checks",
            "does_not_support": "Empirical claims",
            "narrowest_defensible_claim": "Taxonomy rejection behavior",
            "next_test_needed": "None",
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
            "terms_catalog": 1,
            "lean_modules": 1,
            "lean_theorems": 1,
        },
    })


@pytest.mark.parametrize(
    ("bad_subject", "expected_fragment"),
    [
        pytest.param({"system": "UNKNOWN_SYS", "code": "X-1"}, "unregistered subject system", id="unknown-system"),
        pytest.param({"system": "MeSH", "code": "BAD_MESH"}, "invalid for system", id="bad-code-pattern"),
        pytest.param(
            {"system": "MeSH", "code": "D004813", "key": "control-systems-engineering"},
            "maps to",
            id="mismatched-key",
        ),
    ],
)
def test_unregistered_system_and_invalid_code_pattern_fail_catalogue_and_gate(
    bad_subject: dict[str, Any],
    expected_fragment: str,
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F7: Unregistered system, bad code pattern, and key mismatch fail both catalogue.py and dag_v2_gate."""
    _materialize_tax_store(isolated_workspace, repo_root, subject=bad_subject)

    cat_res = run_python_module(
        "anomalon.omega_engine_operations.operations.dag.taxonomy.catalogue",
        ("check", "--v2-root", str(isolated_workspace / "dag/v2"), "--repo-root", str(isolated_workspace)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    )
    assert cat_res.returncode != 0

    gate_res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert gate_res.returncode == 1
    checks = {c["id"]: c for c in gate_res.json()["checks"]}
    assert checks["TAXONOMY_REVIEW_CURRENT"]["passed"] is False
    assert any(expected_fragment.lower() in f.lower() for f in checks["TAXONOMY_REVIEW_CURRENT"]["failures"])


def test_e4_cross_domain_deductive_edge_without_approved_doc_blocked(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F7/E4: Cross-domain deductive edge (MeSH -> IEEE) without APPROVED EdgeTermsDoc fails closed."""
    _materialize_tax_store(
        isolated_workspace,
        repo_root,
        subject={"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"},
        cross_domain_deductive_unattested=True,
    )
    res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res.returncode == 1
    checks = {c["id"]: c for c in res.json()["checks"]}
    assert checks["TAXONOMY_REVIEW_CURRENT"]["passed"] is False
    assert any("CROSS_DOMAIN_DEDUCTIVE_EDGE" in f for f in checks["TAXONOMY_REVIEW_CURRENT"]["failures"])


def test_e9_statement_edit_invalidates_taxonomy_review_in_catalogue_and_gate(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F7/E9: Statement edit with stale taxonomy_review.reviewed_statement_sha256 fails catalogue and gate."""
    _materialize_tax_store(
        isolated_workspace,
        repo_root,
        subject={"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"},
        reviewed_sha_override="a" * 64,
    )
    cat_res = run_python_module(
        "anomalon.omega_engine_operations.operations.dag.taxonomy.catalogue",
        ("check", "--v2-root", str(isolated_workspace / "dag/v2"), "--repo-root", str(isolated_workspace)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    )
    assert cat_res.returncode != 0
    assert "Reviewed claim changed" in cat_res.stderr

    gate_res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert gate_res.returncode == 1
    checks = {c["id"]: c for c in gate_res.json()["checks"]}
    assert any("STALE_TAXONOMY_REVIEW" in f for f in checks["TAXONOMY_REVIEW_CURRENT"]["failures"])


def test_e7_hybrid_search_pre_limit_subject_filter_and_snapshot_mixing_guards(
    sqlite_dag_db: sqlite3.Connection,
) -> None:
    """F7/E7: Pre-LIMIT subject filter overcomes 205 decoys; validator rejects snapshot mixing and leaks."""
    decoys = [
        {
            "id": f"MSC-{i:03d}",
            "code": f"M.{i:03d}",
            "title": "Epidemiology Decoy Record",
            "statement": "Epidemiology decoy record under MSC2020.",
            "statement_sha256": compute_sha256_text("Epidemiology decoy record under MSC2020."),
            "bucket": "DERIVED",
            "status_detail": "LEAN4_VERIFIED",
            "layer": "1_CORE",
            "gate_status": "APPROVED",
            "subjects": [{"system": "MSC2020", "code": "03B38"}],
            "artifacts": [],
        }
        for i in range(205)
    ]
    target = {
        "id": "MED-900",
        "code": "MED.900",
        "title": "Epidemiology Target Record",
        "statement": "Epidemiology target record under MeSH D004813.",
        "statement_sha256": compute_sha256_text("Epidemiology target record under MeSH D004813."),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_VERIFIED",
        "layer": "1_CORE",
        "gate_status": "APPROVED",
        "subjects": [{"system": "MeSH", "code": "D004813"}],
        "artifacts": [],
    }
    upsert_dag_v2_sqlite(sqlite_dag_db, {"nodes": decoys + [target], "edges": []}, snapshot_revision="rev-0001", snapshot_seq=1, is_published=True)
    hits = query_sqlite_fts_filtered(sqlite_dag_db, "Epidemiology", subject_code="D004813", limit=1)
    assert [h["claim_id"] for h in hits] == ["MED-900"]

    valid = make_valid_hybrid_search_result("D004813")
    mixed = dict(valid)
    mixed["hits"] = valid["hits"] + [
        {"claim_id": "DER-99", "snapshot_version": "rev-0002", "rrf_score": 0.5, "subjects": ["D004813"]}
    ]
    assert "SNAPSHOT_MIXING" in validate_hybrid_search_result(mixed, expected_subject="D004813").codes()

    leaked = dict(valid)
    leaked["hits"] = [{"claim_id": "DER-99", "snapshot_version": "rev-0001", "rrf_score": 0.5, "subjects": ["03B38"]}]
    assert "SUBJECT_FILTER_LEAK" in validate_hybrid_search_result(leaked, expected_subject="D004813").codes()


def test_duplicate_vocabulary_extension_key_and_malformed_registry_rejected(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F7: Duplicate vocabulary extension key and malformed subject_systems.json fail schema, catalogue, and gate."""
    _materialize_tax_store(
        isolated_workspace,
        repo_root,
        subject={"system": "MeSH", "code": "D004813", "key": "clinical-epidemiology"},
    )
    dup_ext_path = isolated_workspace / "dag/taxonomy/vocabulary_extensions/dup.json"
    _write_json(dup_ext_path, [
        {
            "key": "clinical-epidemiology",
            "system": "MeSH",
            "code": "D004813",
            "label": "Duplicate Key",
            "url": "https://meshb.nlm.nih.gov/record/ui?ui=D004813",
            "title_pattern": "epidemiolog",
        }
    ])

    cat_res = run_python_module(
        "anomalon.omega_engine_operations.operations.dag.taxonomy.catalogue",
        ("check", "--v2-root", str(isolated_workspace / "dag/v2"), "--repo-root", str(isolated_workspace)),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    )
    assert cat_res.returncode != 0

    gate_res = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert gate_res.returncode == 1
    receipt = gate_res.json()
    assert receipt["status"] == "QUARANTINED"
    checks = {c["id"]: c for c in receipt["checks"]}
    assert checks["SCHEMA_VALID"]["passed"] is False
    assert any("Duplicate vocabulary key" in f for f in checks["SCHEMA_VALID"]["failures"])

    # Remove duplicate extension and test malformed subject_systems.json registries
    dup_ext_path.unlink()
    tax_schema = json.loads((repo_root / "dag/v2/schemas/taxonomy_extension.schema.json").read_text(encoding="utf-8"))
    tax_validator = Draft202012Validator(tax_schema)

    systems_path = isolated_workspace / "dag/taxonomy/subject_systems.json"
    orig_systems = json.loads(systems_path.read_text(encoding="utf-8"))

    # 1. Missing required cross_domain_default_edge -> fails taxonomy_extension.schema.json and quarantines gate
    missing_field_systems = [dict(s) for s in orig_systems]
    missing_field_systems[0].pop("cross_domain_default_edge")
    assert list(tax_validator.iter_errors(missing_field_systems))
    _write_json(systems_path, missing_field_systems)
    res_missing = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_missing.returncode == 1
    assert res_missing.json()["status"] == "QUARANTINED"
    checks_missing = {c["id"]: c for c in res_missing.json()["checks"]}
    assert checks_missing["SCHEMA_VALID"]["passed"] is False

    # 2. Invalid code_pattern regex "[unclosed" -> BLOCKED on SCHEMA_VALID
    bad_regex_systems = [dict(s) for s in orig_systems]
    bad_regex_systems[0]["code_pattern"] = "[unclosed"
    _write_json(systems_path, bad_regex_systems)
    res_regex = run_dag_v2_gate(
        isolated_workspace / "dag/v2",
        repo_root=repo_root,
        workspace_root=isolated_workspace,
        extra_args=("--repo-root", str(isolated_workspace), "--mode", "strict", "--json"),
    )
    assert res_regex.returncode == 1
    assert res_regex.json()["status"] == "BLOCKED"
    checks_regex = {c["id"]: c for c in res_regex.json()["checks"]}
    assert checks_regex["SCHEMA_VALID"]["passed"] is False
    assert any("invalid code_pattern '[unclosed'" in f for f in checks_regex["SCHEMA_VALID"]["failures"])


def test_m2_sql_migrations_and_pg_verifier_contracts(
    isolated_workspace: Path,
    repo_root: Path,
) -> None:
    """F7 (M2): SQL migrations declare claim_subjects & hybrid_search_claims_filtered; PG verifier exists."""
    sql_dir = repo_root / "apps/codex_reader/sql/migrations"
    sql_files = sorted(sql_dir.glob("*.sql"))
    atlas_sql = repo_root / "apps/codex_search/atlas/supabase_research_memory_schema.sql"
    summary = inspect_sql_migrations([*sql_files, atlas_sql])
    assert summary["has_hybrid_filtered"] is True, (
        "M2 SQL migration missing `hybrid_search_claims_filtered` (F7/E7)"
    )
    assert summary["has_snapshot_seq"] is True, (
        "M2 SQL migration missing `snapshot_seq` (PR #572 / E7)"
    )

    pg_verifier = run_python_module(
        "apps.codex_search.atlas.verify_postgres_schema_migration",
        ("--help",),
        cwd=repo_root,
        workspace_root=isolated_workspace,
    )
    pg_verifier.require_ok("PR #572 isolated Postgres schema migration verifier CLI")
