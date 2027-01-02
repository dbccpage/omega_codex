"""G1 acceptance and adversarial negative-control tests for PaperFromDagCompiler (T1 & T2).

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.dag_compile import PaperCompileRequest
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.dag_v2_fs_reader import DagV2FsReader
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.deposit_envelope_builder import DepositEnvelopeBuilder
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_from_dag_compiler import PaperFromDagCompiler


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def _build_g1_workspace(ws: Path) -> None:
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts", "evidence", "indexes"):
        (ws / "dag" / "v2" / sub).mkdir(parents=True, exist_ok=True)
    (ws / "dag" / "taxonomy").mkdir(parents=True, exist_ok=True)
    (ws / "lean" / "OmegaCodex").mkdir(parents=True, exist_ok=True)

    lean_path = ws / "lean" / "OmegaCodex" / "Demo.lean"
    lean_bytes = b"theorem demo_sound : True := trivial\n"
    lean_path.write_bytes(lean_bytes)

    receipt = {
        "schema_version": "omega_codex.dag_v2_gate_receipt/1",
        "target_id": "DER-10",
        "target_kind": "node",
        "status": "PASS",
        "checks": [
            {"name": n, "status": "PASS", "detail": "ok"}
            for n in (
                "SCHEMA_VALID",
                "BIDIRECTIONAL_LINK_INTACT",
                "ACYCLIC_DEDUCTIVE",
                "TERMS_SUPPLIED",
                "EDGE_DOCS_COMPLETE",
                "LOCATOR_HASH_VALID",
                "LEAN_AXIOM_AND_RECEIPT_VALID",
                "RUST_RECEIPT_VALID",
                "TAXONOMY_REVIEW_CURRENT",
            )
        ],
        "lean_verification": {
            "toolchain": "leanprover/lean4:v4.33.0",
            "axioms": ["propext", "Quot.sound"],
            "uses_sorry": False,
        },
        "receipt_sha256": _sha256_text("DER-10-PASS"),
        "evaluated_at_utc": "2026-11-26T00:00:00Z",
    }
    (ws / "dag" / "v2" / "receipts" / "lean_der10.json").write_text(
        json.dumps(receipt, indent=2), encoding="utf-8"
    )

    edge_id = "EDGE::OWE-01::supplies_terms::DER-10"
    owe_stmt = "Host terms S0_host supplied."
    der_stmt = "Derived theorem holds under S0_host."
    owe_01 = {
        "schema_version": "2.0.0",
        "id": "OWE-01",
        "code": "S0.1",
        "title": "Host Terms",
        "statement": owe_stmt,
        "statement_sha256": _sha256_text(owe_stmt),
        "bucket": "OWED",
        "status_detail": "SUPPLIED_HOST_TERMS",
        "layer": "0_HOST",
        "holds_on": ["S0_host"],
        "defines_terms": ["S0_host"],
        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
        "outgoing_edge_ids": [edge_id],
        "incoming_edge_ids": [],
        "artifacts": [],
        "revision": 1,
        "gate_status": "APPROVED",
    }
    der_10 = {
        "schema_version": "2.0.0",
        "id": "DER-10",
        "code": "D4.10",
        "title": "Derived Theorem",
        "statement": der_stmt,
        "statement_sha256": _sha256_text(der_stmt),
        "bucket": "DERIVED",
        "status_detail": "LEAN4_VERIFIED",
        "layer": "4_CORE",
        "holds_on": ["S0_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [edge_id],
        "artifacts": [
            {
                "kind": "lean_decl",
                "role": "lean_theorems",
                "module": "OmegaCodex.Demo",
                "file": "lean/OmegaCodex/Demo.lean",
                "theorems": ["demo_sound"],
                "receipt_path": "dag/v2/receipts/lean_der10.json",
                "allowed_axioms": ["propext", "Quot.sound"],
                "source_sha256": _sha256_bytes(lean_bytes),
            }
        ],
        "revision": 1,
        "gate_status": "APPROVED",
    }
    edge = {
        "schema_version": "2.0.0",
        "edge_id": edge_id,
        "from_id": "OWE-01",
        "to_id": "DER-10",
        "kind": "supplies_terms",
        "is_deductive": True,
        "terms_applied": ["S0_host"],
        "edge_terms_docs": [
            {
                "doc_id": "DOC-10",
                "title": "Host Supply Doc",
                "rule_ids": ["RULE_1"],
                "terms_applied": ["S0_host"],
                "rationale": "Supplies S0_host.",
                "countermodels_and_excluded_scope": ["Fails outside S0_host."],
                "witness_locators": [],
                "approval_status": "APPROVED",
                "doc_sha256": _sha256_text("DOC-10"),
            }
        ],
        "gate_status": "APPROVED",
        "note": "Supplies terms",
    }
    (ws / "dag" / "v2" / "manifest.json").write_text(
        json.dumps({"schema_version": "2.0.0", "snapshot_seq": 1, "snapshot_revision": "rev-g1"}),
        encoding="utf-8",
    )
    (ws / "dag" / "v2" / "indexes" / "terms_catalog.json").write_text(
        json.dumps(
            {
                "terms": {
                    "S0_host": "Declared host terms",
                    "T_catalog_only": "Listed in catalog but never supplied by any upstream node",
                }
            }
        ),
        encoding="utf-8",
    )
    (ws / "dag" / "v2" / "nodes" / "OWE-01.json").write_text(json.dumps(owe_01), encoding="utf-8")
    (ws / "dag" / "v2" / "nodes" / "DER-10.json").write_text(json.dumps(der_10), encoding="utf-8")
    (ws / "dag" / "v2" / "edges" / "EDGE__OWE-01__supplies_terms__DER-10.json").write_text(
        json.dumps(edge), encoding="utf-8"
    )
    (ws / "dag" / "taxonomy" / "vocabulary.json").write_text(
        json.dumps({"subject_systems": {"MSC2020": {"domain": "Mathematics", "codes": ["68Q45"]}}}),
        encoding="utf-8",
    )


def test_t1_catalog_term_membership_never_supplies_terms(tmp_path: Path) -> None:
    """T1.1 negative control: terms_catalog membership must not bypass actual upstream term supply."""
    ws = tmp_path / "ws_catalog_bypass"
    _build_g1_workspace(ws)

    # Put a term that IS in terms_catalog.json onto DER-10 without any upstream supplier
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    der10 = json.loads(der10_path.read_text(encoding="utf-8"))
    der10["holds_on"] = ["S0_host", "T_catalog_only"]
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    res = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_cat")))
    assert res.is_err, "Catalog membership must never supply terms for DERIVED nodes"
    err = res.unwrap_err()
    assert err.code == "TERMS_SUPPLIED_VIOLATION"
    assert "T_catalog_only" in err.details.get("missing_terms", [])

    # Also verify a root DERIVED node with no incoming deductive edges cannot rely on catalog terms
    root_stmt = "Root derived claim using catalog-only term."
    (ws / "dag" / "v2" / "nodes" / "DER-ROOT.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "DER-ROOT",
                "code": "D0.ROOT",
                "title": "Root Derived",
                "statement": root_stmt,
                "statement_sha256": _sha256_text(root_stmt),
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "1_CORE",
                "holds_on": ["T_catalog_only"],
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
    res_root = compiler.compile(PaperCompileRequest(dag_ids=("DER-ROOT",), out_dir=str(tmp_path / "out_root")))
    assert res_root.is_err and res_root.unwrap_err().code == "TERMS_SUPPLIED_VIOLATION"


def test_t1_claim_correspondence_blocks_der49_mismatch_and_requires_explicit_review(tmp_path: Path) -> None:
    """T1.2 negative controls: matching SHA-256 and PASS receipt cannot override scope mismatch."""
    ws = tmp_path / "ws_correspondence"
    _build_g1_workspace(ws)
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    orig_der10 = json.loads(der10_path.read_text(encoding="utf-8"))

    # 1. Explicit MISMATCH claim_alignment -> BLOCKED even with valid file/SHA-256/receipt
    mismatch_node = json.loads(json.dumps(orig_der10))
    mismatch_node["claim_alignment"] = {
        "status": "MISMATCH",
        "reviewed": "2026-11-26",
        "note": "DER-49 class: broad matrix statement vs three arithmetic/dimension checks.",
    }
    der10_path.write_text(json.dumps(mismatch_node), encoding="utf-8")
    err_mismatch = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_mis")))
    assert err_mismatch.is_err and err_mismatch.unwrap_err().code == "CLAIM_CORRESPONDENCE_VIOLATION"

    # 2. Unresolved discrepancy_record without MATCHED claim_alignment -> BLOCKED
    disc_node = json.loads(json.dumps(orig_der10))
    disc_node["discrepancy_record"] = {
        "recorded": "2026-11-26",
        "previous_statement": "Broad claim",
        "finding": "Narrow arithmetic check only.",
    }
    der10_path.write_text(json.dumps(disc_node), encoding="utf-8")
    err_disc = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_disc")))
    assert err_disc.is_err and err_disc.unwrap_err().code == "CLAIM_CORRESPONDENCE_VIOLATION"

    # 3. Stale claim_alignment.reviewed_statement_sha256 -> BLOCKED
    stale_node = json.loads(json.dumps(orig_der10))
    stale_node["claim_alignment"] = {
        "status": "MATCHED",
        "reviewed_statement_sha256": "0" * 64,
    }
    der10_path.write_text(json.dumps(stale_node), encoding="utf-8")
    err_stale = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_stale")))
    assert err_stale.is_err and err_stale.unwrap_err().code == "CLAIM_CORRESPONDENCE_VIOLATION"

    # 4. Locator-level correspondence_status MISMATCH -> BLOCKED
    loc_bad = json.loads(json.dumps(orig_der10))
    loc_bad["artifacts"][0]["correspondence_status"] = "MISMATCH"
    der10_path.write_text(json.dumps(loc_bad), encoding="utf-8")
    err_loc = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_loc")))
    assert err_loc.is_err and err_loc.unwrap_err().code == "CLAIM_CORRESPONDENCE_VIOLATION"

    # 5. Strict G1 mode refuses absent claim_alignment on DERIVED node with Lean/Rust artifacts
    der10_path.write_text(json.dumps(orig_der10), encoding="utf-8")
    err_unrev = compiler.compile(
        PaperCompileRequest(
            dag_ids=("DER-10",),
            out_dir=str(tmp_path / "out_unrev"),
            require_explicit_correspondence=True,
        )
    )
    assert err_unrev.is_err and err_unrev.unwrap_err().code == "CLAIM_CORRESPONDENCE_UNREVIEWED"

    # 6. Explicit MATCHED claim_alignment bound to current statement_sha256 passes strict mode
    matched_node = json.loads(json.dumps(orig_der10))
    matched_node["claim_alignment"] = {
        "status": "MATCHED",
        "reviewed_statement_sha256": orig_der10["statement_sha256"],
        "note": "Declaration scope matches claim statement.",
    }
    der10_path.write_text(json.dumps(matched_node), encoding="utf-8")
    ok_strict = compiler.compile(
        PaperCompileRequest(
            dag_ids=("DER-10",),
            out_dir=str(tmp_path / "out_strict_ok"),
            require_explicit_correspondence=True,
        )
    )
    assert ok_strict.is_ok


def test_t2_compiler_discharged_terms_and_alternative_premise_groups(tmp_path: Path) -> None:
    """T2.1: Discharged temporary hypotheses do not leak downstream, and alternative routes do not cross-contaminate."""
    ws = tmp_path / "ws_discharge"
    _build_g1_workspace(ws)

    # Add temporary hypothesis OWE-TEMP supplying T_temp -> DER-MID -> DER-FINAL (discharges T_temp)
    e1 = "EDGE::OWE-01::supplies_terms::DER-MID"
    e2 = "EDGE::OWE-TEMP::supplies_terms::DER-MID"
    e3 = "EDGE::DER-MID::derives::DER-FINAL"

    owe01_path = ws / "dag" / "v2" / "nodes" / "OWE-01.json"
    owe01 = json.loads(owe01_path.read_text(encoding="utf-8"))
    owe01["outgoing_edge_ids"].append(e1)
    owe01_path.write_text(json.dumps(owe01), encoding="utf-8")

    owe_temp_stmt = "Temporary local assumption T_temp."
    (ws / "dag" / "v2" / "nodes" / "OWE-TEMP.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "OWE-TEMP",
                "code": "S0.TEMP",
                "title": "Temporary Assumption",
                "statement": owe_temp_stmt,
                "statement_sha256": _sha256_text(owe_temp_stmt),
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "0_HOST",
                "holds_on": ["T_temp"],
                "defines_terms": ["T_temp"],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [e2],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )

    mid_stmt = "Intermediate step under S0_host and T_temp."
    (ws / "dag" / "v2" / "nodes" / "DER-MID.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "DER-MID",
                "code": "D1.MID",
                "title": "Mid Step",
                "statement": mid_stmt,
                "statement_sha256": _sha256_text(mid_stmt),
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "4_CORE",
                "holds_on": ["S0_host", "T_temp"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [e3],
                "incoming_edge_ids": [e1, e2],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )

    final_stmt = "Final theorem holding on S0_host after discharging T_temp."
    (ws / "dag" / "v2" / "nodes" / "DER-FINAL.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "DER-FINAL",
                "code": "D2.FINAL",
                "title": "Final Step",
                "statement": final_stmt,
                "statement_sha256": _sha256_text(final_stmt),
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "4_CORE",
                "holds_on": ["S0_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [e3],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )

    doc = {
        "doc_id": "DOC-DISCH",
        "title": "Discharge Rule Doc",
        "rule_ids": ["RULE_DISCHARGE"],
        "terms_applied": ["S0_host"],
        "rationale": "Discharges local assumption T_temp.",
        "countermodels_and_excluded_scope": ["Fails outside S0_host."],
        "witness_locators": [],
        "approval_status": "APPROVED",
        "doc_sha256": _sha256_text("DOC-DISCH"),
    }
    for eid, frm, to, kind, terms, discharged in (
        (e1, "OWE-01", "DER-MID", "supplies_terms", ["S0_host"], []),
        (e2, "OWE-TEMP", "DER-MID", "supplies_terms", ["T_temp"], []),
        (e3, "DER-MID", "DER-FINAL", "derives", ["S0_host"], ["T_temp"]),
    ):
        payload = {
            "schema_version": "2.0.0",
            "edge_id": eid,
            "from_id": frm,
            "to_id": to,
            "kind": kind,
            "is_deductive": True,
            "terms_applied": terms,
            "edge_terms_docs": [doc],
            "gate_status": "APPROVED",
            "note": "route step",
        }
        if discharged:
            payload["discharged_terms"] = discharged
        (ws / "dag" / "v2" / "edges" / f"{eid.replace('::', '__')}.json").write_text(
            json.dumps(payload), encoding="utf-8"
        )

    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    res = compiler.compile(PaperCompileRequest(dag_ids=("DER-FINAL",), out_dir=str(tmp_path / "out_disch")))
    assert res.is_ok, res
    cards = {c["claim_id"]: c for c in res.unwrap().claim_cards}
    assert "T_temp" in cards["DER-MID"]["holds_on"]
    assert cards["DER-FINAL"]["holds_on"] == ["S0_host"]
    assert "T_temp" not in cards["DER-FINAL"]["holds_on"]


def test_t1_t2_computational_check_classification_and_premise_group_isolation(tmp_path: Path) -> None:
    """Verify LEAN_ANCHORED_COMPUTATIONAL_CHECK classification and non-contaminating premise groups."""
    from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.claim_ledger import ClaimStatus
    from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.dag_compile import CompiledClaimCard

    ws = tmp_path / "ws_groups"
    _build_g1_workspace(ws)
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())

    # 1. Computational check evidence_class must not be classified as FORMAL_LEAN4
    sample_card = CompiledClaimCard(
        claim_id="DER-10",
        title="Sample",
        statement="Bounded check.",
        bucket="DERIVED",
        claim_strength="ESTABLISHED",
        has_owed_dependency=False,
        holds_on=("S0_host",),
        countermodel="Excluded outside S0_host.",
        artifacts=({"kind": "lean_decl", "module": "M", "file": "f.lean", "theorems": ["t"]},),
    )
    assert (
        compiler._classify_claim_status(sample_card, {"evidence_class": "LEAN_ANCHORED_COMPUTATIONAL_CHECK"})
        == ClaimStatus.EXACT_SOLVER
    )
    assert (
        compiler._classify_claim_status(sample_card, {"evidence_class": "FORMALLY_CORRESPONDENT"})
        == ClaimStatus.FORMAL_LEAN4
    )

    # 2. Two alternative premise_group_ids: G1 (OWE-01 -> S0_host) vs G2 (OWE-ALT -> T_alt_only)
    e1_path = ws / "dag" / "v2" / "edges" / "EDGE__OWE-01__supplies_terms__DER-10.json"
    e1 = json.loads(e1_path.read_text(encoding="utf-8"))
    e1["premise_group_ids"] = ["G1_CLEAN"]
    e1_path.write_text(json.dumps(e1), encoding="utf-8")

    e2_id = "EDGE::OWE-ALT::supplies_terms::DER-10"
    alt_stmt = "Alternative route host term T_alt_only."
    (ws / "dag" / "v2" / "nodes" / "OWE-ALT.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "OWE-ALT",
                "code": "S0.ALT",
                "title": "Alt Host",
                "statement": alt_stmt,
                "statement_sha256": _sha256_text(alt_stmt),
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "0_HOST",
                "holds_on": ["T_alt_only"],
                "defines_terms": ["T_alt_only"],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [e2_id],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )
    e2 = json.loads(json.dumps(e1))
    e2["edge_id"] = e2_id
    e2["from_id"] = "OWE-ALT"
    e2["terms_applied"] = ["T_alt_only"]
    e2["premise_group_ids"] = ["G2_ALT"]
    (ws / "dag" / "v2" / "edges" / "EDGE__OWE-ALT__supplies_terms__DER-10.json").write_text(
        json.dumps(e2), encoding="utf-8"
    )
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    der10 = json.loads(der10_path.read_text(encoding="utf-8"))
    der10["incoming_edge_ids"].append(e2_id)
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    res = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_grp")))
    assert res.is_ok, res
    cards = {c["claim_id"]: c for c in res.unwrap().claim_cards}
    assert cards["DER-10"]["holds_on"] == ["S0_host"]
    assert "T_alt_only" not in cards["DER-10"]["holds_on"]


def test_t1_cross_group_term_leakage_negative_control(tmp_path: Path) -> None:
    """G1 hardening negative control: DER-10 requiring terms split across two alternative premise groups must FAIL."""
    ws = tmp_path / "ws_cross_group_leak"
    _build_g1_workspace(ws)

    # Group G1_CLEAN supplies ONLY S0_host; Group G2_ALT supplies ONLY T_alt_only.
    e1_path = ws / "dag" / "v2" / "edges" / "EDGE__OWE-01__supplies_terms__DER-10.json"
    e1 = json.loads(e1_path.read_text(encoding="utf-8"))
    e1["premise_group_ids"] = ["G1_CLEAN"]
    e1_path.write_text(json.dumps(e1), encoding="utf-8")

    e2_id = "EDGE::OWE-ALT::supplies_terms::DER-10"
    alt_stmt = "Alternative route supplies T_alt_only."
    (ws / "dag" / "v2" / "nodes" / "OWE-ALT.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "OWE-ALT",
                "code": "S0.ALT",
                "title": "Alt Host",
                "statement": alt_stmt,
                "statement_sha256": _sha256_text(alt_stmt),
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "0_HOST",
                "holds_on": ["T_alt_only"],
                "defines_terms": ["T_alt_only"],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [e2_id],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )
    e2 = json.loads(json.dumps(e1))
    e2["edge_id"] = e2_id
    e2["from_id"] = "OWE-ALT"
    e2["terms_applied"] = ["T_alt_only"]
    e2["premise_group_ids"] = ["G2_ALT"]
    (ws / "dag" / "v2" / "edges" / "EDGE__OWE-ALT__supplies_terms__DER-10.json").write_text(
        json.dumps(e2), encoding="utf-8"
    )

    # DER-10 demands BOTH S0_host and T_alt_only — neither route individually supplies both!
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    der10 = json.loads(der10_path.read_text(encoding="utf-8"))
    der10["incoming_edge_ids"].append(e2_id)
    der10["holds_on"] = ["S0_host", "T_alt_only"]
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    res = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_leak")))
    assert res.is_err, "Cross-group term borrowing across alternative premise_group_ids must be rejected"
    err = res.unwrap_err()
    assert err.code == "TERMS_SUPPLIED_VIOLATION"
    assert err.details.get("route_count") == 2


def test_t1_cross_route_owed_and_term_supply_conflation_negative_control(tmp_path: Path) -> None:
    """Negative control: an OWED route supplying T_a plus a clean route missing T_a must NOT compile as ESTABLISHED."""
    ws = tmp_path / "ws_cross_route_owed"
    _build_g1_workspace(ws)

    # Make OWE-01 an unresolved OPEN_PROOF_OBLIGATION supplying S0_host in group G1_OWED
    owe01_path = ws / "dag" / "v2" / "nodes" / "OWE-01.json"
    owe01 = json.loads(owe01_path.read_text(encoding="utf-8"))
    owe01["status_detail"] = "OPEN_PROOF_OBLIGATION"
    owe01_path.write_text(json.dumps(owe01), encoding="utf-8")

    e1_path = ws / "dag" / "v2" / "edges" / "EDGE__OWE-01__supplies_terms__DER-10.json"
    e1 = json.loads(e1_path.read_text(encoding="utf-8"))
    e1["premise_group_ids"] = ["G1_OWED"]
    e1_path.write_text(json.dumps(e1), encoding="utf-8")

    # Add a clean APPROVED premise OWE-CLEAN supplying ONLY T_other (NOT S0_host!) in group G2_CLEAN
    e2_id = "EDGE::OWE-CLEAN::supplies_terms::DER-10"
    clean_stmt = "Clean host supplies T_other only."
    (ws / "dag" / "v2" / "nodes" / "OWE-CLEAN.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "OWE-CLEAN",
                "code": "S0.CLN",
                "title": "Clean Host",
                "statement": clean_stmt,
                "statement_sha256": _sha256_text(clean_stmt),
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "0_HOST",
                "holds_on": ["T_other"],
                "defines_terms": ["T_other"],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [e2_id],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )
    e2 = json.loads(json.dumps(e1))
    e2["edge_id"] = e2_id
    e2["from_id"] = "OWE-CLEAN"
    e2["terms_applied"] = ["T_other"]
    e2["premise_group_ids"] = ["G2_CLEAN"]
    (ws / "dag" / "v2" / "edges" / "EDGE__OWE-CLEAN__supplies_terms__DER-10.json").write_text(
        json.dumps(e2), encoding="utf-8"
    )
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    der10 = json.loads(der10_path.read_text(encoding="utf-8"))
    der10["incoming_edge_ids"].append(e2_id)
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    # Must FAIL with allow_conditional=False (no single route is both clean and term-supplied!)
    err_res = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_err")))
    assert err_res.is_err, "Cross-route conflation between OWED term-supplier and clean non-supplier must be rejected"
    assert err_res.unwrap_err().code == "ESTABLISHED_ON_OWED"

    # With allow_conditional=True, DER-10 must be CONDITIONAL on S0_host (from G1_OWED), never ESTABLISHED
    cond_res = compiler.compile(
        PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_cond"), allow_conditional=True)
    )
    assert cond_res.is_ok, cond_res
    cards = {c["claim_id"]: c for c in cond_res.unwrap().claim_cards}
    assert cards["DER-10"]["claim_strength"] == "CONDITIONAL"
    assert cards["DER-10"]["has_owed_dependency"] is True
    assert cards["DER-10"]["holds_on"] == ["S0_host"]


def test_p1_3_compiler_rejects_discharged_conclusion_holds_on(tmp_path: Path) -> None:
    """P1 #3: Compiler fails closed when an incoming edge discharges a term that conclusion holds_on still requires."""
    ws = tmp_path / "ws_disch_p1_3"
    _build_g1_workspace(ws)
    e_path = ws / "dag" / "v2" / "edges" / "EDGE__OWE-01__supplies_terms__DER-10.json"
    edge = json.loads(e_path.read_text(encoding="utf-8"))
    edge["discharged_terms"] = ["S0_host"]
    e_path.write_text(json.dumps(edge), encoding="utf-8")

    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    res = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "out_disch_fail")))
    assert res.is_err
    assert res.unwrap_err().code == "TERMS_SUPPLIED_VIOLATION"


def test_p2_6_compiler_7_joint_parents_and_budget_exhausted(tmp_path: Path) -> None:
    """P2 #6: Compiler succeeds for 7 joint parents (>64 combos) and reports TERMS_SEARCH_BUDGET_EXHAUSTED past 4096."""
    def _mk_doc(doc_id: str, terms: list[str]) -> dict[str, object]:
        return {
            "doc_id": doc_id,
            "title": f"Doc {doc_id}",
            "rule_ids": ["R1"],
            "terms_applied": terms,
            "rationale": f"Doc {doc_id}.",
            "countermodels_and_excluded_scope": ["Outside scope."],
            "witness_locators": [],
            "approval_status": "APPROVED",
            "doc_sha256": _sha256_text(doc_id),
        }

    def _seed_joint_workspace(target_ws: Path, count: int, prefix: str) -> str:
        for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts"):
            (target_ws / "dag" / "v2" / sub).mkdir(parents=True, exist_ok=True)
        (target_ws / "dag" / "v2" / "manifest.json").write_text(
            json.dumps({"schema_version": "2.0.0", "snapshot_seq": 1, "snapshot_revision": f"rev-{prefix}"}),
            encoding="utf-8",
        )
        s0_out: list[str] = []
        join_id = f"JOIN-{prefix}"
        join_in: list[str] = []
        for k in range(count):
            a_id, b_id, p_id = f"{prefix}-A-{k}", f"{prefix}-B-{k}", f"{prefix}-P-{k}"
            ea = f"EDGE::{a_id}::derives::{p_id}"
            eb = f"EDGE::{b_id}::derives::{p_id}"
            es = f"EDGE::S0-{prefix}::supplies_terms::{p_id}"
            et = f"EDGE::{p_id}::derives::{join_id}"
            s0_out.append(es)
            for nid, term, out_e in (
                (a_id, f"{prefix}_AA_{k}", ea),
                (b_id, f"{prefix}_BB_{k}", eb),
            ):
                (target_ws / "dag" / "v2" / "nodes" / f"{nid}.json").write_text(
                    json.dumps(
                        {
                            "schema_version": "2.0.0",
                            "id": nid,
                            "code": nid,
                            "title": nid,
                            "statement": nid,
                            "statement_sha256": _sha256_text(nid),
                            "bucket": "OWED",
                            "status_detail": "SUPPLIED_HOST_TERMS",
                            "layer": "0_HOST",
                            "holds_on": [term],
                            "defines_terms": [term],
                            "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                            "outgoing_edge_ids": [out_e],
                            "incoming_edge_ids": [],
                            "artifacts": [],
                            "revision": 1,
                            "gate_status": "APPROVED",
                        }
                    ),
                    encoding="utf-8",
                )
            (target_ws / "dag" / "v2" / "nodes" / f"{p_id}.json").write_text(
                json.dumps(
                    {
                        "schema_version": "2.0.0",
                        "id": p_id,
                        "code": p_id,
                        "title": p_id,
                        "statement": p_id,
                        "statement_sha256": _sha256_text(p_id),
                        "bucket": "DERIVED",
                        "status_detail": "RUST_VERIFIED",
                        "layer": "1_CORE",
                        "holds_on": ["S0_host"],
                        "defines_terms": [],
                        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                        "outgoing_edge_ids": [et],
                        "incoming_edge_ids": [ea, eb, es],
                        "artifacts": [],
                        "revision": 1,
                        "gate_status": "APPROVED",
                    }
                ),
                encoding="utf-8",
            )
            for eid, frm, to, kind, pg, terms in (
                (ea, a_id, p_id, "derives", ["GA"], [f"{prefix}_AA_{k}"]),
                (eb, b_id, p_id, "derives", ["GB"], [f"{prefix}_BB_{k}"]),
                (es, f"S0-{prefix}", p_id, "supplies_terms", [], ["S0_host"]),
                (et, p_id, join_id, "derives", ["GJ"], []),
            ):
                (target_ws / "dag" / "v2" / "edges" / f"{eid.replace('::', '__')}.json").write_text(
                    json.dumps(
                        {
                            "schema_version": "2.0.0",
                            "edge_id": eid,
                            "from_id": frm,
                            "to_id": to,
                            "kind": kind,
                            "is_deductive": True,
                            "premise_group_ids": pg,
                            "terms_applied": terms,
                            "edge_terms_docs": [_mk_doc(f"DOC-{eid}", terms or ["S0_host"])],
                            "gate_status": "APPROVED",
                            "note": prefix,
                        }
                    ),
                    encoding="utf-8",
                )
            join_in.append(et)

        (target_ws / "dag" / "v2" / "nodes" / f"S0-{prefix}.json").write_text(
            json.dumps(
                {
                    "schema_version": "2.0.0",
                    "id": f"S0-{prefix}",
                    "code": f"S0-{prefix}",
                    "title": f"Host {prefix}",
                    "statement": "Host S0_host",
                    "statement_sha256": _sha256_text("Host S0_host"),
                    "bucket": "OWED",
                    "status_detail": "SUPPLIED_HOST_TERMS",
                    "layer": "0_HOST",
                    "holds_on": ["S0_host"],
                    "defines_terms": ["S0_host"],
                    "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                    "outgoing_edge_ids": s0_out,
                    "incoming_edge_ids": [],
                    "artifacts": [],
                    "revision": 1,
                    "gate_status": "APPROVED",
                }
            ),
            encoding="utf-8",
        )
        (target_ws / "dag" / "v2" / "nodes" / f"{join_id}.json").write_text(
            json.dumps(
                {
                    "schema_version": "2.0.0",
                    "id": join_id,
                    "code": join_id,
                    "title": join_id,
                    "statement": f"{join_id} statement.",
                    "statement_sha256": _sha256_text(f"{join_id} statement."),
                    "bucket": "DERIVED",
                    "status_detail": "RUST_VERIFIED",
                    "layer": "2_CORE",
                    "holds_on": ["S0_host"] + [f"{prefix}_BB_{k}" for k in range(count)],
                    "defines_terms": [],
                    "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                    "outgoing_edge_ids": [],
                    "incoming_edge_ids": join_in,
                    "artifacts": [],
                    "revision": 1,
                    "gate_status": "APPROVED",
                }
            ),
            encoding="utf-8",
        )
        return join_id

    ws = tmp_path / "ws_7_parents"
    j7_id = _seed_joint_workspace(ws, 7, "J7")
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    res_7 = compiler.compile(PaperCompileRequest(dag_ids=(j7_id,), out_dir=str(tmp_path / "out_7p")))
    assert res_7.is_ok, res_7

    ws_13 = tmp_path / "ws_13_parents"
    j13_id = _seed_joint_workspace(ws_13, 13, "J13")
    compiler_13 = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws_13), export_port=DepositEnvelopeBuilder())
    res_13 = compiler_13.compile(PaperCompileRequest(dag_ids=(j13_id,), out_dir=str(tmp_path / "out_13p")))
    assert res_13.is_err
    assert res_13.unwrap_err().code == "TERMS_SEARCH_BUDGET_EXHAUSTED"
