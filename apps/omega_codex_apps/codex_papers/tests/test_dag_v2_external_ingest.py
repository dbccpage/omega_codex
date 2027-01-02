"""External-ingest rights, attribution, and modality tests moved out of the G1 route suite.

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
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.route_term_evaluation import verify_claim_correspondence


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


def test_t5_distinct_external_results_same_sha256_unplaced_rights_and_consumers(tmp_path: Path) -> None:
    """G2/T5: Two results by two authors sharing one source_sha256, unplaced intake, metadata-only rights, attribution, and consumer lookup."""
    from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.external_ingest import (
        DisclosureTerms,
        ExternalEdition,
        ExternalResult,
        ExternalWork,
        IngestSourceRequest,
        LocalContributionRole,
        ModalityRightsStatus,
        RightsPolicy,
    )
    from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.cas_ingest_store import CasIngestStore
    from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.source_parsers import DeterministicSourceParser
    from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.external_ingestion_pipeline import (
        ExternalIngestionPipeline,
        find_external_result_consumers,
    )

    ws = tmp_path / "ws_t5"
    _build_g1_workspace(ws)
    reader = DagV2FsReader(workspace_root=ws)
    pipeline = ExternalIngestionPipeline(
        reader=reader,
        cas_store=CasIngestStore(workspace_root=ws),
        parser=DeterministicSourceParser(),
    )

    shared_secret_body = (
        "# Proceedings Anthology\n"
        "SECRET_PROPRIETARY_PARAGRAPH_ALPHA_9911: Alice proves Theorem 2.1.\n"
        "SECRET_PROPRIETARY_PARAGRAPH_BETA_8822: Bob proves Theorem 4.3.\n"
    )
    shared_sha = _sha256_bytes(shared_secret_body.encode("utf-8"))

    work = ExternalWork(
        work_id="WORK-ANTHOLOGY-2026",
        title="Finite Obstruction Anthology",
        original_creators=("Alice Researcher", "Bob Mathematician"),
        preferred_credit="Researcher & Mathematician (2026)",
        canonical_uri="https://doi.org/10.5555/anthology.2026",
    )
    edition = ExternalEdition(
        edition_id="ED-2026-V1",
        work_id=work.work_id,
        version_or_commit="v1.0",
        source_sha256=shared_sha,
    )

    # 1. Ingest Result A (Alice) with UNKNOWN prose rights -> metadata-only, unplaced!
    res_a = pipeline.ingest(
        IngestSourceRequest(
            attach_to=None,
            allow_unplaced=True,
            scheme="doi",
            identifier="10.5555/anthology.2026",
            filename="anthology.md",
            content=shared_secret_body,
            external_work=work,
            external_edition=edition,
            external_result=ExternalResult(
                result_id="EXT-RES-ALICE-2.1",
                work_id=work.work_id,
                edition_id=edition.edition_id,
                pinpoint_citation="Ch. 2, Theorem 2.1, p. 14",
                result_creators=("Alice Researcher",),
                title="Alice Local Compatibility Lemma",
                local_contribution_role=LocalContributionRole.COMPARES.value,
            ),
            rights_policy=RightsPolicy(
                prose_rights=ModalityRightsStatus.UNKNOWN.value,
                code_rights=ModalityRightsStatus.UNKNOWN.value,
                data_rights=ModalityRightsStatus.UNKNOWN.value,
                disclosure_terms=DisclosureTerms.PRIVATE_IDEA.value,
            ),
            local_contributors=("Jeremy Local",),
        )
    )
    assert res_a.is_ok, res_a
    prop_a = res_a.unwrap()
    node_a = prop_a.new_nodes[0]
    assert prop_a.new_edges == ()
    assert node_a["layer"] == "UNPLACED"
    assert prop_a.storage_object["metadata_only"] is True
    assert prop_a.storage_object["body_omitted"] is True
    assert "SECRET_PROPRIETARY_PARAGRAPH" not in node_a["statement"]
    cas_a_bytes = (ws / prop_a.storage_object["storage_key"]).read_bytes().decode("utf-8", errors="replace")
    assert "SECRET_PROPRIETARY_PARAGRAPH" not in cas_a_bytes

    # 2. Ingest Result B (Bob) from the EXACT same source_sha256 -> distinct non-colliding ID!
    res_b = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="doi",
            identifier="10.5555/anthology.2026",
            filename="anthology.md",
            content=shared_secret_body,
            external_work=work,
            external_edition=edition,
            external_result=ExternalResult(
                result_id="EXT-RES-BOB-4.3",
                work_id=work.work_id,
                edition_id=edition.edition_id,
                pinpoint_citation="Ch. 4, Theorem 4.3, p. 42",
                result_creators=("Bob Mathematician",),
                title="Bob Gauge Invariance Bound",
                local_contribution_role=LocalContributionRole.CITES.value,
            ),
            rights_policy=RightsPolicy(
                prose_rights=ModalityRightsStatus.OPEN_LICENSE.value,
                code_rights=ModalityRightsStatus.OPEN_LICENSE.value,
                data_rights=ModalityRightsStatus.OPEN_LICENSE.value,
            ),
        )
    )
    assert res_b.is_ok, res_b
    prop_b = res_b.unwrap()
    node_b = prop_b.new_nodes[0]
    assert node_a["id"] != node_b["id"], "Two distinct external results sharing one source_sha256 must not collide"
    assert node_a["external_attribution"]["original_creators"] == ["Alice Researcher"]
    assert node_b["external_attribution"]["original_creators"] == ["Bob Mathematician"]

    # 3. Verify PaperFromDagCompiler preserves attribution in BibTeX/references/Zenodo WITHOUT making source authors coauthors,
    #    and never leaks protected body for metadata-only nodes!
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    der10 = json.loads(der10_path.read_text(encoding="utf-8"))
    der10["external_attribution"] = node_a["external_attribution"]
    der10["rights_policy"] = node_a["rights_policy"]
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    out_dir = tmp_path / "out_t5_paper"
    compiler = PaperFromDagCompiler(reader=reader, export_port=DepositEnvelopeBuilder())
    comp_res = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(out_dir)))
    assert comp_res.is_ok, comp_res
    out = comp_res.unwrap()
    assert "Alice Researcher" in out.bibtex
    assert "Ch. 2, Theorem 2.1, p. 14" in out.bibtex
    assert "compares" in out.bibtex
    assert "Alice Researcher" in out.references_md
    assert "SECRET_PROPRIETARY_PARAGRAPH" not in out.monograph_md
    assert "Metadata-only citation record" in out.claim_cards[1]["statement"]

    zenodo = json.loads((out_dir / "zenodo_metadata.json").read_text(encoding="utf-8"))
    creator_names = [c["name"] for c in zenodo["creators"]]
    assert "Alice Researcher" not in creator_names, "External source authors must not be silently assigned paper coauthorship"
    contrib_names = [c["name"] for c in zenodo.get("contributors", [])]
    assert "Alice Researcher" in contrib_names

    # 4. Source-correction consumer lookup identifies exact consumers of Alice's result (and NOT Bob's!)
    node_a_stored = json.loads(json.dumps(node_a))
    node_b_stored = json.loads(json.dumps(node_b))
    consumer_id = "DER-ALICE-CONSUMER"
    edge_ac = f"EDGE::{node_a_stored['id']}::derives::{consumer_id}"
    node_a_stored["outgoing_edge_ids"] = [edge_ac]
    (ws / "dag" / "v2" / "nodes" / f"{node_a_stored['id']}.json").write_text(json.dumps(node_a_stored), encoding="utf-8")
    (ws / "dag" / "v2" / "nodes" / f"{node_b_stored['id']}.json").write_text(json.dumps(node_b_stored), encoding="utf-8")
    (ws / "dag" / "v2" / "nodes" / f"{consumer_id}.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": consumer_id,
                "code": "D9.1",
                "title": "Consumer of Alice",
                "statement": "Uses Alice Theorem 2.1.",
                "statement_sha256": _sha256_text("Uses Alice Theorem 2.1."),
                "bucket": "DERIVED",
                "status_detail": "OK",
                "layer": "4_CORE",
                "holds_on": ["S0_host"],
                "defines_terms": [],
                "subjects": [],
                "outgoing_edge_ids": [],
                "incoming_edge_ids": [edge_ac],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )
    (ws / "dag" / "v2" / "edges" / "EDGE__ALICE__CONSUMER.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "edge_id": edge_ac,
                "from_id": node_a_stored["id"],
                "to_id": consumer_id,
                "kind": "derives",
                "is_deductive": True,
                "terms_applied": [],
                "edge_terms_docs": [],
                "gate_status": "APPROVED",
                "note": "consumes Alice",
            }
        ),
        encoding="utf-8",
    )

    fresh_store = reader.load_store()
    alice_consumers = find_external_result_consumers(
        fresh_store,
        result_id="EXT-RES-ALICE-2.1",
        work_id=work.work_id,
        edition_id=edition.edition_id,
    )
    assert consumer_id in alice_consumers
    assert node_a_stored["id"] in alice_consumers
    assert node_b_stored["id"] not in alice_consumers


def test_t5_rights_data_modality_default_unknown_and_private_disclosure(tmp_path: Path) -> None:
    """T5 hardening: DATA modality checked, omitted rights on ExternalWork defaults to metadata-only, PRIVATE_IDEA redacted."""
    from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.external_ingest import (
        DisclosureTerms,
        ExternalWork,
        IngestSourceRequest,
        ModalityRightsStatus,
        RightsPolicy,
    )
    from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.cas_ingest_store import CasIngestStore
    from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.source_parsers import DeterministicSourceParser
    from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.external_ingestion_pipeline import ExternalIngestionPipeline

    # 1. DATA modality must respect data_rights independently of prose_rights
    rp_data_unknown = RightsPolicy(
        prose_rights=ModalityRightsStatus.OPEN_LICENSE.value,
        code_rights=ModalityRightsStatus.UNKNOWN.value,
        data_rights=ModalityRightsStatus.UNKNOWN.value,
    )
    assert rp_data_unknown.is_metadata_only("data") is True
    assert rp_data_unknown.is_metadata_only("tsv") is True
    assert rp_data_unknown.is_metadata_only("text") is False

    # 2. ExternalWork with rights_policy=None defaults fail-closed to metadata-only (zero secret body copied)
    ws = tmp_path / "ws_t5_default_rights"
    _build_g1_workspace(ws)
    pipeline = ExternalIngestionPipeline(
        reader=DagV2FsReader(workspace_root=ws),
        cas_store=CasIngestStore(workspace_root=ws),
        parser=DeterministicSourceParser(),
    )
    secret_text = "PRIVATE_UNDECLARED_RIGHTS_BODY_7711"
    res = pipeline.ingest(
        IngestSourceRequest(
            attach_to=None,
            allow_unplaced=True,
            scheme="url",
            identifier="undeclared-rights",
            uri="https://example.org/undeclared",
            filename="paper.md",
            content=secret_text,
            external_work=ExternalWork(
                work_id="WORK-UNDECLARED",
                title="Undeclared Rights Work",
                original_creators=("Carol Author",),
            ),
            rights_policy=None,
        )
    )
    assert res.is_ok, res
    prop = res.unwrap()
    assert prop.storage_object["metadata_only"] is True
    assert secret_text not in prop.new_nodes[0]["statement"]
    cas_text = (ws / prop.storage_object["storage_key"]).read_bytes().decode("utf-8", errors="replace")
    assert secret_text not in cas_text

    # 3. Compiler redacts PRIVATE_IDEA even with OPEN_LICENSE prose, but preserves open prose when code_rights=UNKNOWN
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    private_open_node = {
        "id": "EXT-PRIV",
        "title": "Private Idea",
        "statement": "SECRET_PRIVATE_IDEA_TEXT",
        "rights_policy": RightsPolicy(
            prose_rights=ModalityRightsStatus.OPEN_LICENSE.value,
            code_rights=ModalityRightsStatus.OPEN_LICENSE.value,
            disclosure_terms=DisclosureTerms.PRIVATE_IDEA.value,
        ).to_dict(source_kind="text"),
        "external_attribution": {"work_title": "Private Idea", "original_creators": ["Dana"]},
    }
    assert "SECRET_PRIVATE_IDEA_TEXT" not in compiler._safe_export_statement(private_open_node)

    open_prose_only_node = {
        "id": "EXT-OPEN-PROSE",
        "title": "Open Prose",
        "statement": "OPEN_LICENSE_PROSE_BODY",
        "rights_policy": rp_data_unknown.to_dict(source_kind="text"),
    }
    assert compiler._safe_export_statement(open_prose_only_node) == "OPEN_LICENSE_PROSE_BODY"

    # 4. Negative control: blank/non-string/omitted/null reviewed_statement_sha256 in claim_alignment fails closed
    for bad_sha in ("", "   ", 12345, None):
        err = verify_claim_correspondence(
            nid="DER-BLANK",
            node={
                "bucket": "DERIVED",
                "claim_alignment": {"status": "MATCHED", "reviewed_statement_sha256": bad_sha},
                "artifacts": [],
            },
            expected_sha="a" * 64,
            require_explicit=False,
        )
        assert err is not None and err.code == "CLAIM_CORRESPONDENCE_VIOLATION"
    err_omitted = verify_claim_correspondence(
        nid="DER-OMIT",
        node={
            "bucket": "DERIVED",
            "claim_alignment": {"status": "MATCHED"},
            "discrepancy_record": {"recorded": "2026-11-26", "previous_statement": "Old", "finding": "Mismatch"},
            "artifacts": [],
        },
        expected_sha="a" * 64,
        require_explicit=False,
    )
    assert err_omitted is not None and err_omitted.code == "CLAIM_CORRESPONDENCE_VIOLATION"


def test_p1_5_ingest_csv_python_unknown_and_conflict_never_fall_back_to_prose(tmp_path: Path) -> None:
    """P1 #5: Open prose_rights never allows .csv, .py, unknown binary, or conflicting formats to copy raw bodies."""
    from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.external_ingest import (
        IngestSourceRequest,
        ModalityRightsStatus,
        RightsPolicy,
    )
    from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.cas_ingest_store import CasIngestStore
    from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.source_parsers import DeterministicSourceParser
    from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.external_ingestion_pipeline import ExternalIngestionPipeline

    ws = tmp_path / "ws_mod_p1_5"
    _build_g1_workspace(ws)
    pipeline = ExternalIngestionPipeline(
        reader=DagV2FsReader(workspace_root=ws),
        cas_store=CasIngestStore(workspace_root=ws),
        parser=DeterministicSourceParser(),
    )
    prose_open_only = RightsPolicy(
        prose_rights=ModalityRightsStatus.OPEN_LICENSE.value,
        code_rights=ModalityRightsStatus.UNKNOWN.value,
        data_rights=ModalityRightsStatus.UNKNOWN.value,
    )

    for fname, mtype, secret in (
        ("table.csv", "text/csv", "SECRET_CSV_COL1,SECRET_CSV_COL2\n1,2\n"),
        ("helper.py", "text/x-python", "def secret_fn():\n    return 'SECRET_PY_BODY'\n"),
        ("opaque.bin", "application/octet-stream", "SECRET_BIN_PAYLOAD\x00"),
        ("table.csv", "text/markdown", "SECRET_CONFLICT_PAYLOAD"),
    ):
        res = pipeline.ingest(
            IngestSourceRequest(
                attach_to="DER-10",
                scheme="url",
                identifier=f"src-{fname}-{mtype}",
                uri=f"https://example.org/{fname}",
                filename=fname,
                media_type=mtype,
                content=secret,
                rights_policy=prose_open_only,
            )
        )
        assert res.is_ok, (fname, mtype, res)
        prop = res.unwrap()
        assert prop.storage_object["metadata_only"] is True
        marker = secret.split("\n", 1)[0].rstrip("\x00")
        assert marker not in prop.new_nodes[0]["statement"]
        cas_text = (ws / prop.storage_object["storage_key"]).read_bytes().decode("utf-8", errors="replace")
        assert marker not in cas_text


