"""Unit and integration tests for M3 F5 Paper-from-DAG Compiler & F6 External Ingestion."""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.dag_compile import PaperCompileRequest
from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.external_ingest import (
    BLOB_HEAD_EXCERPT_BYTES,
    BLOB_TRUNCATION_THRESHOLD_BYTES,
    IngestSourceRequest,
)
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.cas_ingest_store import CasIngestStore
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.dag_v2_fs_reader import DagV2FsReader
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.deposit_envelope_builder import DepositEnvelopeBuilder
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.persistence.source_parsers import DeterministicSourceParser
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.external_ingestion_pipeline import ExternalIngestionPipeline
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.paper_from_dag_compiler import PaperFromDagCompiler
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.verification_52_gate import Verification52Gate


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def _build_minimal_workspace(ws: Path) -> None:
    for sub in ("nodes", "edges", "terms_docs", "proposals", "receipts", "evidence"):
        (ws / "dag" / "v2" / sub).mkdir(parents=True, exist_ok=True)
    (ws / "dag" / "taxonomy").mkdir(parents=True, exist_ok=True)
    (ws / "lean" / "OmegaCodex").mkdir(parents=True, exist_ok=True)

    lean_path = ws / "lean" / "OmegaCodex" / "Demo.lean"
    lean_bytes = b"theorem demo_sound : True := trivial\n"
    lean_path.write_bytes(lean_bytes)

    note_path = ws / "dag" / "v2" / "evidence" / "note.md"
    note_bytes = b"# Host Note\n\nBounded witness.\n"
    note_path.write_bytes(note_bytes)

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
        "evaluated_at_utc": "2026-11-25T00:00:00Z",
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
        "artifacts": [
            {
                "kind": "local_disk",
                "role": "doc_refs",
                "path": "dag/v2/evidence/note.md",
                "line_start": 1,
                "line_end": 3,
                "content_sha256": _sha256_bytes(note_bytes),
            }
        ],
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
        json.dumps({"schema_version": "2.0.0", "snapshot_seq": 1, "snapshot_revision": "rev-0001"}),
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


def test_compile_from_dag_valid_and_republication_gate_tamper(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)
    out_a = tmp_path / "out_a"
    out_b = tmp_path / "out_b"

    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    res_a = compiler.compile(PaperCompileRequest(dag_ids=("OWE-01", "DER-10"), out_dir=str(out_a)))
    res_b = compiler.compile(PaperCompileRequest(dag_ids=("OWE-01", "DER-10"), out_dir=str(out_b)))
    assert res_a.is_ok and res_b.is_ok

    out = res_a.unwrap()
    assert len(out.sections) == 6
    assert out.lean_census["sorry_count"] == 0
    assert (out_a / "SHA256SUMS").read_text(encoding="utf-8") == (out_b / "SHA256SUMS").read_text(encoding="utf-8")
    assert Path(out.zip_path).read_bytes() == Path(res_b.unwrap().zip_path).read_bytes()

    gate_ok = Verification52Gate.audit_paper_package(out_a)
    assert gate_ok.status == "PASS", gate_ok.errors

    # Tamper a packaged file -> republication gate must block
    readme = out_a / "README.md"
    readme.write_text(readme.read_text(encoding="utf-8") + "\nTAMPER\n", encoding="utf-8")
    gate_bad = Verification52Gate.audit_paper_package(out_a)
    assert gate_bad.status == "BLOCKED"


def test_compile_from_dag_blocks_owed_e5_e9_sorry_and_choice(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())

    # Empty / unknown
    assert compiler.compile(PaperCompileRequest(dag_ids=(), out_dir=str(tmp_path / "e1"))).is_err
    assert compiler.compile(PaperCompileRequest(dag_ids=("MISSING-1",), out_dir=str(tmp_path / "e2"))).is_err

    # Add unresolved OWED -> DER-20
    owe_99 = {
        "schema_version": "2.0.0",
        "id": "OWE-99",
        "code": "O6.99",
        "title": "Open Obligation",
        "statement": "Open obligation.",
        "statement_sha256": _sha256_text("Open obligation."),
        "bucket": "OWED",
        "status_detail": "OPEN_PROOF_OBLIGATION",
        "layer": "6_OWED",
        "holds_on": ["S0_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
        "outgoing_edge_ids": ["EDGE::OWE-99::derives::DER-20"],
        "incoming_edge_ids": [],
        "artifacts": [],
        "revision": 1,
        "gate_status": "OWED",
    }
    der_20 = {
        "schema_version": "2.0.0",
        "id": "DER-20",
        "code": "D6.20",
        "title": "Conditional",
        "statement": "Depends on OWE-99.",
        "statement_sha256": _sha256_text("Depends on OWE-99."),
        "bucket": "DERIVED",
        "status_detail": "CONDITIONAL_ON_OWED",
        "layer": "5_META",
        "holds_on": ["S0_host"],
        "defines_terms": [],
        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": ["EDGE::OWE-99::derives::DER-20"],
        "artifacts": [],
        "revision": 1,
        "gate_status": "OWED",
    }
    edge_99 = {
        "schema_version": "2.0.0",
        "edge_id": "EDGE::OWE-99::derives::DER-20",
        "from_id": "OWE-99",
        "to_id": "DER-20",
        "kind": "derives",
        "is_deductive": True,
        "terms_applied": ["S0_host"],
        "edge_terms_docs": [
            {
                "doc_id": "DOC-OWE99-DER20",
                "title": "Conditional Derivation Terms Doc",
                "rule_ids": ["RULE_TERMS_SUPPLY_001"],
                "terms_applied": ["S0_host"],
                "rationale": "Records conditional derivation from OWE-99 under S0_host.",
                "countermodels_and_excluded_scope": ["Fails outside S0_host."],
                "witness_locators": [],
                "approval_status": "APPROVED",
                "doc_sha256": _sha256_text("DOC-OWE99-DER20"),
            }
        ],
        "gate_status": "APPROVED",
        "note": "conditional",
    }
    (ws / "dag" / "v2" / "nodes" / "OWE-99.json").write_text(json.dumps(owe_99), encoding="utf-8")
    (ws / "dag" / "v2" / "nodes" / "DER-20.json").write_text(json.dumps(der_20), encoding="utf-8")
    (ws / "dag" / "v2" / "edges" / "EDGE__OWE-99__derives__DER-20.json").write_text(json.dumps(edge_99), encoding="utf-8")

    err_owed = compiler.compile(PaperCompileRequest(dag_ids=("DER-20",), out_dir=str(tmp_path / "owed")))
    assert err_owed.is_err
    assert err_owed.unwrap_err().code == "ESTABLISHED_ON_OWED"

    ok_cond = compiler.compile(
        PaperCompileRequest(dag_ids=("DER-20",), out_dir=str(tmp_path / "cond"), allow_conditional=True)
    )
    assert ok_cond.is_ok
    cards = {c["claim_id"]: c for c in ok_cond.unwrap().claim_cards}
    assert cards["DER-20"]["has_owed_dependency"] is True
    assert cards["DER-20"]["claim_strength"] == "CONDITIONAL"

    # E9 stale statement_sha256
    bad_node = json.loads((ws / "dag" / "v2" / "nodes" / "DER-10.json").read_text(encoding="utf-8"))
    bad_node["statement"] = "Modified without updating sha256"
    (ws / "dag" / "v2" / "nodes" / "DER-10.json").write_text(json.dumps(bad_node), encoding="utf-8")
    err_e9 = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "e9")))
    assert err_e9.is_err and "E9" in err_e9.unwrap_err().code


def test_ingest_source_cas_dedup_e6_truncation_and_quarantine(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)
    pipeline = ExternalIngestionPipeline(
        reader=DagV2FsReader(workspace_root=ws),
        cas_store=CasIngestStore(workspace_root=ws),
        parser=DeterministicSourceParser(),
    )

    # Spoofed authority_effect / bucket refused
    spoof = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="arxiv",
            identifier="2611.00421",
            uri="https://arxiv.org/abs/2611.00421",
            content="\\title{Test}\n",
            authority_effect="DOCTRINE",
        )
    )
    assert spoof.is_err and spoof.unwrap_err().http_status == 403

    # Lean sorry -> quarantined + DEFECT_NOTE + dedup preserves note
    sorry_src = "namespace Demo\ntheorem bad : False := by sorry\nend Demo\n"
    r1 = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="url",
            identifier="Bad.lean",
            uri="https://example.org/Bad.lean",
            filename="Bad.lean",
            content=sorry_src,
            content_sha256=_sha256_bytes(sorry_src.encode("utf-8")),
        )
    )
    assert r1.is_ok
    p1 = r1.unwrap().to_dict()
    assert p1["authority_effect"] == "None"
    assert p1["triage_status"] == "QUARANTINED_UNVERIFIED"
    assert p1["new_nodes"][0]["bucket"] == "OWED"
    assert p1["new_nodes"][0]["status_detail"] == "QUARANTINED_CANDIDATE"
    storage_files_1 = [p for p in (ws / "storage").rglob("*") if p.is_file()]

    r2 = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="url",
            identifier="Bad.lean",
            uri="https://example.org/Bad.lean",
            filename="Bad.lean",
            content=sorry_src,
            content_sha256=_sha256_bytes(sorry_src.encode("utf-8")),
        )
    )
    assert r2.is_ok
    p2 = r2.unwrap().to_dict()
    storage_files_2 = [p for p in (ws / "storage").rglob("*") if p.is_file()]
    assert len(storage_files_2) == len(storage_files_1)
    assert p2["deduplicated"] is True and p2["triage_reused"] is True
    assert any("DEFECT_NOTE" in n for n in p2["defect_notes"])

    # Oversized >256 KB E6 truncation (with explicit OPEN_LICENSE prose rights so body is stored & truncated)
    big = ("A" * (BLOB_TRUNCATION_THRESHOLD_BYTES + 200)).encode("utf-8")
    from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.external_ingest import ModalityRightsStatus, RightsPolicy

    r_big = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="url",
            identifier="big.md",
            uri="https://example.org/big.md",
            filename="big.md",
            raw_bytes=big,
            rights_policy=RightsPolicy(prose_rights=ModalityRightsStatus.OPEN_LICENSE.value),
        )
    )
    assert r_big.is_ok
    blob = r_big.unwrap().storage_object
    assert blob["body_omitted"] is True
    assert blob["is_truncated"] is True
    assert len(blob["head_excerpt"].encode("utf-8")) <= BLOB_HEAD_EXCERPT_BYTES


def test_m3_domain_modules_have_no_outer_layer_imports() -> None:
    forbidden_domain = {"use_cases", "infrastructure", "controllers", "entrypoints", "pydantic", "pytest", "httpx"}
    pkg_root = Path(__file__).resolve().parents[1]
    base = pkg_root / "domain"
    targets = [
        base / "models" / "dag_compile.py",
        base / "models" / "external_ingest.py",
        base / "models" / "anti_skills.py",
        base / "ports" / "dag_v2_reader_port.py",
        base / "ports" / "external_ingest_port.py",
        base / "ports" / "render_export_port.py",
        *sorted((base / "rop").glob("*.py")),
    ]
    for path in targets:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            names = []
            if isinstance(node, ast.Import):
                names.extend(a.name for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                names.append(node.module)
            for name in names:
                assert not (set(name.split(".")) & forbidden_domain), f"{path} imports forbidden {name!r}"

    forbidden_uc = {"infrastructure", "controllers", "entrypoints", "pydantic", "pytest", "httpx"}
    uc_targets = [
        pkg_root / "use_cases" / "paper_from_dag_compiler.py",
        pkg_root / "use_cases" / "external_ingestion_pipeline.py",
    ]
    for path in uc_targets:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            names = []
            if isinstance(node, ast.Import):
                names.extend(a.name for a in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                names.append(node.module)
            for name in names:
                assert not (set(name.split(".")) & forbidden_uc), f"{path} imports forbidden {name!r}"


def test_republication_gate_blocks_forged_compile_output_and_zip_trailing_bytes(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)
    out_dir = tmp_path / "out"
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    res = compiler.compile(PaperCompileRequest(dag_ids=("OWE-01", "DER-10"), out_dir=str(out_dir)))
    assert res.is_ok

    # 1. Trailing byte appended to ZIP must fail A07
    zip_path = Path(res.unwrap().zip_path)
    orig_zip = zip_path.read_bytes()
    zip_path.write_bytes(orig_zip + b"\x00")
    gate_zip_bad = Verification52Gate.audit_paper_package(out_dir)
    assert gate_zip_bad.status == "BLOCKED"
    assert any(c.id == "A07" and c.status == "FAIL" for c in gate_zip_bad.checks)
    zip_path.write_bytes(orig_zip)

    # 2. Forged compile_output.json with OWED->ESTABLISHED & sorry prose + regenerated manifests must BLOCK
    co_path = out_dir / "compile_output.json"
    co = json.loads(co_path.read_text(encoding="utf-8"))
    co["gate_52_receipt"]["receipt_sha256"] = "0" * 64
    co["claim_cards"][0]["bucket"] = "OWED"
    co["claim_cards"][0]["claim_strength"] = "ESTABLISHED"
    co_path.write_text(json.dumps(co, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    payload = {
        p.relative_to(out_dir).as_posix(): p.read_bytes()
        for p in sorted(out_dir.rglob("*"))
        if p.is_file() and p.name not in ("MANIFEST.sha256", "SHA256SUMS") and p.suffix != ".zip"
    }
    manifest_bytes = (
        "\n".join(f"{_sha256_bytes(payload[k])}  {k}" for k in sorted(payload)) + "\n"
    ).encode("utf-8")
    (out_dir / "MANIFEST.sha256").write_bytes(manifest_bytes)
    sums = dict(payload)
    sums["MANIFEST.sha256"] = manifest_bytes
    sums_bytes = (
        "\n".join(f"{_sha256_bytes(sums[k])}  {k}" for k in sorted(sums)) + "\n"
    ).encode("utf-8")
    (out_dir / "SHA256SUMS").write_bytes(sums_bytes)
    zip_path.unlink()

    gate_forged = Verification52Gate.audit_paper_package(out_dir)
    assert gate_forged.status == "BLOCKED"
    by_id = {c.id: c.status for c in gate_forged.checks}
    assert by_id["B04"] == "FAIL" and by_id["H02"] == "FAIL"


def test_compile_from_dag_enforces_cycles_asymmetry_docs_gate_status_receipts_and_terms(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())

    # 1. Missing receipt when receipt_path omitted on lean_decl
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    der10 = json.loads(der10_path.read_text(encoding="utf-8"))
    der10_no_rec = json.loads(json.dumps(der10))
    der10_no_rec["artifacts"][0].pop("receipt_path", None)
    der10_path.write_text(json.dumps(der10_no_rec), encoding="utf-8")
    # Remove matching receipt from receipts/ then restore it after checking
    rec_path = ws / "dag" / "v2" / "receipts" / "lean_der10.json"
    rec_backup = rec_path.read_text(encoding="utf-8")
    rec_path.unlink()
    err_rec = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "o_rec")))
    assert err_rec.is_err and err_rec.unwrap_err().code == "MISSING_OR_BLOCKED_RECEIPT"
    rec_path.write_text(rec_backup, encoding="utf-8")
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    # 2. BLOCKED node gate_status
    der10_blocked = json.loads(json.dumps(der10))
    der10_blocked["gate_status"] = "BLOCKED"
    der10_path.write_text(json.dumps(der10_blocked), encoding="utf-8")
    err_blk = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "o_blk")))
    assert err_blk.is_err and err_blk.unwrap_err().code == "BLOCKED_NODE_GATE_STATUS"
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    # 3. Empty edge_terms_docs on deductive edge
    edge_path = ws / "dag" / "v2" / "edges" / "EDGE__OWE-01__supplies_terms__DER-10.json"
    edge_orig = json.loads(edge_path.read_text(encoding="utf-8"))
    edge_empty = json.loads(json.dumps(edge_orig))
    edge_empty["edge_terms_docs"] = []
    edge_path.write_text(json.dumps(edge_empty), encoding="utf-8")
    err_docs = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "o_docs")))
    assert err_docs.is_err and err_docs.unwrap_err().code == "EDGE_DOCS_COMPLETE_VIOLATION"
    edge_path.write_text(json.dumps(edge_orig), encoding="utf-8")

    # 4. Asymmetric edge link (missing incoming_edge_ids on DER-10)
    der10_asym = json.loads(json.dumps(der10))
    der10_asym["incoming_edge_ids"] = []
    der10_path.write_text(json.dumps(der10_asym), encoding="utf-8")
    err_asym = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "o_asym")))
    assert err_asym.is_err and err_asym.unwrap_err().code == "ASYMMETRIC_EDGE_LINK"
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    # 5. TERMS_SUPPLIED violation (unsupplied term on DER-10)
    der10_unsup = json.loads(json.dumps(der10))
    der10_unsup["holds_on"] = ["S0_host", "T_unsupplied"]
    der10_path.write_text(json.dumps(der10_unsup), encoding="utf-8")
    err_terms = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "o_terms")))
    assert err_terms.is_err and err_terms.unwrap_err().code == "TERMS_SUPPLIED_VIOLATION"
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    # 6. Deductive cycle DER-A <-> DER-B
    for nid, other in (("DER-A", "DER-B"), ("DER-B", "DER-A")):
        in_eid = f"EDGE::{other}::derives::{nid}"
        out_eid = f"EDGE::{nid}::derives::{other}"
        stmt = f"Cycle {nid}."
        (ws / "dag" / "v2" / "nodes" / f"{nid}.json").write_text(
            json.dumps(
                {
                    "schema_version": "2.0.0",
                    "id": nid,
                    "code": nid,
                    "title": nid,
                    "statement": stmt,
                    "statement_sha256": _sha256_text(stmt),
                    "bucket": "DERIVED",
                    "status_detail": "OK",
                    "layer": "4_CORE",
                    "holds_on": ["S0_host"],
                    "defines_terms": [],
                    "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                    "outgoing_edge_ids": [out_eid],
                    "incoming_edge_ids": [in_eid],
                    "artifacts": [],
                    "revision": 1,
                    "gate_status": "APPROVED",
                }
            ),
            encoding="utf-8",
        )
        (ws / "dag" / "v2" / "edges" / f"EDGE__{nid}__derives__{other}.json").write_text(
            json.dumps(
                {
                    "schema_version": "2.0.0",
                    "edge_id": out_eid,
                    "from_id": nid,
                    "to_id": other,
                    "kind": "derives",
                    "is_deductive": True,
                    "terms_applied": ["S0_host"],
                    "edge_terms_docs": edge_orig["edge_terms_docs"],
                    "gate_status": "APPROVED",
                    "note": "cycle",
                }
            ),
            encoding="utf-8",
        )
    err_cyc = compiler.compile(PaperCompileRequest(dag_ids=("DER-A",), out_dir=str(tmp_path / "o_cyc")))
    assert err_cyc.is_err and err_cyc.unwrap_err().code == "ACYCLIC_DEDUCTIVE_VIOLATION"


def test_ingest_mixed_int_str_snapshot_lock_and_custom_axiom_defect_note(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)
    pipeline = ExternalIngestionPipeline(
        reader=DagV2FsReader(workspace_root=ws),
        cas_store=CasIngestStore(workspace_root=ws),
        parser=DeterministicSourceParser(),
    )

    axiom_src = "namespace Demo\naxiom custom_magic : False\ntheorem t : True := trivial\nend Demo\n"
    r1 = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="url",
            identifier="Axiom.lean",
            uri="https://example.org/Axiom.lean",
            filename="Axiom.lean",
            content=axiom_src,
            snapshot_revision="rev-0001",
        )
    )
    assert r1.is_ok
    prop = r1.unwrap()
    assert prop.snapshot_seq == 1
    assert any("custom_magic" in note and "DEFECT_NOTE" in note for note in prop.defect_notes)

    r2 = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="url",
            identifier="Axiom2.lean",
            uri="https://example.org/Axiom2.lean",
            filename="Axiom2.lean",
            content="theorem t2 : True := trivial\n",
            snapshot_revision=1,
        )
    )
    assert r2.is_err and r2.unwrap_err().http_status == 409


def test_compile_rejects_deductive_kind_with_is_deductive_false_and_external_deductive_bridge(
    tmp_path: Path,
) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())

    # 1. Second incoming `derives` edge marked is_deductive=False, BLOCKED, empty edge_terms_docs
    owe_bad_stmt = "Unverified premise."
    owe_bad_edge = "EDGE::OWE-BAD::derives::DER-10"
    (ws / "dag" / "v2" / "nodes" / "OWE-BAD.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "OWE-BAD",
                "code": "O9.9",
                "title": "Bad Premise",
                "statement": owe_bad_stmt,
                "statement_sha256": _sha256_text(owe_bad_stmt),
                "bucket": "OWED",
                "status_detail": "OPEN_PROOF_OBLIGATION",
                "layer": "6_OWED",
                "holds_on": ["S0_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [owe_bad_edge],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "OWED",
            }
        ),
        encoding="utf-8",
    )
    (ws / "dag" / "v2" / "edges" / "EDGE__OWE-BAD__derives__DER-10.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "edge_id": owe_bad_edge,
                "from_id": "OWE-BAD",
                "to_id": "DER-10",
                "kind": "derives",
                "is_deductive": False,
                "terms_applied": ["S0_host"],
                "edge_terms_docs": [],
                "gate_status": "BLOCKED",
                "note": "disguised blocked deductive edge",
            }
        ),
        encoding="utf-8",
    )
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    der10_orig = json.loads(der10_path.read_text(encoding="utf-8"))
    der10_with_bad = json.loads(json.dumps(der10_orig))
    der10_with_bad["incoming_edge_ids"].append(owe_bad_edge)
    der10_path.write_text(json.dumps(der10_with_bad), encoding="utf-8")

    err_conflation = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "o_confl")))
    assert err_conflation.is_err
    assert err_conflation.unwrap_err().code == "NON_DEDUCTIVE_CONFLATION"

    # 2. External motivates_bridge with is_deductive=True targeting DER-10
    bridge_id = "EDGE::EXT-01::motivates_bridge::DER-10"
    ext_stmt = "External bridge source."
    (ws / "dag" / "v2" / "nodes" / "EXT-01.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "id": "EXT-01",
                "code": "E1",
                "title": "External",
                "statement": ext_stmt,
                "statement_sha256": _sha256_text(ext_stmt),
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "0_HOST",
                "holds_on": ["S0_host"],
                "defines_terms": [],
                "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                "outgoing_edge_ids": [bridge_id],
                "incoming_edge_ids": [],
                "artifacts": [],
                "revision": 1,
                "gate_status": "APPROVED",
            }
        ),
        encoding="utf-8",
    )
    (ws / "dag" / "v2" / "edges" / "EDGE__EXT-01__motivates_bridge__DER-10.json").write_text(
        json.dumps(
            {
                "schema_version": "2.0.0",
                "edge_id": bridge_id,
                "from_id": "EXT-01",
                "to_id": "DER-10",
                "kind": "motivates_bridge",
                "is_deductive": True,
                "terms_applied": [],
                "edge_terms_docs": [],
                "gate_status": "APPROVED",
                "note": "invalid deductive bridge",
            }
        ),
        encoding="utf-8",
    )
    der10_with_bridge = json.loads(json.dumps(der10_orig))
    der10_with_bridge["incoming_edge_ids"].append(bridge_id)
    der10_path.write_text(json.dumps(der10_with_bridge), encoding="utf-8")

    err_bridge = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "o_bridge")))
    assert err_bridge.is_err
    assert err_bridge.unwrap_err().code == "NON_DEDUCTIVE_CONFLATION"


def test_f5_and_f6_detect_modifier_and_attribute_prefixed_lean_axioms(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)

    # Update Demo.lean with private + attributed axiom and update its SHA-256 on DER-10
    lean_path = ws / "lean" / "OmegaCodex" / "Demo.lean"
    bad_lean = (
        "private axiom hidden_ax : False\n"
        "@[simp] protected noncomputable constant hidden_const : Nat\n"
        "theorem demo_sound : True := trivial\n"
    ).encode("utf-8")
    lean_path.write_bytes(bad_lean)
    der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
    der10 = json.loads(der10_path.read_text(encoding="utf-8"))
    der10["artifacts"][0]["source_sha256"] = _sha256_bytes(bad_lean)
    der10_path.write_text(json.dumps(der10), encoding="utf-8")

    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    err_ax = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / "o_priv_ax")))
    assert err_ax.is_err
    assert err_ax.unwrap_err().code == "FORBIDDEN_LEAN_AXIOM"

    pipeline = ExternalIngestionPipeline(
        reader=DagV2FsReader(workspace_root=ws),
        cas_store=CasIngestStore(workspace_root=ws),
        parser=DeterministicSourceParser(),
    )
    ingest_res = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="url",
            identifier="PrivAxiom.lean",
            uri="https://example.org/PrivAxiom.lean",
            filename="PrivAxiom.lean",
            content=bad_lean.decode("utf-8"),
        )
    )
    assert ingest_res.is_ok
    notes = " ".join(ingest_res.unwrap().defect_notes)
    assert "hidden_ax" in notes and "hidden_const" in notes


def test_republication_gate_blocks_unbacked_fabricated_lean_census_theorems(tmp_path: Path) -> None:
    ws = tmp_path / "ws"
    _build_minimal_workspace(ws)
    out_dir = tmp_path / "out_unbacked"
    compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())
    res = compiler.compile(PaperCompileRequest(dag_ids=("OWE-01", "DER-10"), out_dir=str(out_dir)))
    assert res.is_ok

    co_path = out_dir / "compile_output.json"
    co = json.loads(co_path.read_text(encoding="utf-8"))
    co["lean_census"]["theorems"] = ["demo_sound", "fabricated_unbacked_thm"]
    co["lean_census"]["theorems_checked"] = 2
    co_path.write_text(json.dumps(co, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    payload = {
        p.relative_to(out_dir).as_posix(): p.read_bytes()
        for p in sorted(out_dir.rglob("*"))
        if p.is_file() and p.name not in ("MANIFEST.sha256", "SHA256SUMS") and p.suffix != ".zip"
    }
    manifest_bytes = (
        "\n".join(f"{_sha256_bytes(payload[k])}  {k}" for k in sorted(payload)) + "\n"
    ).encode("utf-8")
    (out_dir / "MANIFEST.sha256").write_bytes(manifest_bytes)
    sums = dict(payload)
    sums["MANIFEST.sha256"] = manifest_bytes
    sums_bytes = (
        "\n".join(f"{_sha256_bytes(sums[k])}  {k}" for k in sorted(sums)) + "\n"
    ).encode("utf-8")
    (out_dir / "SHA256SUMS").write_bytes(sums_bytes)
    Path(res.unwrap().zip_path).unlink()

    gate_bad = Verification52Gate.audit_paper_package(out_dir)
    assert gate_bad.status == "BLOCKED"
    by_id = {c.id: c.status for c in gate_bad.checks}
    assert by_id["B04"] == "FAIL" and by_id["H02"] == "FAIL"


def test_compile_rejects_non_boolean_is_deductive_and_unknown_edge_kind(tmp_path: Path) -> None:
    cases: list[tuple[str, str, dict[str, object]]] = [
        ("none_ded", "derives", {"is_deductive": None}),
        ("zero_ded", "derives", {"is_deductive": 0}),
        ("str_ded", "derives", {"is_deductive": "false"}),
        ("missing_ded", "derives", {}),
        ("bridge_int_one", "motivates_bridge", {"is_deductive": 1}),
        ("bogus_kind", "bogus_kind", {"is_deductive": False}),
    ]
    for label, edge_kind, ded_field in cases:
        ws = tmp_path / f"ws_{label}"
        _build_minimal_workspace(ws)
        compiler = PaperFromDagCompiler(reader=DagV2FsReader(workspace_root=ws), export_port=DepositEnvelopeBuilder())

        bad_stmt = f"Bad premise {label}."
        bad_edge_id = f"EDGE::OWE-BAD::{edge_kind}::DER-10"
        (ws / "dag" / "v2" / "nodes" / "OWE-BAD.json").write_text(
            json.dumps(
                {
                    "schema_version": "2.0.0",
                    "id": "OWE-BAD",
                    "code": "O9.8",
                    "title": f"Bad {label}",
                    "statement": bad_stmt,
                    "statement_sha256": _sha256_text(bad_stmt),
                    "bucket": "OWED",
                    "status_detail": "OPEN_PROOF_OBLIGATION",
                    "layer": "6_OWED",
                    "holds_on": ["S0_host"],
                    "defines_terms": [],
                    "subjects": [{"system": "MSC2020", "code": "68Q45"}],
                    "outgoing_edge_ids": [bad_edge_id],
                    "incoming_edge_ids": [],
                    "artifacts": [],
                    "revision": 1,
                    "gate_status": "OWED",
                }
            ),
            encoding="utf-8",
        )
        edge_payload: dict[str, object] = {
            "schema_version": "2.0.0",
            "edge_id": bad_edge_id,
            "from_id": "OWE-BAD",
            "to_id": "DER-10",
            "kind": edge_kind,
            "terms_applied": ["S0_host"],
            "edge_terms_docs": [],
            "gate_status": "BLOCKED",
            "note": f"bad edge {label}",
        }
        edge_payload.update(ded_field)
        (ws / "dag" / "v2" / "edges" / f"EDGE__OWE-BAD__{edge_kind}__DER-10.json").write_text(
            json.dumps(edge_payload),
            encoding="utf-8",
        )
        der10_path = ws / "dag" / "v2" / "nodes" / "DER-10.json"
        der10 = json.loads(der10_path.read_text(encoding="utf-8"))
        der10["incoming_edge_ids"].append(bad_edge_id)
        der10_path.write_text(json.dumps(der10), encoding="utf-8")

        res = compiler.compile(PaperCompileRequest(dag_ids=("DER-10",), out_dir=str(tmp_path / f"out_{label}")))
        assert res.is_err, f"Case {label} must fail closed instead of dropping edge"
        assert res.unwrap_err().code == "INVALID_EDGE_SCHEMA", f"Case {label} got {res.unwrap_err()}"


def test_parser_and_ingest_detect_extensionless_constant_without_prose_false_positive(tmp_path: Path) -> None:
    parser = DeterministicSourceParser()

    parsed_empty_fn = parser.parse(b"private constant hidden_no_fn : Nat\n", filename="")
    assert parsed_empty_fn.source_kind == "lean"
    assert any("hidden_no_fn" in note for note in parsed_empty_fn.defect_notes)

    parsed_txt = parser.parse(
        b"@[simp] protected noncomputable constant hidden_txt : Type\n",
        filename="snippet.txt",
    )
    assert parsed_txt.source_kind == "lean"
    assert any("hidden_txt" in note for note in parsed_txt.defect_notes)

    parsed_prose = parser.parse(b"constant growth rate in the experiment\n", filename="")
    assert parsed_prose.source_kind == "text"
    assert parsed_prose.defect_notes == ()

    ws = tmp_path / "ws_ext_const"
    _build_minimal_workspace(ws)
    pipeline = ExternalIngestionPipeline(
        reader=DagV2FsReader(workspace_root=ws),
        cas_store=CasIngestStore(workspace_root=ws),
        parser=parser,
    )
    ingest_res = pipeline.ingest(
        IngestSourceRequest(
            attach_to="DER-10",
            scheme="url",
            identifier="no-ext-const",
            uri="https://example.org/no-ext-const",
            filename="",
            content="private constant hidden_no_fn : Nat\n",
        )
    )
    assert ingest_res.is_ok
    prop = ingest_res.unwrap()
    assert prop.triage_status == "QUARANTINED_UNVERIFIED"
    assert any("hidden_no_fn" in note and "DEFECT_NOTE" in note for note in prop.defect_notes)
