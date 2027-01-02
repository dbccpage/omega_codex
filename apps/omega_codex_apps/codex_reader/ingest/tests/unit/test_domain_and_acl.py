"""Unit & mutation tests for domain policies, ACL 15-key parsing, dirty refusal, and oversized blobs."""

from __future__ import annotations

import json

from ingest.domain.errors import ErrorCode, ReaderIngestError
from ingest.domain.ports import GitTreeEntry
from ingest.domain.result import Err, Ok, Result
from ingest.domain.services import compute_incoming_depth_2, normalize_evidence_reference
from ingest.domain.value_objects import (
    HEAD_EXCERPT_MAX_LINES,
    MAX_INLINE_BLOB_BYTES,
    ClaimId,
    GitRevision,
    StatusCategory,
    classify_obligation_status,
)
from ingest.infrastructure.snapshot_parser_adapter import GitAtlasSnapshotParser
from ingest.use_cases.build_snapshot import BuildSnapshotUseCase


class _FakeGitSource:
    def __init__(
        self,
        files: dict[str, bytes],
        dirty_prefixes: set[str] | None = None,
    ) -> None:
        self._files = files
        self._dirty = dirty_prefixes or set()
        self._sha = "a" * 40
        self._blobs = {f"{i:040x}": data for i, data in enumerate(files.values(), start=1)}
        self._path_to_oid = {
            path: f"{i:040x}" for i, path in enumerate(files.keys(), start=1)
        }

    def resolve_revision(self, ref: str) -> Result[GitRevision, ReaderIngestError]:
        if ref == "bad-ref":
            return Err(ReaderIngestError(ErrorCode.INVALID_REVISION, "bad ref"))
        return GitRevision.parse(self._sha)

    def is_path_dirty(self, path_prefix: str) -> Result[bool, ReaderIngestError]:
        return Ok(path_prefix in self._dirty)

    def list_tree(
        self, revision: GitRevision, path_prefix: str | None = None
    ) -> Result[dict[str, GitTreeEntry], ReaderIngestError]:
        out: dict[str, GitTreeEntry] = {}
        for path, raw in self._files.items():
            if path_prefix and not path.startswith(path_prefix):
                continue
            out[path] = GitTreeEntry(
                path=path,
                git_mode="100644",
                git_blob=self._path_to_oid[path],
                byte_size=len(raw),
            )
        return Ok(out)

    def read_file(
        self, revision: GitRevision, path: str
    ) -> Result[bytes, ReaderIngestError]:
        if path not in self._files:
            return Err(ReaderIngestError(ErrorCode.MISSING_GIT_OBJECT, f"missing {path}"))
        return Ok(self._files[path])

    def read_blob(self, git_blob: str) -> Result[bytes, ReaderIngestError]:
        if git_blob not in self._blobs:
            return Err(ReaderIngestError(ErrorCode.MISSING_GIT_OBJECT, f"missing blob {git_blob}"))
        return Ok(self._blobs[git_blob])


def test_exact_status_classification_matrix() -> None:
    expected_open = {
        ("OWED", "OPEN_PROOF_OBLIGATION"): StatusCategory.OPEN_OBLIGATION,
        ("OWED", "PRICED_PROOF_OBLIGATION"): StatusCategory.PRICED_OBLIGATION,
        ("OWED", "UNFREEZING_CHOICE"): StatusCategory.PRICED_OBLIGATION,
        ("OWED", "SUPPLIED_HOST_TERMS"): StatusCategory.SUPPLIED_HOST_TERMS,
        ("OWED", "ARCHIVED_UNREPLAYED_PAPER"): StatusCategory.ARCHIVED_UNREPLAYED,
        ("OWED", "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW"): StatusCategory.UNRECONSTRUCTED_EMPIRICAL,
    }
    for (bucket, detail), cat in expected_open.items():
        res = classify_obligation_status(bucket, detail)
        assert res.is_open_obligation is True
        assert res.category == cat

    expected_closed = {
        ("OWED", "DISCHARGED_PROOF_OBLIGATION"): StatusCategory.DISCHARGED_OBLIGATION,
        ("DERIVED", "LEAN4_AND_RUST_VERIFIED"): StatusCategory.DERIVED_VERIFIED,
        ("DERIVED", "LEAN4_VERIFIED"): StatusCategory.DERIVED_VERIFIED,
        ("DERIVED", "RUST_VERIFIED"): StatusCategory.DERIVED_VERIFIED,
        ("DERIVED", "LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS"): StatusCategory.DERIVED_VERIFIED,
        ("DERIVED", "DERIVED_CONDITIONALLY"): StatusCategory.DERIVED_CONDITIONAL,
        ("IMAGINED", "PLANNED_STAGE"): StatusCategory.PLANNED_STAGE,
    }
    for (bucket, detail), cat in expected_closed.items():
        res = classify_obligation_status(bucket, detail)
        assert res.is_open_obligation is False
        assert res.category == cat


def test_value_object_exact_type_equality() -> None:
    class _SubClaimId(ClaimId):
        pass

    a = ClaimId("DER-52")
    b = _SubClaimId("DER-52")
    assert a != b
    assert a != "DER-52"


def test_normalize_evidence_reference_handles_fragments_and_notes() -> None:
    diag = normalize_evidence_reference(
        "code/rust/src/spine/foo.rs#sum_div_field (counterexample to sum_div)"
    )
    assert diag.resolved_path == "code/rust/src/spine/foo.rs"
    assert diag.fragment == "sum_div_field"
    assert diag.annotation == "counterexample to sum_div"

    prose = normalize_evidence_reference("sameness.rs mirrors the two-presentation procedure")
    assert prose.resolved_path is None
    assert prose.annotation is not None


def test_dirty_worktree_refusal_and_oversized_blob_truncation_fixture() -> None:
    oversized_body = ("\n".join(f"-- line {i}" for i in range(1, 20000))).encode("utf-8")
    assert len(oversized_body) > MAX_INLINE_BLOB_BYTES

    dag_doc = {
        "terms_catalog": {"U0_free_single_orbit": "OWE-203"},
        "nodes": [
            {
                "id": "OWE-203",
                "code": "U0",
                "bucket": "OWED",
                "status_detail": "SUPPLIED_HOST_TERMS",
                "layer": "R1",
                "title": "Free Single Orbit",
                "statement": "Supplied host orbit term.",
                "holds_on": [],
                "defines_terms": ["U0_free_single_orbit"],
                "artifacts": {
                    "doc_refs": ["dag/derivations/u0.md"],
                    "agda_files": ["agda/XorPresentation.agda"],
                    "rust_diagnostics": ["code/rust/src/d.rs#check_x (note)"],
                },
            },
            {
                "id": "DER-52",
                "code": "LOCAL-COMPAT",
                "bucket": "DERIVED",
                "status_detail": "LEAN4_AND_RUST_VERIFIED",
                "layer": "R4",
                "title": "Local compatibility",
                "statement": "Unique xylophonegluing token in statement.",
                "holds_on": ["U0_free_single_orbit"],
                "artifacts": {
                    "lean_files": ["lean4/HugeFile.lean"],
                    "lean_theorems": ["glues_iff_zero"],
                    "rust_receipt_json": "dag/receipt.json",
                    "rust_correspondence": "Verified in finite check.",
                },
            },
            {
                "id": "OWE-05",
                "code": "DIAMOND-GAP",
                "bucket": "OWED",
                "status_detail": "OPEN_PROOF_OBLIGATION",
                "layer": "R1",
                "title": "Diamond-to-Root Gap",
                "statement": "Remains open.",
                "holds_on": ["U0_free_single_orbit"],
                "artifacts": {"doc_refs": ["dag/missing_doc.md"]},
            },
        ],
        "edges": [
            {"from": "OWE-203", "to": "DER-52", "kind": "supplies_terms", "note": "term"},
            {"from": "OWE-05", "to": "DER-52", "kind": "motivates_bridge", "note": "motivation"},
        ],
    }

    fake_files = {
        "dag/derivation_dag.json": json.dumps(dag_doc).encode("utf-8"),
        "dag/derivations/u0.md": b"# U0 doc\nline 2\n",
        "agda/XorPresentation.agda": b"module XorPresentation where\n",
        "code/rust/src/d.rs": b"pub fn check_x() {}\n",
        "lean4/HugeFile.lean": oversized_body,
        "dag/receipt.json": b'{"status":"PASS"}\n',
    }

    # 1. Dirty worktree must be refused when allow_dirty_worktree=False
    dirty_git = _FakeGitSource(fake_files, dirty_prefixes={"atlas"})
    uc_dirty = BuildSnapshotUseCase(dirty_git, GitAtlasSnapshotParser())
    refused = uc_dirty.execute("HEAD", allow_dirty_worktree=False)
    assert refused.is_err()
    assert refused.error.code == ErrorCode.DIRTY_WORKTREE_REFUSED

    # 2. Clean build parses all artifact roles, marks missing path, and omits oversized body with bounded excerpt
    clean_git = _FakeGitSource(fake_files)
    uc_clean = BuildSnapshotUseCase(clean_git, GitAtlasSnapshotParser())
    res = uc_clean.execute("HEAD")
    assert res.is_ok()
    bundle = res.value
    assert len(bundle.claims) == 3
    roles = {ev.role for ev in bundle.evidence}
    assert {"agda_file", "rust_diagnostic", "rust_receipt_json", "rust_correspondence", "lean_file", "lean_theorem"} <= roles

    missing_ev = [ev for ev in bundle.evidence if ev.resolved_path == "dag/missing_doc.md"]
    assert len(missing_ev) == 1 and missing_ev[0].path_exists is False

    huge_blob = next(b for b in bundle.blobs if b.sample_path == "lean4/HugeFile.lean")
    assert huge_blob.body_omitted is True
    assert huge_blob.storage_key is None
    assert huge_blob.head_excerpt is not None
    assert huge_blob.head_excerpt_lines <= HEAD_EXCERPT_MAX_LINES

    # 3. Deductive vs motivates_bridge separation on depth-2 check
    claims_map = {c.id: c for c in bundle.claims}
    deductive_only = compute_incoming_depth_2("DER-52", claims_map, bundle.edges, include_motivation_edges=False)
    assert [h.target_id for h in deductive_only] == ["OWE-203"]
    with_motivation = compute_incoming_depth_2("DER-52", claims_map, bundle.edges, include_motivation_edges=True)
    assert {h.target_id for h in with_motivation} == {"OWE-203", "OWE-05"}
