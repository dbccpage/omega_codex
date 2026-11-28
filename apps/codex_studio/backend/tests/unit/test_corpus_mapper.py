"""Unit tests for pure corpus_mapper validation and live repo mapping parity."""

from __future__ import annotations

import hashlib
from pathlib import Path

from apps.codex_studio.backend.domain.models import AtlasFileDescriptor, Sha256Digest, StageKey
from apps.codex_studio.backend.domain.rop import StudioErrorCode
from apps.codex_studio.backend.domain.services import build_corpus_snapshot
from apps.codex_studio.backend.infrastructure.filesystem import LocalRepoCorpusSource

REPO_ROOT = Path(__file__).resolve().parents[5]
TOOLCHAIN_SHA = hashlib.sha256(b"slice2-unit-toolchain").hexdigest()


def _minimal_valid_raw() -> dict[str, object]:
    return {
        "terms_catalog": {"T_CORE": "N-1"},
        "nodes": [
            {
                "id": "N-1",
                "code": "CODE-1",
                "bucket": "DERIVED",
                "status_detail": "LEAN4_VERIFIED",
                "layer": "6_WDP_CANONICAL_CHAPTER",
                "title": "Root Quantum Node",
                "statement": "Finite Hilbert reconstruction core.",
                "holds_on": ["T_CORE"],
                "defines_terms": ["T_CORE"],
                "artifacts": ["lean4/Root.lean"],
                "lean_module": "OmegaCodex.Root",
                "rust_module": "omega_root",
            },
            {
                "id": "N-2",
                "code": "CODE-2",
                "bucket": "OWED",
                "status_detail": "OPEN_PROOF_OBLIGATION",
                "layer": "6_OWED_BRIDGES",
                "title": "Bridge Obligation",
                "statement": "Awaiting completion.",
                "holds_on": ["T_CORE"],
                "defines_terms": [],
                "artifacts": [],
            },
        ],
        "edges": [
            {"from": "N-1", "to": "N-2", "kind": "derives", "note": "derives"},
        ],
    }


def test_corpus_mapper_validates_negative_controls() -> None:
    atlas = (
        AtlasFileDescriptor(
            rel_path="atlas/external_lean_sources.md",
            media_kind="markdown",
            byte_size=12,
            content_sha256=Sha256Digest(hashlib.sha256(b"# test").hexdigest()),
        ),
    )

    ok_res = build_corpus_snapshot(_minimal_valid_raw(), atlas, TOOLCHAIN_SHA)
    assert ok_res.is_ok
    snap = ok_res.unwrap()
    assert snap.nodes[0].stage_key is StageKey.S09_FINITE_PHYSICS_QUANTUM
    assert len(snap.obligations) == 1
    assert len(snap.proof_anchors) == 2

    # 1. Dangling edge fails closed
    bad_edge = _minimal_valid_raw()
    bad_edge["edges"] = [{"from": "N-1", "to": "GHOST", "kind": "derives"}]
    assert build_corpus_snapshot(bad_edge, atlas, TOOLCHAIN_SHA).unwrap_err().code is StudioErrorCode.DANGLING_EDGE

    # 2. Unknown holds_on term fails closed
    bad_term = _minimal_valid_raw()
    nodes = bad_term["nodes"]
    assert isinstance(nodes, list)
    nodes[1]["holds_on"] = ["UNDECLARED_TERM"]
    assert (
        build_corpus_snapshot(bad_term, atlas, TOOLCHAIN_SHA).unwrap_err().code
        is StudioErrorCode.UNKNOWN_TERM_REFERENCE
    )

    # 3. Unknown status_detail fails closed
    bad_status = _minimal_valid_raw()
    bad_status["nodes"][0]["status_detail"] = "MADE_UP_STATUS"  # type: ignore[index]
    assert (
        build_corpus_snapshot(bad_status, atlas, TOOLCHAIN_SHA).unwrap_err().code
        is StudioErrorCode.UNKNOWN_STATUS_DETAIL
    )

    # 4. Cycle in derives fails closed via compute_transitive_closures
    cyclic = _minimal_valid_raw()
    cyclic["edges"] = [
        {"from": "N-1", "to": "N-2", "kind": "derives"},
        {"from": "N-2", "to": "N-1", "kind": "supplies_terms"},
    ]
    assert (
        build_corpus_snapshot(cyclic, atlas, TOOLCHAIN_SHA).unwrap_err().code
        is StudioErrorCode.CYCLE_DETECTED
    )


def test_live_repo_corpus_mapping_determinism_and_counts() -> None:
    source = LocalRepoCorpusSource(REPO_ROOT)
    raw = source.load_raw_dag().unwrap()
    atlas = source.list_atlas_files().unwrap()

    expected_atlas = sorted(p.name for p in (REPO_ROOT / "atlas").iterdir() if p.is_file())
    assert sorted(doc.rel_path.removeprefix("atlas/") for doc in atlas) == expected_atlas
    assert any(doc.rel_path == "atlas/external_lean_sources.md" for doc in atlas)

    raw_nodes = raw["nodes"]
    raw_edges = raw["edges"]
    raw_terms = raw["terms_catalog"]
    assert isinstance(raw_nodes, list) and isinstance(raw_edges, list) and isinstance(raw_terms, dict)
    expected_edge_keys = {(e["from"], e["to"], e["kind"]) for e in raw_edges}

    snap1 = build_corpus_snapshot(raw, atlas, TOOLCHAIN_SHA).unwrap()
    snap2 = build_corpus_snapshot(raw, atlas, TOOLCHAIN_SHA).unwrap()

    assert snap1.snapshot_sha256 == snap2.snapshot_sha256
    assert {n.dag_id for n in snap1.nodes} == {n["id"] for n in raw_nodes}
    assert {(e.parent_dag_id, e.child_dag_id, e.edge_kind.value) for e in snap1.edges} == expected_edge_keys
    assert {t.term_id for t in snap1.terms} == set(raw_terms)
    assert len(snap1.atlas_documents) == len(expected_atlas)
