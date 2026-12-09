"""Deterministic external source, taxonomy, oversized blob, and M2/M3/M4 contract fixtures."""

from __future__ import annotations

from typing import Any

from harness.contracts import (
    BLOB_TRUNCATION_THRESHOLD_BYTES,
    DAG_V2_SCHEMA_VERSION,
    compute_sha256_bytes,
    compute_sha256_text,
)
from .fixtures_dag_v2 import make_valid_gate_receipt


def make_taxonomy_manifest() -> dict[str, Any]:
    """Multi-domain taxonomy registry covering F7 disciplines."""
    return {
        "schema_version": "1.0.0",
        "subject_systems": {
            "MSC2020": {"domain": "Mathematics", "codes": ["03B38", "68Q45", "81P13", "90C"]},
            "PhySH": {
                "domain": "Physics",
                "codes": [
                    "01f70d47-cbac-4b5a-8ff9-0768e722511b",
                    "645b6143-f550-4fbd-9800-3a1da372088f",
                    "6287ac05-d956-4c3c-9882-8ea7a798f964",
                ],
            },
            "PhilPapers": {"domain": "Philosophy", "codes": ["epistemology", "philosophy-of-mathematics"]},
            "IEEE": {"domain": "Engineering", "codes": ["control-systems", "fault-tolerant-systems"]},
            "MeSH": {"domain": "Medicine", "codes": ["clinical-trial", "biostatistics"]},
            "ATLA": {"domain": "Theology", "codes": ["systematic-theology", "philosophical-theology"]},
        },
    }


def make_synthetic_arxiv_source() -> dict[str, Any]:
    tex = (
        "\\title{Discrete Gauge-Retention Bounds}\n"
        "\\begin{abstract}Finite operational retention bounds under S0_lean_core_host.\\end{abstract}\n"
        "\\section{Main Theorem} Under $S_0$ and $S_4$, distinct states remain separated.\n"
    )
    raw = tex.encode("utf-8")
    return {
        "scheme": "arxiv",
        "identifier": "2611.00421",
        "uri": "https://arxiv.org/abs/2611.00421",
        "media_type": "application/x-tex",
        "raw_bytes": raw,
        "content_sha256": compute_sha256_bytes(raw),
    }


def make_synthetic_zenodo_source() -> dict[str, Any]:
    md = (
        "# Zenodo Companion Deposit\n\n"
        "DOI: 10.5281/zenodo.1234567\n\n"
        "Defines candidate bridge terms `T_zenodo_bridge`.\n"
    )
    raw = md.encode("utf-8")
    return {
        "scheme": "zenodo",
        "identifier": "10.5281/zenodo.1234567",
        "uri": "https://zenodo.org/records/1234567",
        "media_type": "text/markdown",
        "raw_bytes": raw,
        "content_sha256": compute_sha256_bytes(raw),
    }


def make_synthetic_lean_module(
    *,
    with_sorry: bool = False,
    with_classical_choice: bool = False,
) -> str:
    body = "theorem retention_sound : True := trivial\n"
    if with_sorry:
        body = "theorem retention_sound : False := by sorry\n"
    elif with_classical_choice:
        body = "axiom Classical.choice_used : Classical.choice ⟨True.intro⟩ = True.intro\n"
    return f"namespace OmegaCodex\n{body}end OmegaCodex\n"


def make_synthetic_rust_check() -> str:
    return (
        "#[cfg(test)]\nmod tests {\n"
        "    #[test]\n    fn check_dag_v2_contract() { assert_eq!(2 + 2, 4); }\n"
        "}\n"
    )


def make_oversized_payload(size_bytes: int = BLOB_TRUNCATION_THRESHOLD_BYTES + 128) -> bytes:
    """Create a deterministic UTF-8 payload strictly > 256 KB for E6 tests."""
    line = b"0123456789abcdef-OMEGA-CODEX-LARGE-BLOB-RECORD\n"
    repeats = (size_bytes // len(line)) + 1
    return (line * repeats)[:size_bytes]


def make_valid_ingestion_proposal() -> dict[str, Any]:
    src = make_synthetic_arxiv_source()
    stmt = "Candidate claim extracted from arXiv:2611.00421 awaiting host verification."
    cand_node = {
        "schema_version": DAG_V2_SCHEMA_VERSION,
        "id": "OWE-9901",
        "code": "O6.9901",
        "title": "Candidate Retention Bound from arXiv:2611.00421",
        "statement": stmt,
        "statement_sha256": compute_sha256_text(stmt),
        "bucket": "OWED",
        "status_detail": "QUARANTINED_UNVERIFIED",
        "layer": "6_OWED_BRIDGES",
        "holds_on": ["S0_lean_core_host"],
        "defines_terms": ["T_arxiv_2611_00421"],
        "subjects": [{"system": "MSC2020", "code": "68Q45"}],
        "outgoing_edge_ids": [],
        "incoming_edge_ids": [],
        "artifacts": [
            {
                "kind": "external_uri",
                "role": "source_paper",
                "scheme": "arxiv",
                "uri": src["uri"],
                "identifier": src["identifier"],
                "cached_cas_sha256": src["content_sha256"],
                "triage_disposition": "QUARANTINED_UNVERIFIED",
            }
        ],
        "revision": 1,
        "gate_status": "QUARANTINED_UNVERIFIED",
    }
    return {
        "proposal_id": "PROP-2026-0001",
        "source_sha256": src["content_sha256"],
        "authority_effect": "None",
        "triage_status": "QUARANTINED_UNVERIFIED",
        "new_nodes": [cand_node],
        "new_edges": [],
    }


def make_valid_paper_compile_output() -> dict[str, Any]:
    return {
        "paper_id": "PAPER-DAGV2-001",
        "sections": [
            {"index": i, "title": f"Section {i}", "markdown": f"Content {i}"}
            for i in range(1, 7)
        ],
        "claim_cards": [
            {
                "claim_id": "DER-52",
                "claim_strength": "ESTABLISHED",
                "has_owed_dependency": False,
                "holds_on": ["S0_lean_core_host", "S4_retention_state_bit"],
                "countermodel": "Fails outside finite retention bit carrier.",
            }
        ],
        "claim_ledger": {"claims": [{"claim_id": "DER-52", "status": "ESTABLISHED"}]},
        "references_md": "# References\n\n- DER-52: `dag/v2/evidence/der52_note.md:1-3`\n",
        "lean_census": {"toolchain": "leanprover/lean4:v4.33.0", "theorems_checked": 1, "sorry_count": 0},
        "gate_52_receipt": make_valid_gate_receipt("PAPER-DAGV2-001", "subgraph"),
    }


def make_valid_hybrid_search_result(subject_code: str = "68Q45") -> dict[str, Any]:
    return {
        "snapshot_version": "rev-0001",
        "snapshot_seq": 1,
        "hits": [
            {
                "claim_id": "DER-52",
                "snapshot_version": "rev-0001",
                "rrf_score": 0.912,
                "subjects": [subject_code],
            }
        ],
    }


def make_valid_gap_report() -> dict[str, Any]:
    return {
        "snapshot_version": "rev-0001",
        "gaps": [
            {
                "target_id": "IMG-01",
                "gap_kind": "OWED",
                "detail": "IMAGINED node awaiting constructive edge_terms_docs and Lean/Rust witnesses.",
            }
        ],
    }
