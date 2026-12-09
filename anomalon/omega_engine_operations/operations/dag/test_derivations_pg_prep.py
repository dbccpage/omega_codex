"""Unit tests for anomalon/omega_engine_operations/operations/dag/derivations_pg_prep.py and schema totality."""

from __future__ import annotations

import json
import re
from pathlib import Path

from anomalon.omega_engine_operations.operations.dag.derivations_pg_prep import collect_catalog_data


def _write(path: Path, content: bytes | str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(content, bytes):
        path.write_bytes(content)
    else:
        path.write_text(content, encoding="utf-8", newline="\n")


def test_collect_catalog_data_coproduct_and_morphisms(tmp_path: Path) -> None:
    """Text/binary coproduct partition, deterministic IDs, sections, and claim morphisms hold."""
    drv = tmp_path / "dag/derivations"
    _write(
        drv / "06_wdp/der_52_sample.md",
        "# DER-52: Sample\n\n"
        "- **Statement** Local compatibility.\n"
        "- **Holds On (Terms)** S0_lean_core_host\n"
        "- **Discharges / Extends** Extends DER-51.\n"
        "- **Counterexamples / Excluded Scope** countermodel: 3-window triangle.\n"
        "- **Lean / Rust / Receipt Pointers** LocalCompatibility.lean\n",
    )
    _write(drv / "06_wdp/diagram.pdf", b"%PDF-1.4 binary payload\xff\x00")
    _write(drv / ".gitattributes", "*.md text\n")

    layout_path = tmp_path / "dag/derivations_layout.json"
    _write(
        layout_path,
        json.dumps({"folders": {"06_wdp": {"role": "stage", "title": "Witnessed difference"}}}),
    )
    dag_path = tmp_path / "dag/derivation_dag.json"
    _write(
        dag_path,
        json.dumps(
            {
                "nodes": [
                    {
                        "id": "DER-51",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_VERIFIED",
                        "layer": "L4",
                        "title": "Up",
                        "statement": "Upstream statement",
                    },
                    {
                        "id": "DER-52",
                        "bucket": "DERIVED",
                        "status_detail": "LEAN4_VERIFIED",
                        "layer": "L4",
                        "title": "Sample",
                        "statement": "Downstream statement",
                        "artifacts": {"doc_refs": ["dag/derivations/06_wdp/der_52_sample.md#sec"]},
                    },
                ],
                "edges": [{"from": "DER-51", "to": "DER-52", "kind": "derives", "note": "step"}],
            }
        ),
    )
    reloc_path = tmp_path / "dag/derivations/lean_receipt_relocations.json"
    _write(reloc_path, json.dumps({"docs/old_sample.md": "dag/derivations/06_wdp/der_52_sample.md"}))

    res = collect_catalog_data(
        repo_root=tmp_path,
        derivations_dir=drv,
        layout_path=layout_path,
        dag_path=dag_path,
        reloc_path=reloc_path,
        revision="a" * 40,
    )
    summary = res["summary"]
    assert summary["object_count"] == 4  # md, pdf, .gitattributes, lean_receipt_relocations.json
    assert summary["text_body_count"] + summary["binary_meta_count"] == summary["object_count"]
    assert summary["binary_meta_count"] == 1
    assert summary["claim_count"] == 2
    assert summary["dag_morphism_count"] == 1
    assert summary["relocation_morphism_count"] == 1
    assert any(m[1] == "DER-52" and m[2] == "owns_claim" for m in res["claim_morphisms"])
    assert any(m[1] == "DER-52" and m[2] == "cites_claim" for m in res["claim_morphisms"])
    assert any(s[3] == "five_field_claim" for s in res["sections"])

    # Every canonical_code and normalized_slug matches SQL CHECK constraints
    for obj in res["objects"]:
        assert re.fullmatch(r"DRV-[A-Z0-9-]+", obj[1]), obj[1]
        assert re.fullmatch(r"[a-z0-9][a-z0-9_./-]*", obj[3]), obj[3]

