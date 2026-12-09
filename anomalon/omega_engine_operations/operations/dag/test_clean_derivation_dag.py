"""Unit tests for anomalon/omega_engine_operations/operations/dag/clean_derivation_dag.py."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from anomalon.omega_engine_operations.operations.dag.clean_derivation_dag import clean_dag_data


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def test_clean_dag_rewrites_moved_paths_and_preserves_statement_hashes(tmp_path: Path) -> None:
    """Moved Atlas, Lean (receipt-hash disambiguated), and paper paths update while statements stay byte-identical."""
    target_lean = tmp_path / "fm/lean/AnomalonCosmos/WitnessedDifference/LocalCompatibility.lean"
    stub_lean = tmp_path / "fm/lean/Archive/LocalCompatibility.lean"
    lean_src = "theorem three_window_frustrated_parity_obstruction : True := trivial\n"
    _write(target_lean, lean_src)
    _write(stub_lean, "import LocalCompatibility\n")

    rec_path = tmp_path / "dag/derivations/06_wdp/rec.json"
    _write(
        rec_path,
        json.dumps({"source_sha256": hashlib.sha256(lean_src.encode("utf-8")).hexdigest()}),
    )
    _write(tmp_path / "atlas/documentation/atlas_claim_ledger.md", "# Ledger\n")
    _write(
        tmp_path / "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/witnessed_difference_programme.md",
        "# WDP\n",
    )

    stmt = "Exact statement text must remain untouched."
    v1 = {
        "nodes": [
            {
                "id": "DER-52",
                "statement": stmt,
                "artifacts": {
                    "lean_file": "fm/lean/LocalCompatibility.lean",
                    "receipt_json": "dag/derivations/06_wdp/rec.json",
                    "lean_theorems": ["three_window_frustrated_parity_obstruction"],
                    "doc_refs": [
                        "atlas/atlas_claim_ledger.md#der-52",
                        "atlas/atlas_claim_ledger.md#der-52",
                        "atlas/papers/001_witnessed_difference_programme/witnessed_difference_programme.md",
                    ],
                },
            }
        ],
        "edges": [],
        "lean_inventory": [
            {
                "module": "WitnessedDifference.LocalCompatibility",
                "source": "fm/lean/LocalCompatibility.lean",
                "receipt": "dag/derivations/06_wdp/rec.json",
                "theorems": ["three_window_frustrated_parity_obstruction"],
            }
        ],
    }

    cleaned, reloc, report = clean_dag_data(v1, repo_root=tmp_path, reloc={})
    node = cleaned["nodes"][0]
    assert node["statement"] == stmt
    assert node["artifacts"]["lean_file"] == "fm/lean/AnomalonCosmos/WitnessedDifference/LocalCompatibility.lean"
    assert node["artifacts"]["doc_refs"] == [
        "atlas/documentation/atlas_claim_ledger.md#der-52",
        "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/witnessed_difference_programme.md",
    ]
    assert (
        cleaned["lean_inventory"][0]["source"]
        == "fm/lean/AnomalonCosmos/WitnessedDifference/LocalCompatibility.lean"
    )
    assert reloc["fm/lean/LocalCompatibility.lean"] == "fm/lean/AnomalonCosmos/WitnessedDifference/LocalCompatibility.lean"
    assert report["deduped_artifact_lists"] == 1
    assert report["remaining_missing_count"] == 0

