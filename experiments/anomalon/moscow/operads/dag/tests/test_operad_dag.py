"""Zero-mock tests and mutation falsifiers for the canonical Moscow Operads DAG.

AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import json
import pathlib
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

import pytest

DAG_DIR = pathlib.Path(__file__).resolve().parents[1]
REPO_ROOT = pathlib.Path(__file__).resolve().parents[6]
DAG_PATH = DAG_DIR / "derivation_dag.json"
DAG_DOC_PATH = DAG_DIR / "derivation_dag.md"
VALIDATOR_PATH = DAG_DIR / "validate_operad_dag.py"
COVERAGE_DOC_PATH = REPO_ROOT / "experiments" / "pfp" / "dag" / "operad_coverage.md"

sys.path.insert(0, str(DAG_DIR))
import validate_operad_dag  # noqa: E402

_RETIRED_TERM = "admis" + "sion"
_FORBIDDEN_HYPE = (
    "pro" + "ves",
    "guaran" + "tees",
    "mathematically " + "verifies",
    "fundament" + "ally",
    "true " + "intelligence",
    "impos" + "sible",
    "uni" + "versal",
    "flaw" + "less",
    "per" + "fectly",
    "clear" + "ly",
    "obvi" + "ously",
    "sim" + "ply",
    "mere" + "ly",
    "weapon" + "ized",
)
_MD_LINK_RE = re.compile(r"\]\(<?([^\s)>]+)>?\)")


def _load_dag() -> dict:
    return json.loads(DAG_PATH.read_text(encoding="utf-8"))


def test_live_dag_validates_and_cli_prints_valid() -> None:
    summary = validate_operad_dag.validate_dag_file(DAG_PATH)
    assert summary.valid is True
    assert summary.bucket_counts == {"DERIVED": 29, "OWED": 10, "IMAGINED": 4}
    assert summary.total_nodes == 43
    assert summary.total_edges == 124
    assert summary.claims_covered == 32
    assert summary.decisions_covered == 7

    proc = subprocess.run(
        [sys.executable, str(VALIDATOR_PATH)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    assert proc.stdout.strip() == "VALID"


def test_cycle_mutation_is_rejected() -> None:
    mutated = copy.deepcopy(_load_dag())
    from_id = "DER-OP-02"
    to_id = "DER-OP-01"
    edge = {
        "schema_version": "2.0.0",
        "edge_id": f"EDGE::{from_id}::derives::{to_id}",
        "from_id": from_id,
        "to_id": to_id,
        "kind": "derives",
        "is_deductive": True,
        "terms_applied": [],
        "edge_terms_docs": [],
        "gate_status": "APPROVED",
        "note": "Injected cycle for negative control.",
    }
    mutated["edges"].append(edge)
    mutated["counts"]["edges"] += 1
    for node in mutated["nodes"]:
        if node["id"] == from_id:
            node["outgoing_edge_ids"].append(edge["edge_id"])
        if node["id"] == to_id:
            node["incoming_edge_ids"].append(edge["edge_id"])

    with pytest.raises(validate_operad_dag.DagValidationError, match="Cycle detected"):
        validate_operad_dag.validate_dag_data(mutated)


def test_missing_supplies_terms_edge_is_rejected() -> None:
    mutated = copy.deepcopy(_load_dag())
    removed = next(e for e in mutated["edges"] if e["kind"] == "supplies_terms" and e["to_id"] == "DER-OP-01")
    mutated["edges"].remove(removed)
    mutated["counts"]["edges"] -= 1
    for node in mutated["nodes"]:
        if node["id"] == removed["from_id"]:
            node["outgoing_edge_ids"].remove(removed["edge_id"])
        if node["id"] == removed["to_id"]:
            node["incoming_edge_ids"].remove(removed["edge_id"])

    with pytest.raises(validate_operad_dag.DagValidationError, match="missing supplies_terms"):
        validate_operad_dag.validate_dag_data(mutated)


def test_classical_choice_in_allowed_axioms_is_rejected() -> None:
    mutated = copy.deepcopy(_load_dag())
    for node in mutated["nodes"]:
        if node["id"] == "DER-OP-18":
            for art in node["artifacts"]:
                if art["kind"] == "lean_decl":
                    art["allowed_axioms"].append("Classical.choice")
                    break
            break

    with pytest.raises(validate_operad_dag.DagValidationError, match="forbidden axioms"):
        validate_operad_dag.validate_dag_data(mutated)


def test_missing_lean_theorem_symbol_is_rejected() -> None:
    mutated = copy.deepcopy(_load_dag())
    for node in mutated["nodes"]:
        if node["id"] == "DER-OP-01":
            for art in node["artifacts"]:
                if art["kind"] == "lean_decl":
                    art["theorems"].append("nonexistent_theorem_symbol_xyz")
                    break
            break

    with pytest.raises(validate_operad_dag.DagValidationError, match="not found"):
        validate_operad_dag.validate_dag_data(mutated)


def test_authority_effect_escalation_is_rejected() -> None:
    mutated = copy.deepcopy(_load_dag())
    mutated["authority_effect"] = "Execute"
    with pytest.raises(validate_operad_dag.DagValidationError, match="authority_effect"):
        validate_operad_dag.validate_dag_data(mutated)


def test_claim_hygiene_scope_node_count_mismatch_is_rejected() -> None:
    mutated = copy.deepcopy(_load_dag())
    mutated["claim_hygiene_scope"]["supports"] = mutated["claim_hygiene_scope"]["supports"].replace(
        "(43 total nodes)", "(44 total nodes)"
    )
    with pytest.raises(validate_operad_dag.DagValidationError, match="total nodes"):
        validate_operad_dag.validate_dag_data(mutated)


def test_retired_term_and_hype_word_are_rejected() -> None:
    mutated_retired = copy.deepcopy(_load_dag())
    mutated_retired["nodes"][0]["title"] = f"Bad {_RETIRED_TERM} wording"
    with pytest.raises(validate_operad_dag.DagValidationError, match="Retired term"):
        validate_operad_dag.validate_dag_data(mutated_retired)

    mutated_hype = copy.deepcopy(_load_dag())
    mutated_hype["nodes"][0]["title"] = f"This {_FORBIDDEN_HYPE[0]} everything"
    with pytest.raises(validate_operad_dag.DagValidationError, match="Forbidden Claim Hygiene"):
        validate_operad_dag.validate_dag_data(mutated_hype)


def test_imagined_to_derived_edge_is_rejected() -> None:
    mutated = copy.deepcopy(_load_dag())
    from_id = "IMG-OP-22"
    to_id = "DER-OP-01"
    edge = {
        "schema_version": "2.0.0",
        "edge_id": f"EDGE::{from_id}::derives::{to_id}",
        "from_id": from_id,
        "to_id": to_id,
        "kind": "derives",
        "is_deductive": True,
        "terms_applied": [],
        "edge_terms_docs": [],
        "gate_status": "QUARANTINED_UNVERIFIED",
        "note": "Invalid epistemic reverse edge.",
    }
    mutated["edges"].append(edge)
    mutated["counts"]["edges"] += 1
    for node in mutated["nodes"]:
        if node["id"] == from_id:
            node["outgoing_edge_ids"].append(edge["edge_id"])
        if node["id"] == to_id:
            node["incoming_edge_ids"].append(edge["edge_id"])

    with pytest.raises(validate_operad_dag.DagValidationError, match="Epistemic ordering"):
        validate_operad_dag.validate_dag_data(mutated)


def test_markdown_docs_and_cross_reference_hygiene() -> None:
    dag_doc_text = DAG_DOC_PATH.read_text(encoding="utf-8")
    for raw_link in _MD_LINK_RE.findall(dag_doc_text):
        parts = urlsplit(raw_link)
        if parts.scheme or parts.netloc or not parts.path:
            continue
        target = (DAG_DOC_PATH.parent / unquote(parts.path)).resolve()
        assert target.is_relative_to(REPO_ROOT.resolve()), f"escaping link {raw_link} in {DAG_DOC_PATH.name}"
        assert target.exists(), f"broken local link {raw_link} in {DAG_DOC_PATH.name}"

    dag_doc_lower = dag_doc_text.lower()
    assert _RETIRED_TERM not in dag_doc_lower
    for word in _FORBIDDEN_HYPE:
        assert not re.search(r"\b" + re.escape(word) + r"\b", dag_doc_lower)

    coverage_text = COVERAGE_DOC_PATH.read_text(encoding="utf-8")
    assert "experiments/anomalon/moscow/operads/dag/derivation_dag.json" in coverage_text
    # Validate links in the newly added canonical DAG cross-reference callout.
    callout = "\n".join(coverage_text.splitlines()[:8])
    for raw_link in _MD_LINK_RE.findall(callout):
        parts = urlsplit(raw_link)
        if parts.scheme or parts.netloc or not parts.path:
            continue
        target = (COVERAGE_DOC_PATH.parent / unquote(parts.path)).resolve()
        assert target.is_relative_to(REPO_ROOT.resolve()), f"escaping link {raw_link} in {COVERAGE_DOC_PATH.name}"
        assert target.exists(), f"broken local link {raw_link} in {COVERAGE_DOC_PATH.name}"
