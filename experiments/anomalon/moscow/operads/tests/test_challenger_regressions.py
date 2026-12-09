"""Gate 2 adversarial challenger regression tests for Moscow Operads (omega_codex_1).

AuthorityEffect: None.
GenesisEffect: None.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import pathlib
import re
import sys
from fractions import Fraction

REPO_ROOT = pathlib.Path(__file__).resolve().parents[5]
PFP_OPERADS_CODE = REPO_ROOT / "experiments" / "pfp" / "operads" / "code"
OEOP_CODE = REPO_ROOT / "experiments" / "anomalon" / "moscow" / "operads" / "002_oeop" / "code"
WOLAND_CODE = REPO_ROOT / "experiments" / "woland_swarm" / "code"
CONTRACTS_PATH = REPO_ROOT / "experiments" / "anomalon" / "operads" / "contracts.py"
DAG_PATH = REPO_ROOT / "experiments" / "anomalon" / "moscow" / "operads" / "dag" / "derivation_dag.json"

for _p in (PFP_OPERADS_CODE, OEOP_CODE, WOLAND_CODE):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import oeop_parity_bridge as oeop  # noqa: E402
from pfp_operads import Refusal, RefusalCode, check_tree_refines_coarse  # noqa: E402
from woland_swarm import operad_eis_pciv as pciv  # noqa: E402


def _load_contracts():
    spec = importlib.util.spec_from_file_location("challenger_anomalon_contracts", CONTRACTS_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_two_signal_forbidden_observer_rejects_case_and_whitespace_variants() -> None:
    """Parity with Rust immune_port.rs: trimmed case-insensitive forbidden observer check."""
    payload = b"canonical_candidate_payload"
    digest = hashlib.sha256(payload).hexdigest()
    req = oeop.ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=1,
        terms_id="terms-1",
    )
    adapter = oeop.OeopImmuneScreenAdapter()
    gate = pciv.TwoSignalDangerGate()

    for observer in ("model", "MODEL ", "llm", "agent", "detector", "matcher", "derived_from_signal1 "):
        oeop_res = adapter.evaluate_two_signal(
            req, signal1=True, signal2=True, observer_id=observer
        )
        assert isinstance(oeop_res, oeop.ImmuneScreenRefusalV1), (
            f"oeop_parity_bridge bypassed TWO_SIGNAL_COLLAPSE for observer_id={observer!r}: {oeop_res}"
        )
        assert oeop_res.reason_code == "TWO_SIGNAL_COLLAPSE"

        pciv_res = gate.evaluate(True, True, observer_id=observer)
        assert pciv_res.code == "TWO_SIGNAL_COLLAPSE" and pciv_res.both_signals_path is False, (
            f"operad_eis_pciv bypassed TWO_SIGNAL_COLLAPSE for observer_id={observer!r}: {pciv_res}"
        )


def test_bytearray_rejected_as_non_sequence_container() -> None:
    """bytearray must be refused as a non-sequence container, not iterated as raw int bytes."""
    tree_res = check_tree_refines_coarse(bytearray(b"Audit"), "Ledger", ["Audit"], "Ledger")
    assert isinstance(tree_res, Refusal)
    assert tree_res.code is RefusalCode.OI5_REFINES

    ddc_res = oeop.check_ddc_sequence(bytearray(b"CE"))
    assert isinstance(ddc_res, Refusal)
    assert ddc_res.code is RefusalCode.INVALID_COLOUR
    assert "sequence" in ddc_res.message.lower()


def test_receipt_and_genome_structural_invariants() -> None:
    """Receipts and prompt genomes must refuse contradictory outcomes, authority drift, and negative parent generations."""
    import pytest

    with pytest.raises(ValueError):
        oeop.OeopParityReceipt.create(
            receipt_id="r-bad",
            holds_on=("closed_c10",),
            supplies_terms=("OeopParityReceipt",),
            outcome="OK",
            disposition="AllowDiagnostic",
            refusal_code="SHOULD_BE_NONE",
            terms_facet=oeop.TermsFacet.HELD,
        )

    contracts = _load_contracts()
    with pytest.raises(ValueError):
        contracts.ThresholdGateReceiptV1(
            passed=True,
            span_passed=False,
            fraction_passed=False,
            span_us=0,
            minimum_span_us=100,
            candidates_count=5,
            roster_size=10,
            candidate_fraction=Fraction(1, 2),
            max_candidate_fraction=Fraction(1, 5),
            reasons=("BAD",),
            authority_effect="Admin",
        )

    with pytest.raises(ValueError):
        pciv.create_prompt_genome(
            source_packet_refs=(("pkt", "sha256:" + "ab" * 32, "prompt"),),
            domain_model=(("name", "core"),),
            parents=(("p1", "sha256:" + "11" * 32, "Repair", -1),),
            declared_generation=0,
            birth_custody="Held",
        )


def test_derivation_dag_claim_hygiene_scope_matches_node_count() -> None:
    """claim_hygiene_scope.supports node count must match counts.nodes."""
    dag = json.loads(DAG_PATH.read_text(encoding="utf-8"))
    supports = dag["claim_hygiene_scope"]["supports"]
    match = re.search(r"\((\d+)\s+total\s+nodes\)", supports)
    assert match is not None
    assert int(match.group(1)) == dag["counts"]["nodes"] == len(dag["nodes"])
