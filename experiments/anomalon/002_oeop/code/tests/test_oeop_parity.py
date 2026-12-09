"""Zero-mock parity tests for the OEOP Python bridge.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import pathlib
import sys

import pytest

_CODE_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(_CODE_DIR) not in sys.path:
    sys.path.insert(0, str(_CODE_DIR))

import oeop_parity_bridge as bridge  # noqa: E402


def _make_request(payload: bytes, *, lineage_depth: int = 1, digest_override: str | None = None):
    sha = digest_override if digest_override is not None else hashlib.sha256(payload).hexdigest()
    return bridge.ImmuneScreenRequestV1(
        candidate_sha256=sha,
        canonical_bytes=payload,
        lineage_depth=lineage_depth,
        terms_id="terms.oeop.parity.v1",
    )


def test_bridge_ast_zero_float_zero_assert_and_zero_admission() -> None:
    src_path = _CODE_DIR / "oeop_parity_bridge.py"
    source = src_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(src_path))
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        assert not (isinstance(node, ast.Name) and node.id == "float")
        assert not isinstance(node, ast.Assert)
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert "eis" not in alias.name.split(".")
        if isinstance(node, ast.ImportFrom) and node.module:
            assert "eis" not in node.module.split(".")
    assert "admission" not in source.lower()


def test_c10_and_op18_subcolours_parity() -> None:
    assert len(bridge.OEOP_C10_COLOURS) == 10
    assert len(bridge.OEOP_SETTLED_SUBCOLOURS) == 8
    assert bridge.Colour.parse("Spec").is_refusal
    assert bridge.Colour.parse("Claim").is_refusal
    assert bridge.Colour.parse("Witness").is_refusal

    assert bridge.erase("Audit.hype_hits") == bridge.Ok(bridge.Colour.AUDIT)
    assert bridge.erase("Audit.verdict") == bridge.Ok(bridge.Colour.AUDIT)
    swap = bridge.check_exact_subcolour("Audit.verdict", "Audit.hype_hits")
    assert isinstance(swap, bridge.Refusal)
    assert swap.code is bridge.RefusalCode.COLOUR_MISMATCH

    tree_ok = bridge.check_tree_refines_coarse(
        ("Audit.verdict", "Code.purged"),
        "Ledger.source_hashes",
        ("Audit", "Code"),
        "Ledger",
    )
    assert isinstance(tree_ok, bridge.Ok)
    assert tree_ok.value["authority_effect"] == "None"

    tree_swapped = bridge.check_tree_refines_coarse(
        ("Code.purged", "Audit.verdict"),
        "Ledger.source_hashes",
        ("Audit", "Code"),
        "Ledger",
    )
    assert isinstance(tree_swapped, bridge.Refusal)
    assert tree_swapped.code is bridge.RefusalCode.OI5_REFINES


def test_terms_facet_and_lifecycle_executability() -> None:
    assert bridge.OEOP_FACET_NAMES == (
        "Declaration",
        "SchemaBinding",
        "ExecutorBinding",
        "Validation",
        "Terms",
    )
    assert bridge.TermsFacet.parse("Held") == bridge.Ok(bridge.TermsFacet.HELD)
    assert bridge.TermsFacet.parse("Unheld") == bridge.Ok(bridge.TermsFacet.UNHELD)
    assert bridge.TermsFacet.parse("Retired") == bridge.Ok(bridge.TermsFacet.RETIRED)
    assert bridge.TermsFacet.parse("Legacy").is_refusal

    held = bridge.LifecycleFacets.parse(
        {
            "Declaration": "Declared",
            "SchemaBinding": "Bound",
            "ExecutorBinding": "Bound",
            "Validation": "Validated",
            "Terms": "Held",
        }
    )
    assert isinstance(held, bridge.Ok)
    assert held.value.is_executable is True

    retired = bridge.LifecycleFacets.parse(
        {
            "Declaration": "Declared",
            "SchemaBinding": "Bound",
            "ExecutorBinding": "Bound",
            "Validation": "Validated",
            "Terms": "Retired",
        }
    )
    assert isinstance(retired, bridge.Ok)
    assert retired.value.is_executable is False


def test_ddc_eight_letter_alphabet_and_cp_refusal() -> None:
    assert len(bridge.OEOP_DDC_LETTERS) == 8
    ok = bridge.check_ddc_sequence(["E", "R", "C", "I", "Lambda", "D", "M", "T"])
    assert ok == bridge.Ok(("E", "R", "C", "I", "Λ", "D", "M", "T"))

    cp_ref = bridge.check_ddc_sequence(["C", "P"])
    assert isinstance(cp_ref, bridge.Refusal)
    assert cp_ref.code is bridge.RefusalCode.INVALID_COLOUR


def test_immune_screen_port_and_two_signal_collapse() -> None:
    adapter = bridge.OeopImmuneScreenAdapter(max_lineage_depth=4)
    assert isinstance(adapter, bridge.ImmuneScreenPort)

    clean_req = _make_request(b'{"kind":"SkillOperandV1","op_id":"lint_code"}')
    allow = adapter.evaluate_two_signal(clean_req, signal1=False, signal2=False, observer_id="HOST")
    assert isinstance(allow, bridge.ImmuneScreenVerdictV1)
    assert allow.disposition is bridge.ImmuneScreenDisposition.AllowDiagnostic
    assert allow.authority_effect == "None"

    quarantine = adapter.evaluate_two_signal(clean_req, signal1=True, signal2=True, observer_id="HOST")
    assert isinstance(quarantine, bridge.ImmuneScreenVerdictV1)
    assert quarantine.disposition is bridge.ImmuneScreenDisposition.Quarantine
    assert quarantine.authority_effect == "None"

    collapse_s2 = adapter.evaluate_two_signal(clean_req, signal1=False, signal2=True, observer_id="HOST")
    assert isinstance(collapse_s2, bridge.ImmuneScreenRefusalV1)
    assert collapse_s2.reason_code == "TWO_SIGNAL_COLLAPSE"
    assert collapse_s2.authority_effect == "None"

    collapse_obs = adapter.evaluate_two_signal(clean_req, signal1=True, signal2=True, observer_id="MODEL")
    assert isinstance(collapse_obs, bridge.ImmuneScreenRefusalV1)
    assert collapse_obs.reason_code == "TWO_SIGNAL_COLLAPSE"

    bad_digest = _make_request(b'{"kind":"SkillOperandV1"}', digest_override="0" * 64)
    mismatch = adapter.screen_candidate(bad_digest)
    assert isinstance(mismatch, bridge.ImmuneScreenRefusalV1)
    assert mismatch.reason_code == "DIGEST_MISMATCH"


def test_big_rational_gate_and_oeop_parity_receipt() -> None:
    gate = bridge.BigRationalThresholdGateV1(
        minimum_ledger_days=7,
        max_candidate_fraction=Fraction(2, 5),
    )
    passed = gate.evaluate(
        first_us=0,
        last_us=7 * bridge.DAY_US,
        candidates_count=2,
        roster_size=5,
    )
    assert passed.passed is True
    assert passed.candidate_fraction == Fraction(2, 5)
    assert passed.authority_effect == "None"

    req = _make_request(b'{"kind":"SkillOperandV1","op_id":"verify_proof"}')
    facets = {
        "Declaration": "Declared",
        "SchemaBinding": "Bound",
        "ExecutorBinding": "Bound",
        "Validation": "Validated",
        "Terms": "Held",
    }
    rcpt = bridge.verify_oeop_bridge_bundle(
        receipt_id="rcpt-oeop-001",
        fine_leaves=("Audit.verdict", "Code.purged"),
        fine_root="Ledger.source_hashes",
        coarse_inputs=("Audit", "Code"),
        coarse_output="Ledger",
        facet_mapping=facets,
        ddc_letters=("E", "R", "C", "I", "Λ", "D", "M", "T"),
        screen_request=req,
        signal1=False,
        signal2=False,
        observer_id="HOST",
    )
    assert rcpt.outcome == "OK"
    assert rcpt.disposition == "AllowDiagnostic"
    assert rcpt.terms_facet is bridge.TermsFacet.HELD
    assert rcpt.authority_effect == "None"
    assert rcpt.authorized_by is None
    assert len(rcpt.digest_sha256) == 64

    refused_rcpt = bridge.verify_oeop_bridge_bundle(
        receipt_id="rcpt-oeop-002",
        fine_leaves=("Audit.verdict", "Code.purged"),
        fine_root="Ledger.source_hashes",
        coarse_inputs=("Audit", "Code"),
        coarse_output="Ledger",
        facet_mapping=facets,
        ddc_letters=("C", "P"),
        screen_request=req,
    )
    assert refused_rcpt.outcome == "REFUSED"
    assert refused_rcpt.refusal_code == "INVALID_COLOUR"
    assert refused_rcpt.authority_effect == "None"
    assert refused_rcpt.authorized_by is None
