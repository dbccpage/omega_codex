"""Wave 1 Topic 3 (operads) manifest, port boundary, and exactness tests.

AuthorityEffect: None.
Zero mocks; executes strictly against disk state and pure-stdlib contracts.
"""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import pathlib
import re
import sys
from fractions import Fraction

import pytest
import yaml

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
OPERADS_DIR = REPO_ROOT / "experiments" / "anomalon" / "operads"
MANIFEST_PATH = OPERADS_DIR / "DECOMPOSITION_MANIFEST.yaml"
CONTRACTS_PATH = OPERADS_DIR / "contracts.py"

FORBIDDEN_WORDS = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "admission",
)


def _load_contracts_module():
    module_name = "wave1_operads_contracts"
    spec = importlib.util.spec_from_file_location(module_name, CONTRACTS_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    spec.loader.exec_module(module)
    return module


CACHE_DIR_NAMES = {"__pycache__", ".pytest_cache", "target", ".lake"}


def _disk_file_counts(rel_path: str) -> tuple[int, int]:
    target = REPO_ROOT / rel_path
    assert target.exists(), f"missing path: {rel_path}"
    if target.is_file():
        return (1, 1)
    all_files = [p for p in target.rglob("*") if p.is_file()]
    non_cache = [
        p
        for p in all_files
        if not (set(p.parts) & CACHE_DIR_NAMES)
    ]
    return (len(non_cache), len(all_files))


def test_decomposition_manifest_schema_paths_and_counts() -> None:
    manifest = yaml.safe_load(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "moscow.wave1_decomposition_manifest.v1"
    assert manifest["topic"] == "operads"
    assert manifest["tier"] == "tier1"
    assert manifest["authority_effect"] == "None"
    assert manifest["genesis_effect"] == "None"
    assert {"holds_on", "supplies_terms"} <= set(manifest["terms"].keys())

    expected_pfp_paths = {
        "experiments/pfp/operads",
        "experiments/pfp/pfp_core/workflow_families",
        "experiments/pfp/pfp_core/operad_ledger.py",
        "experiments/pfp/pfp_core/operad_pipe.py",
        "experiments/pfp/code/rust/pfp_operads",
        "experiments/pfp/code/rust/core_operads",
        "experiments/pfp/code/rust/core_operad_canon",
        "experiments/pfp/docs/05_EXPANSION_PLAN_OPERADS.md",
    }
    owned_pfp = manifest["owned_pfp_paths"]
    assert {entry["path"] for entry in owned_pfp} == expected_pfp_paths
    assert len(owned_pfp) == len(expected_pfp_paths)

    for entry in owned_pfp:
        if entry.get("present_on_disk", True):
            non_cache, raw = _disk_file_counts(entry["path"])
            assert entry["file_count"] == non_cache, entry["path"]
            assert entry["disposition"]
            if "raw_disk_file_count" in entry:
                assert entry["raw_disk_file_count"] == raw
            if "rs_count" in entry:
                rs_files = [
                    p
                    for p in (REPO_ROOT / entry["path"]).rglob("*.rs")
                    if p.is_file() and not (set(p.parts) & CACHE_DIR_NAMES)
                ]
                assert entry["rs_count"] == len(rs_files), entry["path"]
        else:
            assert not (REPO_ROOT / entry["path"]).exists(), entry["path"]
            assert entry["disposition"]
            assert entry["file_count"] == 0, entry["path"]
            if "rs_count" in entry:
                assert entry["rs_count"] == 0, entry["path"]

    operads_entry = next(
        e for e in owned_pfp if e["path"] == "experiments/pfp/operads"
    )
    overlay = operads_entry["dual_origin_overlay"]
    for sub in overlay["overlay_a_v0_kernel"]["subpaths"]:
        sub_non_cache, _ = _disk_file_counts(sub["path"])
        assert sub["file_count"] == sub_non_cache, sub["path"]
    for sub in overlay["overlay_b_deposited_tree"]["notable_subdirectories"]:
        sub_non_cache, _ = _disk_file_counts(sub["path"])
        assert sub["file_count"] == sub_non_cache, sub["path"]

    for group_key in ("owned_woland_paths", "world_b_rust_owners"):
        for entry in manifest[group_key]:
            non_cache, _ = _disk_file_counts(entry["path"])
            assert entry["file_count"] == non_cache, entry["path"]
            if "rs_count" in entry:
                rs_files = [
                    p
                    for p in (REPO_ROOT / entry["path"]).rglob("*.rs")
                    if p.is_file() and not (set(p.parts) & CACHE_DIR_NAMES)
                ]
                assert entry["rs_count"] == len(rs_files), entry["path"]

    for entry in manifest["world_c_rust_references"]:
        target = REPO_ROOT / entry["path"]
        if entry["present_on_disk"]:
            non_cache, _ = _disk_file_counts(entry["path"])
            assert entry["file_count"] == non_cache, entry["path"]
            for rel_file in entry["files"]:
                assert (REPO_ROOT / rel_file).is_file(), rel_file
        else:
            assert not target.exists(), entry["path"]
            assert entry["file_count"] == 0

    decision_ids = {d["id"] for d in manifest["open_decisions"]}
    assert {
        "OP-DEC-01",
        "OP-DEC-02",
        "OP-DEC-03",
        "OP-DEC-04",
        "OP-DEC-05",
        "OP-DEC-06",
        "D-wo_005-1",
    } <= decision_ids

    neg_ids = {n["id"] for n in manifest["negative_controls_retained"]}
    assert {
        "WF52",
        "WF53",
        "GUEST_SHOWCASE_V1RC",
        "R2_R4_IN_PROMPT_VS_HOST",
        "COPP_V2_COMPACT_14_30X",
        "OMEGA_SANDBOX_ISOLATION_UNAVAILABLE",
    } <= neg_ids


def test_no_forbidden_hype_or_prose_tokens_in_wave1_deliverables() -> None:
    for path in (MANIFEST_PATH, CONTRACTS_PATH):
        text = path.read_text(encoding="utf-8").lower()
        for word in FORBIDDEN_WORDS:
            pattern = r"\b" + re.escape(word) + r"\b"
            assert not re.search(pattern, text), f"forbidden {word!r} in {path.name}"


def test_contracts_ast_has_zero_eis_imports_and_zero_floats() -> None:
    source = CONTRACTS_PATH.read_text(encoding="utf-8")
    tree = ast.parse(source)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod = alias.name.lower()
                assert "eis" not in mod.split(".")
                assert "immune" not in mod
                assert mod != "unittest"
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").lower()
            assert "eis" not in mod.split(".")
            assert "immune" not in mod
            assert "epistemic_immune_system" not in mod
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float constant forbidden in contracts.py: {node.value}")


def test_immune_screen_request_validation_and_protocol_outcomes() -> None:
    contracts = _load_contracts_module()
    payload = b'{"kind":"SkillOperandV1","op_id":"op_alpha"}'
    digest = hashlib.sha256(payload).hexdigest()

    req = contracts.ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=2,
        terms_id="terms.operads.v1",
    )
    assert req.digest_matches_bytes() is True

    with pytest.raises(ValueError, match="candidate_sha256"):
        contracts.ImmuneScreenRequestV1(
            candidate_sha256="abc",
            canonical_bytes=payload,
            lineage_depth=0,
            terms_id="terms.operads.v1",
        )
    with pytest.raises(ValueError, match="candidate_sha256"):
        contracts.ImmuneScreenRequestV1(
            candidate_sha256=digest.upper(),
            canonical_bytes=payload,
            lineage_depth=0,
            terms_id="terms.operads.v1",
        )
    with pytest.raises(ValueError, match="canonical_bytes"):
        contracts.ImmuneScreenRequestV1(
            candidate_sha256=digest,
            canonical_bytes=b"",
            lineage_depth=0,
            terms_id="terms.operads.v1",
        )
    with pytest.raises(ValueError, match="lineage_depth"):
        contracts.ImmuneScreenRequestV1(
            candidate_sha256=digest,
            canonical_bytes=payload,
            lineage_depth=True,
            terms_id="terms.operads.v1",
        )
    with pytest.raises(ValueError, match="lineage_depth"):
        contracts.ImmuneScreenRequestV1(
            candidate_sha256=digest,
            canonical_bytes=payload,
            lineage_depth=-1,
            terms_id="terms.operads.v1",
        )
    with pytest.raises(ValueError, match="terms_id"):
        contracts.ImmuneScreenRequestV1(
            candidate_sha256=digest,
            canonical_bytes=payload,
            lineage_depth=0,
            terms_id="   ",
        )

    class _ConcreteScreenPort:
        def __init__(self, max_depth: int = 8) -> None:
            self.max_depth = max_depth

        def screen_candidate(self, request):
            if not request.digest_matches_bytes():
                return contracts.ImmuneScreenRefusalV1(
                    reason_code="DIGEST_MISMATCH",
                    message="candidate_sha256 does not match canonical_bytes",
                    terms_id=request.terms_id,
                )
            if request.lineage_depth > self.max_depth:
                return contracts.ImmuneScreenRefusalV1(
                    reason_code="LINEAGE_DEPTH_EXCEEDED",
                    message="lineage_depth exceeds declared bound",
                    terms_id=request.terms_id,
                )
            if b"FORBIDDEN_BYPASS" in request.canonical_bytes:
                return contracts.ImmuneScreenVerdictV1(
                    disposition=contracts.ImmuneScreenDisposition.Quarantine,
                    candidate_sha256=request.candidate_sha256,
                    terms_id=request.terms_id,
                    rule_id="OP_RULE_001",
                    reason_code="FORBIDDEN_BYPASS_TOKEN",
                )
            return contracts.ImmuneScreenVerdictV1(
                disposition=contracts.ImmuneScreenDisposition.AllowDiagnostic,
                candidate_sha256=request.candidate_sha256,
                terms_id=request.terms_id,
            )

    port = _ConcreteScreenPort(max_depth=4)
    assert isinstance(port, contracts.ImmuneScreenPort)

    allow_verdict = port.screen_candidate(req)
    assert isinstance(allow_verdict, contracts.ImmuneScreenVerdictV1)
    assert allow_verdict.disposition is contracts.ImmuneScreenDisposition.AllowDiagnostic
    assert allow_verdict.authority_effect == "None"
    assert allow_verdict.rule_id is None

    quarantine_bytes = b'{"kind":"SkillOperandV1","token":"FORBIDDEN_BYPASS"}'
    quarantine_req = contracts.ImmuneScreenRequestV1(
        candidate_sha256=hashlib.sha256(quarantine_bytes).hexdigest(),
        canonical_bytes=quarantine_bytes,
        lineage_depth=1,
        terms_id="terms.operads.v1",
    )
    quarantine_verdict = port.screen_candidate(quarantine_req)
    assert isinstance(quarantine_verdict, contracts.ImmuneScreenVerdictV1)
    assert quarantine_verdict.disposition is contracts.ImmuneScreenDisposition.Quarantine
    assert quarantine_verdict.rule_id == "OP_RULE_001"
    assert quarantine_verdict.reason_code == "FORBIDDEN_BYPASS_TOKEN"
    assert quarantine_verdict.authority_effect == "None"

    bad_digest_req = contracts.ImmuneScreenRequestV1(
        candidate_sha256="0" * 64,
        canonical_bytes=payload,
        lineage_depth=1,
        terms_id="terms.operads.v1",
    )
    refusal = port.screen_candidate(bad_digest_req)
    assert isinstance(refusal, contracts.ImmuneScreenRefusalV1)
    assert refusal.reason_code == "DIGEST_MISMATCH"
    assert refusal.authority_effect == "None"

    deep_req = contracts.ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=5,
        terms_id="terms.operads.v1",
    )
    depth_refusal = port.screen_candidate(deep_req)
    assert isinstance(depth_refusal, contracts.ImmuneScreenRefusalV1)
    assert depth_refusal.reason_code == "LINEAGE_DEPTH_EXCEEDED"

    with pytest.raises(ValueError, match="rule_id"):
        contracts.ImmuneScreenVerdictV1(
            disposition=contracts.ImmuneScreenDisposition.Quarantine,
            candidate_sha256=digest,
            terms_id="terms.operads.v1",
        )
    with pytest.raises(ValueError, match="AllowDiagnostic"):
        contracts.ImmuneScreenVerdictV1(
            disposition=contracts.ImmuneScreenDisposition.AllowDiagnostic,
            candidate_sha256=digest,
            terms_id="terms.operads.v1",
            rule_id="OP_RULE_001",
            reason_code="UNEXPECTED",
        )
    with pytest.raises(ValueError, match="authority_effect"):
        contracts.ImmuneScreenRefusalV1(
            reason_code="TEST",
            message="msg",
            authority_effect="Promoted",
        )


def test_big_rational_threshold_gate_zero_float_exactness() -> None:
    contracts = _load_contracts_module()
    gate = contracts.BigRationalThresholdGateV1(
        minimum_ledger_days=7,
        max_candidate_fraction=Fraction(1, 3),
    )

    with pytest.raises(ValueError, match="Fraction"):
        contracts.BigRationalThresholdGateV1(
            minimum_ledger_days=7,
            max_candidate_fraction=0.33,
        )
    with pytest.raises(ValueError, match="exact int"):
        contracts.BigRationalThresholdGateV1(
            minimum_ledger_days=True,
            max_candidate_fraction=Fraction(1, 3),
        )

    day_us = contracts.DAY_US
    exact_pass = gate.evaluate(
        first_us=1_000_000,
        last_us=1_000_000 + 7 * day_us,
        candidates_count=1,
        roster_size=3,
    )
    assert exact_pass.passed is True
    assert exact_pass.span_passed is True
    assert exact_pass.fraction_passed is True
    assert exact_pass.candidate_fraction == Fraction(1, 3)
    assert exact_pass.reasons == ()
    assert exact_pass.authority_effect == "None"

    one_us_short = gate.evaluate(
        first_us=1_000_000,
        last_us=1_000_000 + 7 * day_us - 1,
        candidates_count=1,
        roster_size=3,
    )
    assert one_us_short.passed is False
    assert one_us_short.span_passed is False
    assert one_us_short.fraction_passed is True
    assert one_us_short.reasons == ("SPAN_BELOW_MINIMUM_DAYS",)

    # High-precision rational boundary where IEEE-754 float64 collapses both to 1/3.
    scale = 10**18
    just_below = gate.evaluate(
        first_us=0,
        last_us=7 * day_us,
        candidates_count=333_333_333_333_333_333,
        roster_size=scale,
    )
    assert just_below.passed is True
    assert just_below.fraction_passed is True

    just_above = gate.evaluate(
        first_us=0,
        last_us=7 * day_us,
        candidates_count=333_333_333_333_333_334,
        roster_size=scale,
    )
    assert just_above.passed is False
    assert just_above.fraction_passed is False
    assert just_above.reasons == ("CANDIDATE_FRACTION_EXCEEDS_CEILING",)

    with pytest.raises(ValueError, match="ledger end precedes its start"):
        gate.check_span_us(100, 99)
    with pytest.raises(ValueError, match="exact int"):
        gate.check_span_us(0.0, 7 * day_us)
    with pytest.raises(ValueError, match="exact int"):
        gate.check_candidate_fraction(1.0, 3)
    with pytest.raises(ValueError, match="exceed roster_size"):
        gate.check_candidate_fraction(4, 3)
