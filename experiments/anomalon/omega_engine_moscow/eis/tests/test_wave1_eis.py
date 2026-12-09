"""Wave 1 Topic 5 (eis) executable tests: manifest custody, two-signal gate, and exact FDP/Hill checks.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import hashlib
import inspect
import pathlib
import sys
from fractions import Fraction
from typing import Any

import pytest
import yaml

REPO_ROOT = pathlib.Path(__file__).resolve().parents[5]
ANOMALON_DIR = REPO_ROOT / "experiments" / "anomalon"
MOSCOW_DIR = ANOMALON_DIR / "moscow"
EIS_DIR = MOSCOW_DIR / "eis"
MANIFEST_PATH = EIS_DIR / "DECOMPOSITION_MANIFEST.yaml"
CONTRACTS_PATH = EIS_DIR / "contracts.py"
OPERADS_CONTRACTS_PATH = MOSCOW_DIR / "operads" / "contracts.py"
OPERADS_DESIGN_PATH = MOSCOW_DIR / "operads" / "DESIGN.md"

if str(MOSCOW_DIR) not in sys.path:
    sys.path.insert(0, str(MOSCOW_DIR))

from eis.contracts import (  # noqa: E402
    FORBIDDEN_DANGER_OBSERVERS,
    DangerSignalV1,
    DetectorRuleV1,
    HillConsensusCheckV1,
    ImmuneScreenDisposition,
    ImmuneScreenRequestV1,
    Signal1MatchV1,
    TregFdpCheckV1,
    TwoSignalDangerGateV1,
    compute_signal1_digest,
)


def _disk_file_count(path: pathlib.Path) -> int:
    if path.is_file():
        return 1
    if path.is_dir():
        return sum(
            1
            for item in path.rglob("*")
            if item.is_file() and "__pycache__" not in item.parts and item.suffix != ".pyc"
        )
    return 0


def test_decomposition_manifest_parses_and_matches_exact_disk_counts() -> None:
    manifest = yaml.safe_load(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "moscow.wave1_decomposition_manifest.v1"
    assert manifest["topic"] == "eis"
    assert manifest["tier"] == "tier1"
    assert manifest["authority_effect"] == "None"
    assert manifest["genesis_effect"] == "None"
    assert manifest["owned_woland_paths"] == []
    assert "holds_on" in manifest["terms"]
    assert "supplies_terms" in manifest["terms"]

    expected_owned_pfp_paths = [
        "experiments/pfp/eis",
        "experiments/pfp/pfp/domain/immune",
        "experiments/pfp/pfp_core/immunity.py",
        "experiments/pfp/pfp_core/immune_host.py",
        "experiments/pfp/pfp_core/caller_feedback.py",
        "experiments/pfp/pfp_core/exclusions.py",
        "experiments/pfp/pfp_core/wave4_parity_harness.py",
        "experiments/pfp/code/rust/core_epistemic_immune_system",
        "experiments/pfp/docs/06_EXPANSION_PLAN_EIS.md",
    ]
    actual_owned_pfp_paths = [entry["path"] for entry in manifest["owned_pfp_paths"]]
    assert actual_owned_pfp_paths == expected_owned_pfp_paths

    decision_ids = {entry["id"] for entry in manifest["open_decisions"]}
    assert decision_ids == {
        "EIS-DEC-01",
        "EIS-DEC-02",
        "EIS-DEC-03",
        "EIS-DEC-04",
        "EIS-DEC-05",
        "EIS-DEC-06",
        "DX1",
    }

    neg_ids = {entry["id"] for entry in manifest["negative_controls_retained"]}
    assert "WF53" in neg_ids

    for section in (
        "owned_pfp_paths",
        "world_b_rust_owners",
        "world_c_rust_references",
        "read_only_dependencies",
    ):
        entries = manifest[section]
        assert len(entries) >= 1, f"{section} must not be empty"
        for entry in entries:
            target = REPO_ROOT / entry["path"]
            assert target.exists(), f"Missing path on disk: {entry['path']}"
            if entry["kind"] == "file":
                assert target.is_file(), f"Expected file: {entry['path']}"
            elif entry["kind"] == "directory":
                assert target.is_dir(), f"Expected directory: {entry['path']}"
            else:
                raise AssertionError(f"Unknown kind {entry['kind']!r} for {entry['path']}")
            if "file_count" in entry:
                actual_count = _disk_file_count(target)
                assert actual_count == entry["file_count"], (
                    f"{entry['path']}: manifest file_count={entry['file_count']} != disk={actual_count}"
                )


def test_contracts_have_zero_circular_operads_imports() -> None:
    tree = ast.parse(CONTRACTS_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert "operads" not in alias.name
        elif isinstance(node, ast.ImportFrom):
            module = node.module or ""
            assert "operads" not in module


@pytest.mark.parametrize(
    ("match_present", "danger_present", "expected_ok", "expected_code_or_disp"),
    [
        (False, False, True, ImmuneScreenDisposition.ALLOW_DIAGNOSTIC),
        (True, False, False, "TWO_SIGNAL_COLLAPSE"),
        (False, True, False, "TWO_SIGNAL_COLLAPSE"),
        (True, True, True, ImmuneScreenDisposition.QUARANTINE),
    ],
)
def test_two_signal_danger_gate_all_four_permutations_rq_eis_01(
    match_present: bool,
    danger_present: bool,
    expected_ok: bool,
    expected_code_or_disp: Any,
) -> None:
    rule = DetectorRuleV1(rule_id="rule-hype-01", pattern=r"\bFORBIDDEN_PAYLOAD\b")
    gate = TwoSignalDangerGateV1(rules=(rule,))

    payload = (
        b"candidate contains FORBIDDEN_PAYLOAD token"
        if match_present
        else b"candidate contains benign diagnostic content"
    )
    digest = hashlib.sha256(payload).digest()
    danger = (
        DangerSignalV1(
            danger_type="MALFORMED_PAYLOAD",
            observer_id="host.rust.symbol_host_runtime",
            evidence_digest="sha256:" + ("a" * 64),
            defect_count=1,
            evidence_spans=((0, 9),),
        )
        if danger_present
        else None
    )

    req = ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=1,
        terms_id="terms.wave1.eis.v1",
        danger_signal=danger,
    )

    outcome = gate.screen_candidate(req)
    assert outcome.is_ok is expected_ok
    if expected_ok:
        verdict = outcome.unwrap()
        assert verdict.authority_effect == "None"
        assert verdict.disposition == expected_code_or_disp
        if match_present and danger_present:
            assert verdict.rule_id == "rule-hype-01"
        else:
            assert verdict.disposition is not ImmuneScreenDisposition.QUARANTINE
    else:
        refusal = outcome.unwrap_err()
        assert refusal.authority_effect == "None"
        assert refusal.code == expected_code_or_disp

    # Also verify direct evaluate_signals path matches identically
    matches = (
        (Signal1MatchV1(rule_id="rule-hype-01", pattern_matched="FORBIDDEN_PAYLOAD", offset=19),)
        if match_present
        else ()
    )
    direct = gate.evaluate_signals(
        matches=matches,
        danger=danger,
        candidate_sha256=digest,
        terms_id="terms.wave1.eis.v1",
    )
    assert direct.is_ok is expected_ok
    if expected_ok:
        assert direct.unwrap().disposition == expected_code_or_disp
    else:
        assert direct.unwrap_err().code == expected_code_or_disp


@pytest.mark.parametrize("bad_observer", sorted(FORBIDDEN_DANGER_OBSERVERS) + ["MODEL", "LLM", "rule-hype-01"])
def test_two_signal_gate_refuses_coupled_or_forbidden_observers(bad_observer: str) -> None:
    rule = DetectorRuleV1(rule_id="rule-hype-01", pattern=r"FORBIDDEN_PAYLOAD")
    gate = TwoSignalDangerGateV1(rules=(rule,))
    payload = b"FORBIDDEN_PAYLOAD"
    req = ImmuneScreenRequestV1(
        candidate_sha256=hashlib.sha256(payload).digest(),
        canonical_bytes=payload,
        lineage_depth=0,
        terms_id="terms.wave1.eis.v1",
        danger_signal=DangerSignalV1(
            danger_type="REPLAY_FAILURE",
            observer_id=bad_observer,
            evidence_digest="sha256:" + ("b" * 64),
            defect_count=1,
        ),
    )
    outcome = gate.screen_candidate(req)
    assert outcome.is_err
    assert outcome.unwrap_err().code == "TWO_SIGNAL_COLLAPSE"


def test_two_signal_gate_refuses_digest_echo_overlap_empty_observer_and_unknown_kind() -> None:
    rule = DetectorRuleV1(rule_id="rule-hype-01", pattern=r"FORBIDDEN_PAYLOAD")
    gate = TwoSignalDangerGateV1(rules=(rule,), detector_predicates=frozenset({"PROTECTED_FIELD_VIOLATION"}))
    payload = b"FORBIDDEN_PAYLOAD"
    digest = hashlib.sha256(payload).digest()
    matches = rule.find_matches(payload.decode("utf-8"))
    s1_digest = compute_signal1_digest(matches)

    echo_req = ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=0,
        terms_id="terms.wave1.eis.v1",
        danger_signal=DangerSignalV1(
            danger_type="REPLAY_FAILURE",
            observer_id="host.replay_checker",
            evidence_digest=s1_digest,
        ),
    )
    assert gate.screen_candidate(echo_req).unwrap_err().code == "TWO_SIGNAL_COLLAPSE"

    overlap_req = ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=0,
        terms_id="terms.wave1.eis.v1",
        danger_signal=DangerSignalV1(
            danger_type="REPLAY_FAILURE",
            observer_id="host.replay_checker",
            evidence_digest="sha256:" + ("c" * 64),
            evidence_spans=((2, 8),),
        ),
    )
    assert gate.screen_candidate(overlap_req).unwrap_err().code == "TWO_SIGNAL_COLLAPSE"

    pred_req = ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=0,
        terms_id="terms.wave1.eis.v1",
        danger_signal=DangerSignalV1(
            danger_type="PROTECTED_FIELD_VIOLATION",
            observer_id="host.replay_checker",
            evidence_digest="sha256:" + ("d" * 64),
        ),
    )
    assert gate.screen_candidate(pred_req).unwrap_err().code == "TWO_SIGNAL_COLLAPSE"

    unwitnessed_req = ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=0,
        terms_id="terms.wave1.eis.v1",
        danger_signal=DangerSignalV1(
            danger_type="REPLAY_FAILURE",
            observer_id="   ",
            evidence_digest="sha256:" + ("e" * 64),
        ),
    )
    assert gate.screen_candidate(unwitnessed_req).unwrap_err().code == "UNWITNESSED_DANGER_SIGNAL"

    unknown_kind_req = ImmuneScreenRequestV1(
        candidate_sha256=digest,
        canonical_bytes=payload,
        lineage_depth=0,
        terms_id="terms.wave1.eis.v1",
        danger_signal=DangerSignalV1(
            danger_type="UNKNOWN_DANGER_KIND",
            observer_id="host.replay_checker",
            evidence_digest="sha256:" + ("f" * 64),
        ),
    )
    assert gate.screen_candidate(unknown_kind_req).unwrap_err().code == "UNREGISTERED_DANGER_KIND"


def test_structural_compatibility_with_immune_screen_port() -> None:
    gate = TwoSignalDangerGateV1()
    sig = inspect.signature(gate.screen_candidate)
    assert list(sig.parameters.keys()) == ["req"]

    operads_spec = OPERADS_DESIGN_PATH.read_text(encoding="utf-8")
    for required_symbol in (
        "ImmuneScreenPort",
        "screen_candidate",
        "candidate_sha256",
        "canonical_bytes",
        "lineage_depth",
        "terms_id",
        "AllowDiagnostic",
        "Quarantine",
    ):
        assert required_symbol in operads_spec

    payload = b"clean canonical bytes"
    req = ImmuneScreenRequestV1(
        candidate_sha256=hashlib.sha256(payload).digest(),
        canonical_bytes=payload,
        lineage_depth=2,
        terms_id="terms.port.check.v1",
    )
    res = gate.screen_candidate(req)
    assert res.is_ok
    assert res.unwrap().disposition == ImmuneScreenDisposition.ALLOW_DIAGNOSTIC

    if OPERADS_CONTRACTS_PATH.is_file():
        import importlib.util

        spec = importlib.util.spec_from_file_location(
            "wave1_operads_contracts_ref", OPERADS_CONTRACTS_PATH
        )
        assert spec is not None and spec.loader is not None
        operads_contracts = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = operads_contracts
        spec.loader.exec_module(operads_contracts)

        port_cls = getattr(operads_contracts, "ImmuneScreenPort")
        port_sig = inspect.signature(port_cls.screen_candidate)
        port_params = [name for name in port_sig.parameters if name != "self"]
        assert port_params == ["req"]
        if getattr(port_cls, "_is_runtime_protocol", False):
            assert isinstance(gate, port_cls)


def test_treg_fdp_check_boundaries_and_overflow_safety_rq_eis_03() -> None:
    checker = TregFdpCheckV1()
    assert checker.max_fdp == Fraction(1, 10)
    assert checker.min_samples == 10

    # Exact boundary: 1 / (1 + 9) == 1/10 <= 1/10 -> within bound
    at_boundary = checker.evaluate(tp=9, fp=1)
    assert at_boundary.fdp == Fraction(1, 10)
    assert at_boundary.within_fdp_bound is True
    assert at_boundary.propose_anergy is False
    assert at_boundary.status == "WITHIN_FDP_BOUND"
    assert at_boundary.metric_label == "FDP_FP_OVER_TP_PLUS_FP"
    assert at_boundary.authority_effect == "None"

    # Strictly above boundary: 2 / (2 + 8) == 1/5 > 1/10 -> propose anergy
    over_boundary = checker.evaluate(tp=8, fp=2)
    assert over_boundary.fdp == Fraction(1, 5)
    assert over_boundary.within_fdp_bound is False
    assert over_boundary.propose_anergy is True
    assert over_boundary.status == "EXCEEDS_FDP_BOUND"

    # Larger sample count boundary
    assert checker.evaluate(tp=90, fp=10).propose_anergy is False
    assert checker.evaluate(tp=89, fp=11).propose_anergy is True

    # Below min_samples=10 does not trigger suspension
    below_min = checker.evaluate(tp=0, fp=9)
    assert below_min.total_samples == 9
    assert below_min.status == "INSUFFICIENT_SAMPLES"
    assert below_min.within_fdp_bound is True
    assert below_min.propose_anergy is False
    assert below_min.fdp == Fraction(1, 1)

    zero_samples = checker.evaluate(tp=0, fp=0)
    assert zero_samples.fdp is None
    assert zero_samples.status == "INSUFFICIENT_SAMPLES"
    assert zero_samples.propose_anergy is False

    # 129-bit / u64-scale exact integer arithmetic without overflow or float rounding
    large_exact = checker.evaluate(tp=9 * (10**18), fp=10**18)
    assert large_exact.fdp == Fraction(1, 10)
    assert large_exact.propose_anergy is False
    large_over = checker.evaluate(tp=9 * (10**18), fp=(10**18) + 1)
    assert large_over.propose_anergy is True

    # Optional true_negatives computes FPR separately without conflating FDP
    with_tn = checker.evaluate(tp=9, fp=1, true_negatives=90)
    assert with_tn.fdp == Fraction(1, 10)
    assert with_tn.fpr == Fraction(1, 91)
    assert with_tn.metric_label == "FDP_FP_OVER_TP_PLUS_FP"

    with pytest.raises(TypeError):
        checker.evaluate(tp=9.0, fp=1)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        checker.evaluate(tp=True, fp=1)
    with pytest.raises(TypeError):
        TregFdpCheckV1(max_fdp=0.1)  # type: ignore[arg-type]


def test_exact_hill_consensus_check_zero_float_and_bounds() -> None:
    hill = HillConsensusCheckV1(
        coefficient=2,
        half_maximal_constant=Fraction(3, 1),
        threshold=Fraction(1, 2),
    )
    assert hill.response(0) == Fraction(0, 1)
    assert hill.reaches_threshold(0) is False
    assert hill.response(3) == Fraction(1, 2)
    assert hill.reaches_threshold(3) is True
    assert hill.response(Fraction(3, 2)) == Fraction(1, 5)
    assert hill.reaches_threshold(Fraction(3, 2)) is False

    with pytest.raises(ValueError, match="HILL_COEFFICIENT_OUT_OF_RANGE"):
        HillConsensusCheckV1(coefficient=1024, half_maximal_constant=Fraction(1, 1), threshold=Fraction(1, 2))
    with pytest.raises(ValueError, match="HILL_COEFFICIENT_OUT_OF_RANGE"):
        HillConsensusCheckV1(coefficient=0, half_maximal_constant=Fraction(1, 1), threshold=Fraction(1, 2))
    with pytest.raises(TypeError):
        hill.response(1.5)  # type: ignore[arg-type]
    with pytest.raises(TypeError):
        hill.response(True)
