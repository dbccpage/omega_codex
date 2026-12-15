"""Tests for ARE/Symmetry latches — Tier 0 enforcement."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.latches.symmetry_latches import (
    evidence_required,
    min_specimens,
    run_symmetry_suite,
)


class TestMinSpecimens:
    def test_at_minimum(self) -> None:
        assert min_specimens({"specimen_count": 3}, 3).passed

    def test_above_minimum(self) -> None:
        assert min_specimens({"specimen_count": 5}, 3).passed

    def test_below_minimum(self) -> None:
        assert not min_specimens({"specimen_count": 2}, 3).passed

    def test_zero_count(self) -> None:
        assert not min_specimens({"specimen_count": 0}, 1).passed

    def test_missing_key(self) -> None:
        assert not min_specimens({}, 1).passed

    def test_not_dict(self) -> None:
        assert not min_specimens("not a dict", 1).passed  # type: ignore[arg-type]


class TestEvidenceRequired:
    def test_non_empty_evidence(self) -> None:
        assert evidence_required({"evidence": ["obs_1"]}).passed

    def test_empty_evidence(self) -> None:
        assert not evidence_required({"evidence": []}).passed

    def test_missing_evidence(self) -> None:
        assert not evidence_required({}).passed

    def test_evidence_not_list(self) -> None:
        assert not evidence_required({"evidence": "not a list"}).passed

    def test_not_dict(self) -> None:
        assert not evidence_required(42).passed  # type: ignore[arg-type]


class TestSymmetrySuiteIntegration:
    def test_all_pass(self) -> None:
        g = bootstrap_genesis()
        proposal = {"specimen_count": 3, "evidence": ["obs_1", "obs_2"]}
        proofs = run_symmetry_suite(proposal, g)
        assert proofs["MIN_SPECIMENS"] == "pass"
        assert proofs["EVIDENCE_REQUIRED"] == "pass"

    def test_low_specimens_fails(self) -> None:
        g = bootstrap_genesis()
        proposal = {"specimen_count": 2, "evidence": ["obs_1"]}
        proofs = run_symmetry_suite(proposal, g)
        assert proofs["MIN_SPECIMENS"] == "fail"
        assert proofs["EVIDENCE_REQUIRED"] == "pass"

    def test_no_evidence_fails(self) -> None:
        g = bootstrap_genesis()
        proposal = {"specimen_count": 5, "evidence": []}
        proofs = run_symmetry_suite(proposal, g)
        assert proofs["MIN_SPECIMENS"] == "pass"
        assert proofs["EVIDENCE_REQUIRED"] == "fail"

    def test_both_fail(self) -> None:
        g = bootstrap_genesis()
        proposal = {"specimen_count": 0, "evidence": []}
        proofs = run_symmetry_suite(proposal, g)
        assert proofs["MIN_SPECIMENS"] == "fail"
        assert proofs["EVIDENCE_REQUIRED"] == "fail"
