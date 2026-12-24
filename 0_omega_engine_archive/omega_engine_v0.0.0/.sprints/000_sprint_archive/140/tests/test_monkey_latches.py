"""Tests for Monkey latches — Tier 0 enforcement."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.latches.monkey_latches import (
    exact_patch_count,
    lambda_allowlist,
    local_only,
    min_patch_count,
    run_monkey_suite,
)

PATCHES_OK = [
    {"type": "edit", "scope": "local", "lambda_id": 10},
    {"type": "edit", "scope": "local", "lambda_id": 11},
    {"type": "edit", "scope": "local", "lambda_id": 12},
]

PATCHES_BAD_SCOPE = [
    {"type": "edit", "scope": "global", "lambda_id": 10},
    {"type": "edit", "scope": "local", "lambda_id": 11},
    {"type": "edit", "scope": "local", "lambda_id": 12},
]


class TestLocalOnly:
    def test_all_local(self) -> None:
        assert local_only(PATCHES_OK).passed

    def test_one_global(self) -> None:
        assert not local_only(PATCHES_BAD_SCOPE).passed

    def test_empty_fails(self) -> None:
        """R12: empty list is a vacuous-pass defense."""
        assert not local_only([]).passed

    def test_missing_scope_key(self) -> None:
        assert not local_only([{"type": "edit"}]).passed


class TestExactPatchCount:
    def test_exact_match(self) -> None:
        assert exact_patch_count(PATCHES_OK, 3).passed

    def test_too_few(self) -> None:
        assert not exact_patch_count(PATCHES_OK[:2], 3).passed

    def test_too_many(self) -> None:
        assert not exact_patch_count(PATCHES_OK + PATCHES_OK, 3).passed


class TestMinPatchCount:
    def test_at_minimum(self) -> None:
        assert min_patch_count(PATCHES_OK, 3).passed

    def test_above_minimum(self) -> None:
        assert min_patch_count(PATCHES_OK + PATCHES_OK, 1).passed

    def test_below_minimum(self) -> None:
        assert not min_patch_count([], 1).passed


class TestLambdaAllowlist:
    def test_all_in_range(self) -> None:
        assert lambda_allowlist(PATCHES_OK, 1, 420).passed

    def test_boundary_low(self) -> None:
        """lambda_id=1 is IN range [1..420]."""
        patches = [{"type": "edit", "scope": "local", "lambda_id": 1}]
        assert lambda_allowlist(patches, 1, 420).passed

    def test_boundary_high(self) -> None:
        """lambda_id=420 is IN range [1..420]."""
        patches = [{"type": "edit", "scope": "local", "lambda_id": 420}]
        assert lambda_allowlist(patches, 1, 420).passed

    def test_below_range(self) -> None:
        """lambda_id=0 is OUT of range [1..420] (R8 boundary)."""
        patches = [{"type": "edit", "scope": "local", "lambda_id": 0}]
        assert not lambda_allowlist(patches, 1, 420).passed

    def test_above_range(self) -> None:
        """lambda_id=421 is OUT of range [1..420] (R8 boundary)."""
        patches = [{"type": "edit", "scope": "local", "lambda_id": 421}]
        assert not lambda_allowlist(patches, 1, 420).passed

    def test_empty_fails(self) -> None:
        """R12: empty list is a vacuous-pass defense."""
        assert not lambda_allowlist([], 1, 420).passed

    def test_missing_lambda_id(self) -> None:
        patches = [{"type": "edit", "scope": "local"}]
        assert not lambda_allowlist(patches, 1, 420).passed


class TestMonkeySuiteIntegration:
    def test_all_pass(self) -> None:
        g = bootstrap_genesis()
        proofs = run_monkey_suite({"patches": PATCHES_OK}, g)
        assert all(v == "pass" for v in proofs.values())
        assert "MONKEY_LOCAL_ONLY" in proofs
        assert "MONKEY_PATCH_COUNT" in proofs
        assert "MONKEY_MIN_PATCHES" in proofs
        assert "LAMBDA_RANGE" in proofs

    def test_bad_scope_fails(self) -> None:
        g = bootstrap_genesis()
        proofs = run_monkey_suite({"patches": PATCHES_BAD_SCOPE}, g)
        assert proofs["MONKEY_LOCAL_ONLY"] == "fail"

    def test_non_dict_input(self) -> None:
        """Non-dict input produces proofs with fails for missing patches."""
        g = bootstrap_genesis()
        proofs = run_monkey_suite("not a dict", g)
        assert "LAMBDA_RANGE" in proofs
        # Non-dict has no patches → empty list → anti-vacuity (R12) fails
        assert proofs["MONKEY_LOCAL_ONLY"] == "fail"
        assert proofs["LAMBDA_RANGE"] == "fail"
