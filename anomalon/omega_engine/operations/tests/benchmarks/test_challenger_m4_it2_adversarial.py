# -*- coding: utf-8 -*-
"""Adversarial Stress Harness for Milestone 4 Iteration 2 (Challenger M4-It2-1).

Clean Architecture Layer: Operations Scoped Tests
Agent: Challenger M4-It2-1 (Empirical Challenger)
Milestone: Milestone 4 Iteration 2 (Cochain Complex & Exception Adversary)
AuthorityEffect: None
Governance: AGENTS.md, Lev Landau Theoretical Minimum (Classes 1-5), Soviet Inspector Hard Veto

Adversarial Stress Testing Scope:
1. ExactRational Value Object:
   - Order comparisons (<, <=, >, >=) across negative numerators, positive denominators, and equal unreduced forms.
   - abs() correctness across negative, positive, and zero.
   - Strict float rejection (float, numpy.float64, Decimal, bool).
2. Cochain Complex & Witness Verification:
   - Candidate vectors violating cycle condition d0 * x != 0.
   - Complexes violating chain law d1 * d0 != 0.
   - Candidate vectors violating degree-k L1 norm bound (sum |x_i| > k) with integer and rational bounds.
   - Dimension mismatches between candidate vector and d0 (fewer entries, extra entries).
   - Type validation and float injection into degree_k on WitnessVerificationRequest.
3. PyO3 Native Exception Translation:
   - Verify that simulated native crashes in both flux and complex execution return
     Err(Refusal(code="NATIVE_EXECUTION_FAILED", ...)) and are NEVER silently swallowed or bypassed.
"""

from __future__ import annotations

import decimal
import hashlib
import math
from typing import Any
import pytest

from anomalon.omega_engine.operations.domain.ports.witness_port import (
    CochainComplex,
    ExactRational,
    FloatForbiddenError,
    RationalError,
    WitnessVerificationError,
    WitnessVerificationRequest,
    WitnessVerificationResult,
)
from anomalon.omega_engine.operations.infrastructure.rust_host.witness_adapter import (
    RustWitnessAdapter,
)


# ==============================================================================
# Landau Class 1: Exact Rational Order Invariants & Algebraic Properties
# ==============================================================================

class TestExactRationalOrderAndAlgebraicInvariants:
    """Class 1: Strict mathematical order comparisons, canonical reduction, and abs."""

    @pytest.mark.parametrize(
        "p1, q1, p2, q2, expected_lt, expected_le, expected_gt, expected_ge, expected_eq",
        [
            # Positive fractions
            (1, 2, 3, 4, True, True, False, False, False),
            (3, 4, 1, 2, False, False, True, True, False),
            # Equal unreduced forms
            (1, 2, 2, 4, False, True, False, True, True),
            (6, 8, 3, 4, False, True, False, True, True),
            (-2, 4, -1, 2, False, True, False, True, True),
            # Negative fractions
            (-3, 4, -1, 2, True, True, False, False, False),
            (-1, 2, -3, 4, False, False, True, True, False),
            # Mixed signs
            (-1, 2, 1, 1000, True, True, False, False, False),
            (1, 1000, -1, 2, False, False, True, True, False),
            # Zero
            (0, 1, 0, 5, False, True, False, True, True),
            (0, 1, 1, 100, True, True, False, False, False),
            (-1, 100, 0, 1, True, True, False, False, False),
        ],
    )
    def test_order_comparison_exhaustive_matrix(
        self,
        p1: int,
        q1: int,
        p2: int,
        q2: int,
        expected_lt: bool,
        expected_le: bool,
        expected_gt: bool,
        expected_ge: bool,
        expected_eq: bool,
    ) -> None:
        """Cross-multiplication preserves exact trichotomy and total ordering."""
        r1 = ExactRational(p1, q1)
        r2 = ExactRational(p2, q2)

        assert (r1 < r2) is expected_lt
        assert (r1 <= r2) is expected_le
        assert (r1 > r2) is expected_gt
        assert (r1 >= r2) is expected_ge
        assert (r1 == r2) is expected_eq

    def test_abs_behavior_and_canonicalization(self) -> None:
        """Verify abs() returns irreducible canonical representation with positive numerator."""
        assert ExactRational(-4, 8).abs() == ExactRational(1, 2)
        assert ExactRational(4, -8).abs() == ExactRational(1, 2)
        assert ExactRational(-4, -8).abs() == ExactRational(1, 2)
        assert ExactRational(0, 5).abs() == ExactRational(0, 1)
        assert ExactRational(-7, 3).abs().numerator == 7
        assert ExactRational(-7, 3).abs().denominator == 3

    def test_type_confusion_rejection_in_comparisons(self) -> None:
        """Order comparisons with foreign types must return NotImplemented / raise TypeError."""
        r = ExactRational(1, 2)

        for foreign in [0.5, 1, "1/2", None, [1, 2]]:
            with pytest.raises(TypeError):
                _ = r < foreign
            with pytest.raises(TypeError):
                _ = r <= foreign
            with pytest.raises(TypeError):
                _ = r > foreign
            with pytest.raises(TypeError):
                _ = r >= foreign

        # Subclass comparison rejection
        class SubExactRational(ExactRational):
            pass

        sub = SubExactRational(1, 2)
        with pytest.raises(TypeError):
            _ = r < sub
        assert (r == sub) is False


# ==============================================================================
# Landau Class 2: Negative Controls & Type Boundary Defenses
# ==============================================================================

class TestNegativeControlsAndStrictTypeGuards:
    """Class 2: Probes strict rejection of float representations, bools, Decimals, and malformed strings."""

    def test_foreign_numeric_type_rejection(self) -> None:
        """Strictly reject float, Decimal, and bool in ExactRational construction."""
        # Standard floats
        with pytest.raises(FloatForbiddenError):
            ExactRational(1.0, 2)  # type: ignore[arg-type]
        with pytest.raises(FloatForbiddenError):
            ExactRational(1, 2.0)  # type: ignore[arg-type]

        # Decimal
        with pytest.raises(FloatForbiddenError):
            ExactRational(decimal.Decimal("1.5"), 1)  # type: ignore[arg-type]

        # Boolean injection (isinstance(True, int) is True, but type(True) is bool)
        with pytest.raises(FloatForbiddenError):
            ExactRational(True, 1)  # type: ignore[arg-type]
        with pytest.raises(FloatForbiddenError):
            ExactRational(1, False)  # type: ignore[arg-type]

    def test_from_str_adversarial_rejections(self) -> None:
        """Reject unparseable, malformed, or float rational strings."""
        invalid_strings = [
            "1.5",
            "1e-5",
            "NaN",
            "Infinity",
            "-inf",
            "1/2/3",
            "1/0",
            "5/ 0",
            "",
            "   ",
            "foo/bar",
        ]
        for s in invalid_strings:
            with pytest.raises((FloatForbiddenError, ZeroDivisionError, ValueError)):
                ExactRational.from_str(s)

    def test_cochain_complex_chain_law_violation_defense(self) -> None:
        """Complex where d1 * d0 != 0 is rejected by CochainComplex.__post_init__."""
        # d0: 2x2 identity, d1: 1x2 [1, 1]
        # d1 * d0 = [1, 1] != [0, 0]
        d0 = (
            (ExactRational(1, 1), ExactRational(0, 1)),
            (ExactRational(0, 1), ExactRational(1, 1)),
        )
        d1 = (
            (ExactRational(1, 1), ExactRational(1, 1)),
        )
        with pytest.raises(ValueError, match="Cochain chain law d1\\*d0=0 violated"):
            CochainComplex(
                c0_dim=2,
                c1_dim=2,
                c2_dim=1,
                d0=d0,
                d1=d1,
            )

    def test_witness_request_degree_k_validation(self) -> None:
        """WitnessVerificationRequest rejects float and invalid degree_k types."""
        # Float injection
        with pytest.raises(FloatForbiddenError):
            WitnessVerificationRequest(
                boundary_cochains={"0": ExactRational(1, 1)},
                carrier_hash="c_hash",
                degree_k=1.5,  # type: ignore[arg-type]
            )

        # String or sequence injection into request degree_k
        with pytest.raises(TypeError):
            WitnessVerificationRequest(
                boundary_cochains={"0": ExactRational(1, 1)},
                carrier_hash="c_hash",
                degree_k="1/2",  # type: ignore[arg-type]
            )


# ==============================================================================
# Landau Class 3: Pinned Residual Digests & Canonical Replay
# ==============================================================================

class TestPinnedResidualDigestsAndReplay:
    """Class 3: Cryptographic digest stability across valid, non-cycle, and norm-breached witnesses."""

    def test_pinned_complex_witness_digest(self) -> None:
        """Complex witness verification generates deterministic, canonical SHA-256 digest."""
        complex_obj = CochainComplex(
            c0_dim=2,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        # x = [1/3, 1/3] -> d0 * x = 0. ||x||_1 = 2/3 <= 1.
        req = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(1, 3), "1": ExactRational(1, 3)},
            carrier_hash="pinned_complex_carrier_01",
            complex=complex_obj,
            degree_k=1,
        )
        adapter = RustWitnessAdapter()
        res = adapter.verify_witness(req)
        assert res.is_ok
        val = res.unwrap()
        assert val.is_valid is True

        expected_payload = (
            "pinned_complex_carrier_01:complex=2,1,1:0=1/3;1=1/3:k=1/1:valid=true"
        )
        expected_digest = hashlib.sha256(expected_payload.encode("utf-8")).hexdigest()
        assert val.residual_digest == expected_digest

    def test_pinned_non_cycle_digest(self) -> None:
        """Non-cycle candidate produces valid=false digest."""
        complex_obj = CochainComplex(
            c0_dim=2,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        # x = [1/3, -1/3] -> d0 * x = 2/3 != 0.
        req = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(1, 3), "1": ExactRational(-1, 3)},
            carrier_hash="pinned_non_cycle_carrier_01",
            complex=complex_obj,
            degree_k=1,
        )
        adapter = RustWitnessAdapter()
        res = adapter.verify_witness(req)
        assert res.is_ok
        val = res.unwrap()
        assert val.is_valid is False
        assert val.details["is_cycle"] is False

        expected_payload = (
            "pinned_non_cycle_carrier_01:complex=2,1,1:0=1/3;1=-1/3:k=1/1:valid=false"
        )
        expected_digest = hashlib.sha256(expected_payload.encode("utf-8")).hexdigest()
        assert val.residual_digest == expected_digest


# ==============================================================================
# Landau Class 4: Golden Cross-Parity & Boundary Breaches
# ==============================================================================

class TestGoldenCrossParityAndBoundaryBreaches:
    """Class 4: Golden vector probes covering cycle breaches, norm breaches, and dimension mismatches."""

    def test_cycle_condition_breach_detection(self) -> None:
        """Vectors failing d0 * x = 0 are rejected across diverse dimensions."""
        # c0_dim = 3, c1_dim = 2, c2_dim = 1
        # d0:
        # [ [1, -1,  0],
        #   [0,  1, -1] ]
        # d1:
        # [ [1,  1,  0] ] -> d1*d0 = [1, 0, -1] != 0. Must use valid d1:
        # d1 = [ [1, 1] ] -> d1*d0 = [1, 0, -1] != 0.
        # Valid complex:
        # d0: [ [1, -1, 0], [0, 1, -1] ]
        # d1: [ [0, 0] ] (1x2)
        complex_obj = CochainComplex(
            c0_dim=3,
            c1_dim=2,
            c2_dim=1,
            d0=(
                (ExactRational(1, 1), ExactRational(-1, 1), ExactRational(0, 1)),
                (ExactRational(0, 1), ExactRational(1, 1), ExactRational(-1, 1)),
            ),
            d1=((ExactRational(0, 1), ExactRational(0, 1)),),
        )

        # Non-cycle: x = [1/2, 1/4, 1/4] -> d0 * x = [1/4, 0] != [0, 0]
        req = WitnessVerificationRequest(
            boundary_cochains={
                "0": ExactRational(1, 2),
                "1": ExactRational(1, 4),
                "2": ExactRational(1, 4),
            },
            carrier_hash="c_breach_cycle",
            complex=complex_obj,
            degree_k=2,
        )
        adapter = RustWitnessAdapter()
        res = adapter.verify_witness(req)
        assert res.is_ok
        val = res.unwrap()
        assert val.is_valid is False
        assert val.details["is_cycle"] is False
        assert val.details["cycle_residual"] == ["1/4", "0/1"]

    def test_degree_k_norm_bound_rational_boundary(self) -> None:
        """Candidate vectors probed against fractional degree-k bounds."""
        complex_obj = CochainComplex(
            c0_dim=2,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        # x = [3/4, 3/4] -> d0 * x = 0. ||x||_1 = 6/4 = 3/2.
        # Test 1: k = 3/2 -> valid (norm == k)
        req_exact = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(3, 4), "1": ExactRational(3, 4)},
            carrier_hash="c_norm_exact",
            complex=complex_obj,
            degree_k=ExactRational(3, 2),
        )
        adapter = RustWitnessAdapter()
        res_exact = adapter.verify_witness(req_exact)
        assert res_exact.is_ok
        assert res_exact.unwrap().is_valid is True
        assert res_exact.unwrap().details["norm_valid"] is True

        # Test 2: k = 5/4 -> invalid (3/2 > 5/4)
        req_breached = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(3, 4), "1": ExactRational(3, 4)},
            carrier_hash="c_norm_breached",
            complex=complex_obj,
            degree_k=ExactRational(5, 4),
        )
        res_breached = adapter.verify_witness(req_breached)
        assert res_breached.is_ok
        assert res_breached.unwrap().is_valid is False
        assert res_breached.unwrap().details["norm_valid"] is False

    def test_dimension_mismatch_adversarial_probes(self) -> None:
        """Candidate vectors with missing or surplus entries fail cleanly."""
        complex_obj = CochainComplex(
            c0_dim=2,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        adapter = RustWitnessAdapter()

        # Case A: Missing entry (len 1 instead of 2)
        req_fewer = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(1, 2)},
            carrier_hash="c_fewer",
            complex=complex_obj,
        )
        res_fewer = adapter.verify_witness(req_fewer)
        assert res_fewer.is_ok
        assert res_fewer.unwrap().is_valid is False
        assert res_fewer.unwrap().details["dimension_mismatch"] is True
        assert res_fewer.unwrap().details["expected_c0_dim"] == 2
        assert res_fewer.unwrap().details["actual_dim"] == 1

        # Case B: Surplus entry (len 3 instead of 2)
        req_more = WitnessVerificationRequest(
            boundary_cochains={
                "0": ExactRational(1, 2),
                "1": ExactRational(1, 2),
                "2": ExactRational(1, 2),
            },
            carrier_hash="c_more",
            complex=complex_obj,
        )
        res_more = adapter.verify_witness(req_more)
        assert res_more.is_ok
        assert res_more.unwrap().is_valid is False
        assert res_more.unwrap().details["dimension_mismatch"] is True
        assert res_more.unwrap().details["expected_c0_dim"] == 2
        assert res_more.unwrap().details["actual_dim"] == 3


# ==============================================================================
# Landau Class 5: PyO3 Exception Translation & Non-Masking Verification
# ==============================================================================

class TestPyO3ExceptionNonMaskingHarness:
    """Class 5: Demonstrates that native crashes/exceptions in PyO3 return Err(Refusal) and are NEVER masked."""

    @pytest.mark.parametrize(
        "injected_exception",
        [
            RuntimeError("Simulated SIGSEGV or native panic"),
            ValueError("Malformed BigRational serialization"),
            TypeError("Incompatible PyObject buffer protocol"),
            ZeroDivisionError("Native zero division error"),
            MemoryError("Out of native heap memory"),
        ],
    )
    def test_flux_native_execution_crash_returns_typed_refusal(
        self,
        injected_exception: Exception,
        monkeypatch: pytest.MonkeyPatch,
    ) -> None:
        """Any native PyO3 exception in 1D flux verification converts to NATIVE_EXECUTION_FAILED."""
        adapter = RustWitnessAdapter()

        class MockCrashingNativeModule:
            def verify_exact_rational_witness_py(self, *args: Any, **kwargs: Any) -> Any:
                raise injected_exception

        monkeypatch.setattr(adapter, "_native_module", MockCrashingNativeModule())
        assert adapter.is_pyo3_accelerated is True

        req = WitnessVerificationRequest(
            boundary_cochains={"e1": ExactRational(1, 1)},
            carrier_hash="c_crash_test",
        )
        res = adapter.verify_witness(req)
        assert res.is_err
        refusal = res.unwrap_err()
        assert refusal.code == "NATIVE_EXECUTION_FAILED"
        assert str(injected_exception) in refusal.message
        assert refusal.locus == "witness_adapter._verify_flux_witness"

    @pytest.mark.parametrize(
        "injected_exception",
        [
            RuntimeError("Simulated Rust panic in matrix multiplication"),
            ValueError("Native rational parsing failure"),
            TypeError("Invalid dimension vector shape"),
        ],
    )
    def test_complex_native_execution_crash_returns_typed_refusal(
        self,
        injected_exception: Exception,
        monkeypatch: pytest.MonkeyPatch,
    ) -> None:
        """Any native PyO3 exception in complex verification converts to NATIVE_EXECUTION_FAILED."""
        adapter = RustWitnessAdapter()

        class MockCrashingNativeModule:
            def verify_exact_rational_complex_py(self, *args: Any, **kwargs: Any) -> Any:
                raise injected_exception

        monkeypatch.setattr(adapter, "_native_module", MockCrashingNativeModule())
        assert adapter.is_pyo3_accelerated is True

        complex_obj = CochainComplex(
            c0_dim=1,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(0, 1),),),
            d1=((ExactRational(0, 1),),),
        )
        req = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(1, 1)},
            carrier_hash="c_complex_crash_test",
            complex=complex_obj,
        )
        res = adapter.verify_witness(req)
        assert res.is_err
        refusal = res.unwrap_err()
        assert refusal.code == "NATIVE_EXECUTION_FAILED"
        assert str(injected_exception) in refusal.message
        assert refusal.locus == "witness_adapter._verify_complex_witness"

    def test_native_authority_elevation_attempt_blocked(
        self,
        monkeypatch: pytest.MonkeyPatch,
    ) -> None:
        """If native module declares authority_effect != 'None', adapter blocks it with refusal."""
        adapter = RustWitnessAdapter()

        class MockElevatedNativeModule:
            def verify_exact_rational_witness_py(self, *args: Any, **kwargs: Any) -> Any:
                return {
                    "is_valid": True,
                    "residual_digest": "0" * 64,
                    "details": {},
                    "authority_effect": "StateMutationPermitted",
                }

        monkeypatch.setattr(adapter, "_native_module", MockElevatedNativeModule())
        assert adapter.is_pyo3_accelerated is True

        req = WitnessVerificationRequest(
            boundary_cochains={"e1": ExactRational(1, 1)},
            carrier_hash="c_elevated_test",
        )
        res = adapter.verify_witness(req)
        assert res.is_err
        refusal = res.unwrap_err()
        assert refusal.code == "AUTHORITY_CEILING_VIOLATED"
        assert "declared authority effect other than None" in refusal.message
