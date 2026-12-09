"""Landau Classes 1-5 Scoped Tests for Feature F4.1: Rust FFI Seams & Exact Rational Witness.

Clean Architecture Layer: Operations Scoped Tests.
AuthorityEffect: None.
Governance: Lev Landau Theoretical Minimum (Classes 1-5).
"""

from __future__ import annotations

import hashlib
import math
from dataclasses import replace
import pytest
from typing import Any, Mapping

from anomalon.omega_engine.os.adapters.rust_host.ffi import (
    verify_exact_rational_witness,
)
from anomalon.omega_engine.operations.domain.ports.witness_port import (
    CochainComplex,
    ExactRational,
    FloatForbiddenError,
    IWitnessVerificationPort,
    RationalError,
    WitnessVerificationError,
    WitnessVerificationRequest,
    WitnessVerificationResult,
)
from anomalon.omega_engine.operations.infrastructure.rust_host.witness_adapter import (
    RustWitnessAdapter,
)


# ==============================================================================
# Landau Class 1: Invariant & Conservation Laws
# ==============================================================================

class TestClass1InvariantAndConservationLaws:
    """Class 1: Field properties, GCD reduction, chain laws, and exact-type VO equality."""

    def test_exact_rational_algebraic_invariants(self) -> None:
        """Verify field properties and canonical reduction of ExactRational."""
        # 1. Canonical reduction via GCD
        r1 = ExactRational(6, 8)
        assert r1.numerator == 3
        assert r1.denominator == 4
        assert r1.to_string() == "3/4"

        # 2. Sign normalization (negative denominator becomes positive)
        r2 = ExactRational(3, -6)
        assert r2.numerator == -1
        assert r2.denominator == 2
        assert r2.to_string() == "-1/2"

        r3 = ExactRational(-4, -8)
        assert r3.numerator == 1
        assert r3.denominator == 2
        assert r3.to_string() == "1/2"

        # 3. Commutativity of addition: a + b == b + a
        a = ExactRational(1, 3)
        b = ExactRational(1, 6)
        assert a + b == b + a
        assert (a + b).to_string() == "1/2"

        # 4. Associativity of addition: (a + b) + c == a + (b + c)
        c = ExactRational(5, 12)
        assert (a + b) + c == a + (b + c)

        # 5. Distributivity: a * (b + c) == a * b + a * c
        assert a * (b + c) == (a * b) + (a * c)

        # 6. Additive inverse: a + (-a) == 0
        assert (a + (-a)).is_zero
        assert (a - a).is_zero

    def test_cochain_complex_chain_law_invariant(self) -> None:
        """Verify that CochainComplex enforces the chain law d1 * d0 = 0."""
        # Valid complex: c0_dim=1, c1_dim=2, c2_dim=1
        # d0: [ [1], [1] ]  (2x1 matrix)
        # d1: [ [1, -1] ]   (1x2 matrix)
        # d1 * d0 = [ [ 1*1 + (-1)*1 ] ] = [ [0] ] = 0
        d0 = (
            (ExactRational(1, 1),),
            (ExactRational(1, 1),),
        )
        d1 = (
            (ExactRational(1, 1), ExactRational(-1, 1)),
        )
        complex_ok = CochainComplex(
            c0_dim=1,
            c1_dim=2,
            c2_dim=1,
            d0=d0,
            d1=d1,
        )
        assert complex_ok.c0_dim == 1
        assert complex_ok.c1_dim == 2
        assert complex_ok.c2_dim == 1

    def test_value_object_exact_type_equality(self) -> None:
        """Value objects must strictly reject cross-class and subclass comparisons."""
        class SubExactRational(ExactRational):
            pass

        base_rat = ExactRational(1, 2)
        sub_rat = SubExactRational(1, 2)

        assert (base_rat == sub_rat) is False
        assert (sub_rat == base_rat) is False
        assert (base_rat == "1/2") is False
        assert (base_rat == 0.5) is False
        assert (base_rat == None) is False  # noqa: E711
        assert len({base_rat, sub_rat}) == 2

        class SubRequest(WitnessVerificationRequest):
            pass

        req = WitnessVerificationRequest(
            boundary_cochains={"e1": ExactRational(1, 1)},
            carrier_hash="c_hash_01",
            authority_effect="None",
        )
        sub_req = SubRequest(
            boundary_cochains={"e1": ExactRational(1, 1)},
            carrier_hash="c_hash_01",
            authority_effect="None",
        )
        assert (req == sub_req) is False
        assert (sub_req == req) is False
        assert (req == {}) is False

        class SubResult(WitnessVerificationResult):
            pass

        res = WitnessVerificationResult(
            is_valid=True,
            residual_digest="abc123",
            details={},
            authority_effect="None",
        )
        sub_res = SubResult(
            is_valid=True,
            residual_digest="abc123",
            details={},
            authority_effect="None",
        )
        assert (res == sub_res) is False
        assert (sub_res == res) is False

    def test_authority_effect_none_invariant(self) -> None:
        """Witness requests and results must declare authority_effect == 'None'."""
        req = WitnessVerificationRequest(
            boundary_cochains={"e1": ExactRational(1, 1)},
            carrier_hash="hash_01",
        )
        assert req.authority_effect == "None"

        res = WitnessVerificationResult(
            is_valid=True,
            residual_digest="digest_01",
            details={"engine": "test"},
        )
        assert res.authority_effect == "None"


# ==============================================================================
# Landau Class 2: Negative Control Matrix & Refusals
# ==============================================================================

class TestClass2NegativeControlMatrix:
    """Class 2: Float rejection, zero denominators, broken chain laws, and authority ceiling."""

    def test_float_and_zero_denom_rejections(self) -> None:
        """Float literals and zero denominators must be deterministically rejected."""
        # 1. Float numerator/denominator in ExactRational
        with pytest.raises(FloatForbiddenError):
            ExactRational(1.5, 1)  # type: ignore[arg-type]

        with pytest.raises(FloatForbiddenError):
            ExactRational(1, 2.0)  # type: ignore[arg-type]

        # 2. Float string parsing
        with pytest.raises(FloatForbiddenError):
            ExactRational.from_str("1.5")

        with pytest.raises(FloatForbiddenError):
            ExactRational.from_str("3.14/2")

        # 3. Zero denominator
        with pytest.raises(ZeroDivisionError):
            ExactRational(1, 0)

        with pytest.raises(ZeroDivisionError):
            ExactRational.from_str("5/0")

    def test_cochain_complex_chain_law_violation_rejected(self) -> None:
        """A cochain complex where d1 * d0 != 0 must be rejected."""
        # Violating complex: d1 * d0 = [ [ 1*1 + 1*1 ] ] = [ [2] ] != 0
        d0 = (
            (ExactRational(1, 1),),
            (ExactRational(1, 1),),
        )
        d1 = (
            (ExactRational(1, 1), ExactRational(1, 1)),
        )
        with pytest.raises(ValueError, match="Cochain chain law d1\\*d0=0 violated"):
            CochainComplex(
                c0_dim=1,
                c1_dim=2,
                c2_dim=1,
                d0=d0,
                d1=d1,
            )

    def test_float_rejected_at_adapter_boundary(self) -> None:
        """Passing float across verify_exact_rational_witness returns typed refusal."""
        is_valid, digest, details = verify_exact_rational_witness(
            boundary_cochains={"edge_1": 1.5},  # type: ignore[dict-item]
            carrier_hash="carrier_01",
        )
        assert is_valid is False
        assert details.get("refusal_code") == "FLOAT_FORBIDDEN"
        assert "Float forbidden" in details.get("error", "")

    def test_unbalanced_cochains_report_invalid_witness(self) -> None:
        """Unbalanced cochain flux reports is_valid=False with non-zero total flux."""
        is_valid, digest, details = verify_exact_rational_witness(
            boundary_cochains={"e1": "1/3", "e2": "1/3"},
            carrier_hash="carrier_unbalanced",
        )
        assert is_valid is False
        assert details["is_closed"] is False
        assert details["total_flux"] == "2/3"
        assert len(digest) == 64

    def test_authority_elevation_attempt_rejected(self) -> None:
        """Any attempt to specify authority_effect != 'None' must be rejected."""
        with pytest.raises(ValueError, match="authority_effect must strictly be 'None'"):
            WitnessVerificationRequest(
                boundary_cochains={"e1": ExactRational(1, 1)},
                carrier_hash="carrier_01",
                authority_effect="ElevatedExecution",
            )


# ==============================================================================
# Landau Class 3: Pinned Digest & Replay
# ==============================================================================

class TestClass3PinnedDigestAndReplay:
    """Class 3: Cryptographic reproducibility and canonical hash bindings."""

    def test_pinned_sha256_residual_digest(self) -> None:
        """Deterministic pinned SHA-256 digest for canonical inputs."""
        cochains = {"e1": "1/2", "e2": "-1/2"}
        carrier_hash = "carrier_alpha_01"

        is_valid, digest, details = verify_exact_rational_witness(
            boundary_cochains=cochains,
            carrier_hash=carrier_hash,
        )
        assert is_valid is True
        assert details["is_closed"] is True
        assert details["total_flux"] == "0/1"

        # Independently calculate expected SHA-256:
        # payload = "carrier_alpha_01:e1=1/2;e2=-1/2"
        expected_payload = "carrier_alpha_01:e1=1/2;e2=-1/2"
        expected_sha = hashlib.sha256(expected_payload.encode("utf-8")).hexdigest()
        assert digest == expected_sha

    def test_canonical_reduction_affects_digest_deterministically(self) -> None:
        """Equivalent unreduced fractions reduce canonically and produce identical digests."""
        is_valid_a, digest_a, _ = verify_exact_rational_witness(
            boundary_cochains={"e1": "2/4", "e2": "-4/8"},
            carrier_hash="carrier_reduce",
        )
        is_valid_b, digest_b, _ = verify_exact_rational_witness(
            boundary_cochains={"e1": "1/2", "e2": "-1/2"},
            carrier_hash="carrier_reduce",
        )
        assert is_valid_a is True
        assert is_valid_b is True
        assert digest_a == digest_b


# ==============================================================================
# Landau Class 4: Golden Cross-Parity Vectors
# ==============================================================================

class TestClass4GoldenCrossParityVectors:
    """Class 4: Golden parity between Python reference solver and Rust FFI seam."""

    @pytest.mark.parametrize(
        "vectors, carrier_hash, expected_closed, expected_flux",
        [
            ({"a": "1/1", "b": "-1/1"}, "c1", True, "0/1"),
            ({"a": "1/3", "b": "2/3", "c": "-1/1"}, "c2", True, "0/1"),
            ({"x": "5/7", "y": "2/7"}, "c3", False, "1/1"),
            ({"p": "-3/5", "q": "-2/5", "r": "1/1"}, "c4", True, "0/1"),
            ({"e1": "7/11", "e2": "-3/11", "e3": "-4/11"}, "c5", True, "0/1"),
            ({"e1": "100/1", "e2": "-99/1"}, "c6", False, "1/1"),
        ],
    )
    def test_python_reference_and_rust_ffi_parity(
        self,
        vectors: dict[str, str],
        carrier_hash: str,
        expected_closed: bool,
        expected_flux: str,
    ) -> None:
        """Assert identical decisions and digests across Python reference and FFI seam."""
        adapter_ref = RustWitnessAdapter(force_fallback=True)

        parsed = {k: ExactRational.from_str(v) for k, v in vectors.items()}
        req = WitnessVerificationRequest(
            boundary_cochains=parsed,
            carrier_hash=carrier_hash,
            authority_effect="None",
        )
        ref_res = adapter_ref.verify_witness(req)
        assert ref_res.is_ok
        ref_val = ref_res.unwrap()

        # Public FFI entrypoint
        ffi_valid, ffi_digest, ffi_details = verify_exact_rational_witness(
            boundary_cochains=vectors,
            carrier_hash=carrier_hash,
        )

        assert ffi_valid == expected_closed
        assert ref_val.is_valid == expected_closed
        assert ffi_details["total_flux"] == expected_flux
        assert ref_val.details["total_flux"] == expected_flux

        # Bit-for-bit digest equivalence
        assert ffi_digest == ref_val.residual_digest


# ==============================================================================
# Landau Class 5: Production Mutation Targets
# ==============================================================================

class TestClass5ProductionMutationTargets:
    """Class 5: Production mutation targets proving tests discriminate regressions."""

    def test_mutation_float_rejection_target(self) -> None:
        """Mutant: If ExactRational.__post_init__ admits float, test fails RED."""
        with pytest.raises(FloatForbiddenError):
            ExactRational(1.0, 1)  # type: ignore[arg-type]

    def test_mutation_zero_division_target(self) -> None:
        """Mutant: If zero denominator check is deleted, test fails RED."""
        with pytest.raises(ZeroDivisionError):
            ExactRational(1, 0)

    def test_mutation_authority_effect_target(self) -> None:
        """Mutant: If authority_effect accepts non-None values, test fails RED."""
        with pytest.raises(ValueError, match="authority_effect must strictly be 'None'"):
            WitnessVerificationRequest(
                boundary_cochains={"e1": ExactRational(1, 1)},
                carrier_hash="c_hash",
                authority_effect="ExecutionAuthorized",
            )


# ==============================================================================
# Landau Class 1-5: Complex Rational Witness & Exception Seam Hardening
# ==============================================================================

class TestComplexWitnessAndExceptionHardening:
    """Rigorous verification of request.complex, degree-k bounds, and PyO3 exception handling."""

    def test_exact_rational_order_comparisons_and_abs(self) -> None:
        """Class 1: Order comparisons and absolute value on ExactRational."""
        a = ExactRational(1, 2)
        b = ExactRational(3, 4)
        c = ExactRational(-1, 2)

        assert a < b
        assert a <= b
        assert a <= ExactRational(2, 4)
        assert b > a
        assert b >= a
        assert b >= ExactRational(3, 4)
        assert c < a
        assert c.abs() == a
        assert ExactRational(0, 1).abs() == ExactRational(0, 1)

    def test_complex_cycle_and_norm_verification(self) -> None:
        """Class 1: Complex verification with d0*x = 0 and ||x||_1 <= k."""
        # Complex: C0=2, C1=1, C2=1
        # d0: [ [1, -1] ]  (1x2 matrix)
        # d1: [ [0] ]       (1x1 matrix: d1*d0 = [0, 0] = 0)
        complex_obj = CochainComplex(
            c0_dim=2,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        # Candidate vector: x = [1/2, 1/2]^T -> d0 * x = 1/2 - 1/2 = 0. ||x||_1 = 1 <= 1.
        req = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(1, 2), "1": ExactRational(1, 2)},
            carrier_hash="carrier_complex_01",
            complex=complex_obj,
            degree_k=1,
        )
        adapter = RustWitnessAdapter()
        res = adapter.verify_witness(req)
        assert res.is_ok
        val = res.unwrap()
        assert val.is_valid is True
        assert val.details["is_complex_valid"] is True
        assert val.details["is_cycle"] is True
        assert val.details["norm_valid"] is True
        assert val.details["l1_norm"] == "1/1"

    def test_complex_non_cycle_candidate_rejected(self) -> None:
        """Class 2: Candidate vector where d0 * x != 0 is rejected."""
        complex_obj = CochainComplex(
            c0_dim=2,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        # x = [1/2, -1/2]^T -> d0 * x = 1/2 - (-1/2) = 1 != 0
        req = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(1, 2), "1": ExactRational(-1, 2)},
            carrier_hash="carrier_non_cycle",
            complex=complex_obj,
            degree_k=1,
        )
        adapter = RustWitnessAdapter()
        res = adapter.verify_witness(req)
        assert res.is_ok
        val = res.unwrap()
        assert val.is_valid is False
        assert val.details["is_cycle"] is False

    def test_complex_norm_bound_breached_rejected(self) -> None:
        """Class 4: Candidate vector where ||x||_1 > k is rejected."""
        complex_obj = CochainComplex(
            c0_dim=2,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        # x = [3/4, 3/4]^T -> d0 * x = 0. ||x||_1 = 6/4 = 3/2 > 1
        req = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(3, 4), "1": ExactRational(3, 4)},
            carrier_hash="carrier_norm_breach",
            complex=complex_obj,
            degree_k=1,
        )
        adapter = RustWitnessAdapter()
        res = adapter.verify_witness(req)
        assert res.is_ok
        val = res.unwrap()
        assert val.is_valid is False
        assert val.details["is_cycle"] is True
        assert val.details["norm_valid"] is False

    def test_complex_dimension_mismatch_rejected(self) -> None:
        """Class 2: Candidate vector with dimension mismatch is rejected."""
        complex_obj = CochainComplex(
            c0_dim=3,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1), ExactRational(0, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        # Only 2 cochains provided for c0_dim = 3
        req = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(1, 2), "1": ExactRational(1, 2)},
            carrier_hash="carrier_dim_mismatch",
            complex=complex_obj,
            degree_k=1,
        )
        adapter = RustWitnessAdapter()
        res = adapter.verify_witness(req)
        assert res.is_ok
        val = res.unwrap()
        assert val.is_valid is False
        assert val.details["dimension_mismatch"] is True

    def test_complex_ambiguous_basis_keys_are_typed_refusal(self) -> None:
        """Class 2: Matrix columns cannot be inferred from arbitrary key ordering."""
        complex_obj = CochainComplex(
            c0_dim=2,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(1, 1), ExactRational(-1, 1)),),
            d1=((ExactRational(0, 1),),),
        )
        request = WitnessVerificationRequest(
            boundary_cochains={
                "left": ExactRational(1, 2),
                "right": ExactRational(1, 2),
            },
            carrier_hash="carrier_ambiguous_basis",
            complex=complex_obj,
            degree_k=1,
        )

        result = RustWitnessAdapter(force_fallback=True).verify_witness(request)
        assert result.is_err
        assert result.unwrap_err().code == "AMBIGUOUS_C0_BASIS"

    def test_degree_k_rejects_bool_alias(self) -> None:
        """Class 2: bool is not admitted through Python's int subtype relation."""
        with pytest.raises(TypeError, match="degree_k must be int or ExactRational"):
            WitnessVerificationRequest(
                boundary_cochains={"0": ExactRational(0, 1)},
                carrier_hash="carrier_bool_degree",
                degree_k=True,
            )

    def test_missing_native_capability_reports_python_reference(
        self, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        """Class 3: Module presence alone cannot relabel fallback output as Rust."""
        adapter = RustWitnessAdapter(force_fallback=True)
        monkeypatch.setattr(adapter, "_force_fallback", False)
        monkeypatch.setattr(adapter, "_native_module", object())
        request = WitnessVerificationRequest(
            boundary_cochains={"e1": ExactRational(1, 1), "e2": ExactRational(-1, 1)},
            carrier_hash="carrier_missing_native_capability",
        )

        result = adapter.verify_witness(request)
        assert result.is_ok
        assert result.unwrap().details["engine"] == "python_reference"

    def test_native_execution_failure_not_masked(self, monkeypatch: pytest.MonkeyPatch) -> None:
        """Class 5: Native runtime errors return Err(Refusal) and are not silently swallowed."""
        adapter = RustWitnessAdapter()
        class FakeNativeModule:
            def verify_exact_rational_witness_py(self, *args: Any, **kwargs: Any) -> Any:
                raise RuntimeError("Injected PyO3 native execution crash")

        monkeypatch.setattr(adapter, "_native_module", FakeNativeModule())
        req = WitnessVerificationRequest(
            boundary_cochains={"e1": ExactRational(1, 1)},
            carrier_hash="test_carrier",
        )
        res = adapter.verify_witness(req)
        assert res.is_err
        refusal = res.unwrap_err()
        assert refusal.code == "NATIVE_EXECUTION_FAILED"
        assert "Injected PyO3 native execution crash" in refusal.message

    def test_native_complex_execution_failure_not_masked(self, monkeypatch: pytest.MonkeyPatch) -> None:
        """Class 5: Native runtime errors in complex verification return Err(Refusal) and are not silently swallowed."""
        adapter = RustWitnessAdapter()
        class FakeNativeModule:
            def verify_exact_rational_complex_py(self, *args: Any, **kwargs: Any) -> Any:
                raise RuntimeError("Injected PyO3 complex native execution crash")

        monkeypatch.setattr(adapter, "_native_module", FakeNativeModule())
        complex_obj = CochainComplex(
            c0_dim=1,
            c1_dim=1,
            c2_dim=1,
            d0=((ExactRational(0, 1),),),
            d1=((ExactRational(0, 1),),),
        )
        req = WitnessVerificationRequest(
            boundary_cochains={"0": ExactRational(1, 1)},
            carrier_hash="test_carrier",
            complex=complex_obj,
        )
        res = adapter.verify_witness(req)
        assert res.is_err
        refusal = res.unwrap_err()
        assert refusal.code == "NATIVE_EXECUTION_FAILED"
        assert "Injected PyO3 complex native execution crash" in refusal.message
