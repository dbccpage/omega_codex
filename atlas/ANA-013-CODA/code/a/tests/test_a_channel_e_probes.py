# -*- coding: utf-8 -*-
"""Channel E adversarial probes for CODA-A certificate verification boundaries.

AuthorityEffect: None.

Tests both the input construction path AND the independent verify() re-verification
path for float rejection. The critical regression is the Float(2**60, 15) forgery
that exploits precision loss at the verification boundary.

Test matrix:
  E04 (Input Refusal):
    PA01-PA05: Scalar float/bool rejection across both code modules
    PA06-PA07: Matrix-level float rejection including P1 forgery vector
    PA08: Large exact integer acceptance (positive control)

  E05 (Verification Boundary Tamper):
    MUTANT_EXACTNESS_FLOAT_FORGERY: Float-bearing ExactnessCertificate
    MUTANT_DISTANCE_FLOAT_FORGERY: Float-bearing QuotientDistanceCertificate
    MUTANT_GATE_DIRECT_FLOAT_INJECTION: Direct _assert_exact_certificate_fields test
    MUTANT_POST_CONSTRUCTION_FLOAT_MUTATION: Post-construction field mutation
"""

from __future__ import annotations

from dataclasses import FrozenInstanceError

import pytest
from cochain_presentation import (
    ExactnessCertificate,
    QuotientDistanceCertificate,
    _as_exact_rational,
    _assert_exact_certificate_fields,
    exact_matrix_from_matrix,
)
from coda_a_core import _validate_exact_rational
from sympy import Float, Matrix, Rational


# ---------------------------------------------------------------------------
# E04: Input Path Adversarial Refusal Probes
# ---------------------------------------------------------------------------


class TestE04InputPathRefusals:
    """Adversarial refusal probes against the input construction path."""

    def test_pa01_ieee_float_cochain(self) -> None:
        """IEEE 754 float must be refused by _as_exact_rational."""
        with pytest.raises(TypeError, match="rejects float"):
            _as_exact_rational(0.5)

    def test_pa02_sympy_float_cochain(self) -> None:
        """SymPy Float must be refused by _as_exact_rational."""
        with pytest.raises(TypeError, match="rejects.*Float"):
            _as_exact_rational(Float(1, 15))

    def test_pa03_bool_cochain(self) -> None:
        """Boolean must be refused by _as_exact_rational."""
        with pytest.raises(TypeError, match="rejects bool"):
            _as_exact_rational(True)

    def test_pa04_ieee_float_core(self) -> None:
        """IEEE 754 float must be refused by coda_a_core._validate_exact_rational."""
        with pytest.raises(TypeError, match="got float"):
            _validate_exact_rational(0.5, "x")

    def test_pa05_bool_core(self) -> None:
        """Boolean must be refused by coda_a_core._validate_exact_rational."""
        with pytest.raises(TypeError, match="got bool"):
            _validate_exact_rational(True, "x")

    def test_pa06_float_matrix(self) -> None:
        """Matrix with IEEE float entries must be refused by exact_matrix_from_matrix."""
        m = Matrix([[0.5, 1], [2, 3]])
        with pytest.raises(TypeError, match="rejects.*Float"):
            exact_matrix_from_matrix(m)

    def test_pa07_sympy_float_matrix_p1_vector(self) -> None:
        """Matrix with SymPy Float entries must be refused — this is the P1 forgery vector."""
        m = Matrix([[Float(2**60, 15)], [Float(2**60 + 1, 15)]])
        with pytest.raises(TypeError, match="rejects.*Float"):
            exact_matrix_from_matrix(m)

    def test_pa08_large_exact_int_accepted(self) -> None:
        """Large exact integer must be accepted (positive control)."""
        result = _as_exact_rational(2**60)
        assert result == Rational(2**60)


# ---------------------------------------------------------------------------
# E05: Verification Boundary Certificate Tamper Attacks
# ---------------------------------------------------------------------------


class TestE05VerificationBoundaryTamper:
    """Certificate tamper attacks targeting the independent verify() boundary.

    These tests exercise the DISTINCT trust boundary: even when Float values
    bypass construction (which they can when certificates are built manually),
    the verify() method must independently reject them via
    _assert_exact_certificate_fields.
    """

    def test_exactness_certificate_float_forgery(self) -> None:
        """Forged ExactnessCertificate with Float(2**60, 15) must return verify()=False.

        Attack: A=(1,1)^T, x=(2^60, 2^60+1)^T. Float rounding erases the +1,
        so Float(2^60,15)==Float(2^60+1,15), making A*w appear to equal x.
        The exact solver correctly identifies non-membership (distance=1).
        """
        A = Matrix([[1], [1]])
        x_forged = Matrix([[Float(2**60, 15)], [Float(2**60 + 1, 15)]])

        forged_cert = ExactnessCertificate(
            is_exact_coboundary=True,
            cochain=x_forged,
            repair_map=A,
            witness=Matrix([[Float(2**60, 15)]]),
            separating_left_kernel_vector=None,
            separating_pairing=None,
        )

        assert forged_cert.verify() is False, (
            "Float-bearing forged ExactnessCertificate must be rejected at verify() boundary"
        )

    def test_exactness_certificate_exact_non_member(self) -> None:
        """Exact non-member certificate must also return verify()=False (sanity check).

        With exact arithmetic, A*(2^60) = (2^60, 2^60) != (2^60, 2^60+1).
        """
        A = Matrix([[1], [1]])
        x_exact = Matrix([[Rational(2**60)], [Rational(2**60 + 1)]])

        honest_cert = ExactnessCertificate(
            is_exact_coboundary=True,
            cochain=x_exact,
            repair_map=A,
            witness=Matrix([[Rational(2**60)]]),
            separating_left_kernel_vector=None,
            separating_pairing=None,
        )

        assert honest_cert.verify() is False, (
            "Exact non-member claim must also fail verification (A*w != x)"
        )

    def test_distance_certificate_float_forgery(self) -> None:
        """Forged QuotientDistanceCertificate with Float distance must return verify()=False."""
        A = Matrix([[1], [1]])
        x_forged = Matrix([[Float(2**60, 15)], [Float(2**60 + 1, 15)]])

        forged_cert = QuotientDistanceCertificate(
            distance=Float(0, 15),
            repair_witness=Matrix([[Float(2**60, 15)]]),
            residual=Matrix([[Float(0, 15)], [Float(0, 15)]]),
            cochain=x_forged,
            dual_witness=Matrix([[Rational(1)], [Rational(-1)]]),
            dual_pairing=Float(0, 15),
            repair_map=A,
        )

        assert forged_cert.verify() is False, (
            "Float-bearing forged QuotientDistanceCertificate must be rejected at verify() boundary"
        )

    def test_gate_direct_float_injection(self) -> None:
        """Direct Float injection into _assert_exact_certificate_fields must raise TypeError."""
        with pytest.raises(TypeError):
            _assert_exact_certificate_fields(Float(2**60, 15))

    def test_gate_direct_float_matrix_injection(self) -> None:
        """Direct Float matrix injection into _assert_exact_certificate_fields must raise TypeError."""
        m = Matrix([[Float(2**60, 15)], [Float(2**60 + 1, 15)]])
        with pytest.raises(TypeError):
            _assert_exact_certificate_fields(m)

    def test_gate_accepts_exact_values(self) -> None:
        """_assert_exact_certificate_fields must accept exact Rational values (positive control)."""
        _assert_exact_certificate_fields(
            Rational(42),
            Matrix([[Rational(1)], [Rational(2)]]),
            None,
        )

    def test_post_construction_float_mutation(self) -> None:
        """Mutating certificate witness to Float after construction must cause verify()=False.

        ExactnessCertificate is frozen; forcing a field past that still must not verify.
        The verify() method must re-check types on every call.
        """
        honest_cert = ExactnessCertificate(
            is_exact_coboundary=True,
            cochain=Matrix([[Rational(5)], [Rational(5)]]),
            repair_map=Matrix([[Rational(1)], [Rational(1)]]),
            witness=Matrix([[Rational(5)]]),
            separating_left_kernel_vector=None,
            separating_pairing=None,
        )
        assert honest_cert.verify() is True, "Honest certificate must verify"

        with pytest.raises(FrozenInstanceError):
            honest_cert.witness = Matrix([[Float(5, 15)]])
        object.__setattr__(honest_cert, "witness", Matrix([[Float(5, 15)]]))
        assert honest_cert.verify() is False, (
            "Post-mutation Float witness must be rejected at re-verification"
        )

    def test_honest_exactness_certificate_verifies(self) -> None:
        """An honest exact coboundary certificate must verify()=True (positive control)."""
        A = Matrix([[1], [1]])
        x = Matrix([[Rational(7)], [Rational(7)]])
        w = Matrix([[Rational(7)]])
        cert = ExactnessCertificate(
            is_exact_coboundary=True,
            cochain=x,
            repair_map=A,
            witness=w,
            separating_left_kernel_vector=None,
            separating_pairing=None,
        )
        assert cert.verify() is True

    def test_honest_distance_certificate_verifies(self) -> None:
        """An honest L1 distance certificate must verify()=True (positive control).

        A = (1, 1)^T, x = (3, 5)^T. Optimal w=4 gives residual=(-1, 1)^T,
        distance=2. Dual witness y must satisfy A^T*y=0 and |y_i|<=1 and
        y^T*x = distance. y=(1,-1)^T: A^T*y = (1)(1) + (1)(-1) = 0,
        y^T*x = 3 - 5 = -2. Since the dual pairing should be the absolute
        inner product equal to distance, we need y^T*x >= 0. Use y=(-1,1)^T:
        y^T*x = -3+5 = 2 = distance.
        """
        A = Matrix([[1], [1]])
        x = Matrix([[Rational(3)], [Rational(5)]])
        w = Matrix([[Rational(4)]])
        residual = x - A * w
        dist = Rational(2)
        dual_w = Matrix([[Rational(-1)], [Rational(1)]])

        cert = QuotientDistanceCertificate(
            distance=dist,
            repair_witness=w,
            residual=residual,
            cochain=x,
            dual_witness=dual_w,
            dual_pairing=dist,
            repair_map=A,
        )
        assert cert.verify() is True
