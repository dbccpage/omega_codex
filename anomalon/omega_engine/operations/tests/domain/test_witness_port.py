# -*- coding: utf-8 -*-
"""Tests for exact rational witness domain port, value objects, and arithmetic.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/domain/)
AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from anomalon.omega_engine.operations.domain.rop.result import Ok, Refusal, Result
from anomalon.omega_engine.operations.domain.ports.witness_port import (
    CochainComplex,
    ExactRational,
    FloatForbiddenError,
    IWitnessVerificationPort,
    WitnessVerificationRequest,
    WitnessVerificationResult,
)

# ============================================================================
# ExactRational Value Object Tests
# ============================================================================


def test_exact_rational_canonical_reduction_and_signs() -> None:
    """ExactRational reduces via GCD and normalizes signs strictly to denominator > 0."""
    r1 = ExactRational(6, 4)
    assert r1.numerator == 3
    assert r1.denominator == 2

    r2 = ExactRational(1, -2)
    assert r2.numerator == -1
    assert r2.denominator == 2

    r3 = ExactRational(-4, -6)
    assert r3.numerator == 2
    assert r3.denominator == 3

    r0 = ExactRational(0, 5)
    assert r0.numerator == 0
    assert r0.denominator == 1
    assert r0.is_zero is True


def test_exact_rational_rejects_floats_and_non_integers() -> None:
    """ExactRational strictly forbids IEEE-754 floats and non-integers."""
    with pytest.raises(FloatForbiddenError, match="Floating-point values are strictly forbidden"):
        ExactRational(1.5, 2)  # type: ignore[arg-type]

    with pytest.raises(FloatForbiddenError, match="Floating-point values are strictly forbidden"):
        ExactRational(1, 2.0)  # type: ignore[arg-type]

    with pytest.raises(FloatForbiddenError, match="numerator must be an exact integer"):
        ExactRational("1", 2)  # type: ignore[arg-type]

    with pytest.raises(FloatForbiddenError, match="denominator must be an exact integer"):
        ExactRational(1, "2")  # type: ignore[arg-type]

    with pytest.raises(ZeroDivisionError, match="ExactRational denominator cannot be zero"):
        ExactRational(1, 0)


def test_exact_rational_from_str_parsing() -> None:
    """from_str parses valid fraction and whole number representations."""
    assert ExactRational.from_str("3/4") == ExactRational(3, 4)
    assert ExactRational.from_str(" -6 / 8 ") == ExactRational(-3, 4)
    assert ExactRational.from_str("7") == ExactRational(7, 1)
    assert ExactRational.from_str("0") == ExactRational(0, 1)

    with pytest.raises(TypeError, match="val_str must be a string"):
        ExactRational.from_str(123)  # type: ignore[arg-type]

    with pytest.raises(ValueError, match="Cannot parse empty rational string"):
        ExactRational.from_str("   ")

    with pytest.raises(FloatForbiddenError, match="Floating-point representation forbidden"):
        ExactRational.from_str("1.5")

    with pytest.raises(ValueError, match="Malformed rational string"):
        ExactRational.from_str("1/2/3")


def test_exact_rational_arithmetic_operations() -> None:
    """Exact rational addition, subtraction, multiplication, negation, and abs are exact."""
    r1 = ExactRational(1, 2)
    r2 = ExactRational(1, 3)

    assert r1 + r2 == ExactRational(5, 6)
    assert r1 - r2 == ExactRational(1, 6)
    assert r1 * r2 == ExactRational(1, 6)
    assert -r1 == ExactRational(-1, 2)
    assert (-r1).abs() == ExactRational(1, 2)
    assert str(r1) == "1/2"
    assert repr(r1) == "ExactRational(1, 2)"

    # Incompatible types raise TypeError via dunder returning NotImplemented
    assert r1.__add__(1) is NotImplemented
    assert r1.__sub__(1) is NotImplemented
    assert r1.__mul__(1) is NotImplemented
    with pytest.raises(TypeError):
        _ = r1 + 1


def test_exact_rational_comparisons() -> None:
    """Ordering and equality operators maintain strict rational ordering."""
    small = ExactRational(1, 3)
    big = ExactRational(1, 2)

    assert small < big
    assert small <= big
    assert small <= ExactRational(2, 6)
    assert big > small
    assert big >= small
    assert big >= ExactRational(3, 6)

    # Incompatible types
    assert small.__lt__(1) is NotImplemented
    with pytest.raises(TypeError):
        _ = small < 1
    assert small != "1/3"
    assert small != 0.333333


def test_exact_rational_hash_and_set_membership() -> None:
    """Equivalent exact rationals hash to identical buckets."""
    r1 = ExactRational(2, 4)
    r2 = ExactRational(1, 2)
    s = {r1}
    assert r2 in s
    assert hash(r1) == hash(r2)


# ============================================================================
# CochainComplex Value Object Tests
# ============================================================================


def test_cochain_complex_valid_trivial_zero_differential() -> None:
    """CochainComplex succeeds when dimensions match and d1 * d0 = 0."""
    zero = ExactRational(0, 1)
    one = ExactRational(1, 1)

    # c0=1, c1=2, c2=1
    # d0: 2x1 matrix [[1], [0]]
    # d1: 1x2 matrix [[0, 1]]
    # d1 * d0 = [[0*1 + 1*0]] = [[0]]
    complex_obj = CochainComplex(
        c0_dim=1,
        c1_dim=2,
        c2_dim=1,
        d0=((one,), (zero,)),
        d1=((zero, one),),
    )
    assert complex_obj.c0_dim == 1
    assert complex_obj.c1_dim == 2
    assert complex_obj.c2_dim == 1
    assert hash(complex_obj) is not None


def test_cochain_complex_rejects_chain_law_violation() -> None:
    """CochainComplex raises ValueError when d1 * d0 != 0."""
    one = ExactRational(1, 1)
    # d0: 1x1 [[1]], d1: 1x1 [[1]] -> d1*d0 = [[1]] != 0
    with pytest.raises(ValueError, match="Cochain chain law d1\\*d0=0 violated"):
        CochainComplex(
            c0_dim=1,
            c1_dim=1,
            c2_dim=1,
            d0=((one,),),
            d1=((one,),),
        )


def test_cochain_complex_dimension_mismatches() -> None:
    """CochainComplex enforces dimensional shape consistency."""
    with pytest.raises(ValueError, match="c0_dim must be a non-negative integer"):
        CochainComplex(c0_dim=-1, c1_dim=0, c2_dim=0, d0=(), d1=())

    with pytest.raises(ValueError, match="d0 row count 0 != c1_dim 1"):
        CochainComplex(c0_dim=1, c1_dim=1, c2_dim=0, d0=(), d1=())

    with pytest.raises(ValueError, match="d0 column count 0 != c0_dim 1"):
        CochainComplex(c0_dim=1, c1_dim=1, c2_dim=0, d0=((),), d1=())

    with pytest.raises(TypeError, match="d0 entries must be ExactRational"):
        CochainComplex(c0_dim=1, c1_dim=1, c2_dim=0, d0=((1,),), d1=())  # type: ignore[arg-type]


# ============================================================================
# Witness Verification Request & Result Tests
# ============================================================================


def test_witness_verification_request_validation() -> None:
    """WitnessVerificationRequest enforces exact types, rational mappings, and authority claim."""
    req = WitnessVerificationRequest(
        boundary_cochains={"edge_1": ExactRational(1, 1)},
        carrier_hash="0123456789abcdef",
        degree_k=1,
        authority_effect="None",
    )
    assert req.authority_effect == "None"
    assert hash(req) is not None

    # Authority effect must be 'None'
    with pytest.raises(ValueError, match="authority_effect must strictly be 'None'"):
        WitnessVerificationRequest(
            boundary_cochains={"edge_1": ExactRational(1, 1)},
            carrier_hash="abcdef",
            authority_effect="Universal",
        )

    # Rejects float in boundary_cochains
    with pytest.raises(FloatForbiddenError, match="Floating-point value"):
        WitnessVerificationRequest(
            boundary_cochains={"edge_1": 1.0},  # type: ignore[dict-item]
            carrier_hash="abcdef",
        )

    # Rejects float in degree_k
    with pytest.raises(FloatForbiddenError, match="Floating-point value forbidden in degree_k"):
        WitnessVerificationRequest(
            boundary_cochains={},
            carrier_hash="abcdef",
            degree_k=1.5,  # type: ignore[arg-type]
        )


def test_witness_verification_result_validation() -> None:
    """WitnessVerificationResult validates boolean status, details, and authority claim."""
    res = WitnessVerificationResult(
        is_valid=True,
        residual_digest="res_12345",
        details={"status": "CERTIFIED"},
        authority_effect="None",
    )
    assert res.is_valid is True
    assert res.residual_digest == "res_12345"
    assert res.authority_effect == "None"
    assert hash(res) is not None

    with pytest.raises(TypeError, match="is_valid must be an exact bool"):
        WitnessVerificationResult(
            is_valid=1,  # type: ignore[arg-type]
            residual_digest="d",
            details={},
        )

    with pytest.raises(ValueError, match="authority_effect must strictly be 'None'"):
        WitnessVerificationResult(
            is_valid=True,
            residual_digest="d",
            details={},
            authority_effect="Guaranteed",
        )


def test_witness_verification_port_protocol_compliance() -> None:
    """A compliant witness port returns Result[WitnessVerificationResult, Refusal]."""

    class DummyWitnessPort(IWitnessVerificationPort):
        def verify_witness(
            self,
            request: WitnessVerificationRequest,
        ) -> Result[WitnessVerificationResult, Refusal]:
            return Ok(
                WitnessVerificationResult(
                    is_valid=True,
                    residual_digest=request.carrier_hash,
                    details={"checked": len(request.boundary_cochains)},
                    authority_effect="None",
                )
            )

    port = DummyWitnessPort()
    request = WitnessVerificationRequest(
        boundary_cochains={"e1": ExactRational(1, 2)},
        carrier_hash="digest_abc",
    )
    result = port.verify_witness(request)
    assert result.is_ok
    verified = result.unwrap()
    assert verified.is_valid is True
    assert verified.residual_digest == "digest_abc"


def test_witness_port_edge_cases_and_comparisons() -> None:
    """Cover all negative branches, comparisons, and deprecation triggers."""
    import warnings
    from anomalon.omega_engine.operations.domain.ports.witness_port import (
        WITNESS_PORT_DEPRECATED_REFUSAL,
    )

    assert WITNESS_PORT_DEPRECATED_REFUSAL.code == "OPERATIONS_MATH_SHIM_DEPRECATED"

    # Deprecation warnings are emitted on instantiation
    with warnings.catch_warnings(record=True) as recorded:
        warnings.simplefilter("always")
        r = ExactRational(1, 2)
        assert any(issubclass(w.category, DeprecationWarning) for w in recorded)

    # Incompatible comparison operators returning NotImplemented
    assert r.__le__(1) is NotImplemented
    assert r.__gt__(1) is NotImplemented
    assert r.__ge__(1) is NotImplemented

    with pytest.raises(TypeError):
        _ = r <= 1
    with pytest.raises(TypeError):
        _ = r > 1
    with pytest.raises(TypeError):
        _ = r >= 1

    # CochainComplex dimension and type checks
    with pytest.raises(ValueError, match="c1_dim must be a non-negative integer"):
        CochainComplex(c0_dim=1, c1_dim=-1, c2_dim=1, d0=(), d1=())

    with pytest.raises(ValueError, match="c2_dim must be a non-negative integer"):
        CochainComplex(c0_dim=1, c1_dim=1, c2_dim=-1, d0=((r,),), d1=())

    # d1 row count mismatch
    with pytest.raises(ValueError, match="d1 row count"):
        CochainComplex(c0_dim=1, c1_dim=1, c2_dim=2, d0=((r,),), d1=(((r,),),))

    # d1 column count mismatch
    with pytest.raises(ValueError, match="d1 column count"):
        CochainComplex(c0_dim=1, c1_dim=1, c2_dim=1, d0=((r,),), d1=((r, r),))

    # d1 entry not ExactRational
    with pytest.raises(TypeError, match="d1 entries must be ExactRational"):
        CochainComplex(c0_dim=1, c1_dim=1, c2_dim=1, d0=((r,),), d1=((1,),))  # type: ignore[arg-type]

    # CochainComplex equality with non-complex
    cx = CochainComplex(c0_dim=1, c1_dim=1, c2_dim=1, d0=((r,),), d1=((ExactRational(0, 1),),))
    assert cx != "not_a_complex"
    assert (cx == 123) is False

    # WitnessVerificationRequest negative validation branches
    with pytest.raises(TypeError, match="boundary_cochains must be a mapping"):
        WitnessVerificationRequest(boundary_cochains="not_a_map", carrier_hash="hash")  # type: ignore[arg-type]

    with pytest.raises(TypeError, match="boundary_cochains keys must be str"):
        WitnessVerificationRequest(boundary_cochains={1: r}, carrier_hash="hash")  # type: ignore[arg-type]

    with pytest.raises(TypeError, match="boundary_cochains values must be ExactRational"):
        WitnessVerificationRequest(boundary_cochains={"k": 1}, carrier_hash="hash")  # type: ignore[arg-type]

    with pytest.raises(ValueError, match="carrier_hash must be a non-empty string"):
        WitnessVerificationRequest(boundary_cochains={"k": r}, carrier_hash="")

    with pytest.raises(ValueError, match="carrier_hash must be a non-empty string"):
        WitnessVerificationRequest(boundary_cochains={"k": r}, carrier_hash=123)  # type: ignore[arg-type]

    with pytest.raises(TypeError, match="degree_k must be int or ExactRational"):
        WitnessVerificationRequest(boundary_cochains={"k": r}, carrier_hash="h", degree_k="2")  # type: ignore[arg-type]

    req = WitnessVerificationRequest(boundary_cochains={"k": r}, carrier_hash="h")
    assert req != "not_a_request"
    assert (req == 123) is False

    # WitnessVerificationResult negative validation branches
    with pytest.raises(TypeError, match="residual_digest must be an exact str"):
        WitnessVerificationResult(is_valid=True, residual_digest=123, details={})  # type: ignore[arg-type]

    with pytest.raises(TypeError, match="details must be a mapping"):
        WitnessVerificationResult(is_valid=True, residual_digest="d", details="not_a_dict")  # type: ignore[arg-type]

    res = WitnessVerificationResult(is_valid=True, residual_digest="d", details={})
    assert res != "not_a_result"
    assert (res == 123) is False

