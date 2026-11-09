"""Unit tests for po.core (Float firewall, GaussianRational, RationalMatrix, ROP types)."""

from fractions import Fraction
import pytest

from po.core import (
    Accepted,
    AuthorityEffect,
    GaussianRational,
    RationalMatrix,
    RefusalCode,
    Refused,
    require_fraction,
    require_int,
    require_matrix,
    require_vector,
)


def test_float_firewall_rejects_float() -> None:
    with pytest.raises(TypeError, match="Float rejected by firewall"):
        require_fraction(1.5)
    with pytest.raises(TypeError, match="Float rejected by firewall"):
        require_fraction(0.0)
    with pytest.raises(TypeError, match="Float rejected by firewall"):
        require_vector([Fraction(1), 2.0])


def test_float_firewall_rejects_bool() -> None:
    with pytest.raises(TypeError, match="Boolean rejected in rational role"):
        require_fraction(True)
    with pytest.raises(TypeError, match="Boolean rejected in rational role"):
        require_fraction(False)
    with pytest.raises(TypeError, match="Boolean rejected in numeric role"):
        require_int(True)


def test_require_fraction_promotes_int() -> None:
    assert require_fraction(5) == Fraction(5, 1)
    assert require_fraction(-3) == Fraction(-3, 1)
    assert require_fraction(Fraction(2, 3)) == Fraction(2, 3)


def test_require_vector_and_matrix() -> None:
    vec = require_vector([1, 2, Fraction(3, 4)])
    assert vec == (Fraction(1), Fraction(2), Fraction(3, 4))

    mat = require_matrix([[1, 0], [0, 1]])
    assert mat == ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))


def test_gaussian_rational_arithmetic() -> None:
    z1 = GaussianRational(1, 2)
    z2 = GaussianRational(3, -4)

    # Addition & Subtraction
    assert z1 + z2 == GaussianRational(4, -2)
    assert z1 - z2 == GaussianRational(-2, 6)

    # Multiplication: (1+2i)(3-4i) = 3 - 4i + 6i + 8 = 11 + 2i
    assert z1 * z2 == GaussianRational(11, 2)

    # Conjugate & Norm squared
    assert z1.conj() == GaussianRational(1, -2)
    assert z1.norm_sq() == Fraction(5)

    # Division: z1 / z1 == 1
    assert z1 / z1 == GaussianRational(1, 0)

    # Zero division
    with pytest.raises(ZeroDivisionError):
        _ = z1 / GaussianRational(0, 0)


def test_rational_matrix_gaussian_elimination() -> None:
    # 2x2 invertible matrix
    mat = RationalMatrix.from_rows([[1, 2], [3, 4]])
    assert mat.rank() == 2
    assert len(mat.nullspace()) == 0

    # Matrix with nullspace
    singular = RationalMatrix.from_rows([[1, 2], [2, 4]])
    assert singular.rank() == 1
    null = singular.nullspace()
    assert len(null) == 1
    # Check that singular * null_vec == 0
    res = singular.matvec(null[0])
    assert res == (Fraction(0), Fraction(0))


def test_rop_types() -> None:
    acc = Accepted(value=42)
    assert acc.is_ok is True
    assert acc.authority_effect == AuthorityEffect.NONE
    assert acc.value == 42

    ref = Refused(code=RefusalCode.CERTIFICATE_MISMATCH, message="Tampered")
    assert ref.is_ok is False
    assert ref.code == RefusalCode.CERTIFICATE_MISMATCH


def test_po_receipts_verify_lean_receipt_file() -> None:
    from pathlib import Path
    from po.receipts import verify_lean_receipt_file

    repo_root = Path(__file__).resolve().parents[4]
    rec_path = repo_root / "docs" / "po_dual_witness_zero_gap_verification.json"
    res = verify_lean_receipt_file(rec_path, repo_root)
    assert res.is_ok is True
    assert res.value["verified"] is True

