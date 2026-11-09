"""Unit tests for wdp.core: exact rational float firewall and Gaussian rationals."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.core import (
    Accepted,
    AuthorityEffect,
    GaussianRational,
    RefusalCode,
    Refused,
    require_fraction,
    require_int,
    require_vector,
)


def test_float_firewall_refuses_float():
    with pytest.raises(TypeError, match="Float rejected by firewall"):
        require_fraction(1.5, "test")

    with pytest.raises(TypeError, match="Float rejected by firewall"):
        require_fraction(0.0, "test")


def test_float_firewall_refuses_bool():
    with pytest.raises(TypeError, match="Boolean rejected in rational role"):
        require_fraction(True, "test")

    with pytest.raises(TypeError, match="Boolean rejected in rational role"):
        require_fraction(False, "test")

    with pytest.raises(TypeError, match="Boolean rejected in numeric role"):
        require_int(True, "test")


def test_require_int_valid():
    assert require_int(42, "role") == 42
    assert require_int(-7, "role") == -7
    with pytest.raises(TypeError):
        require_int("42", "role")


def test_require_fraction_valid():
    assert require_fraction(5, "role") == Fraction(5, 1)
    assert require_fraction(Fraction(3, 4), "role") == Fraction(3, 4)


def test_require_vector():
    vec = require_vector([1, Fraction(2, 3), -4], "test_vec")
    assert vec == (Fraction(1, 1), Fraction(2, 3), Fraction(-4, 1))

    with pytest.raises(TypeError):
        require_vector([1, 2.5], "test_vec")


def test_gaussian_rational_arithmetic():
    z1 = GaussianRational.from_parts(1, 2)
    z2 = GaussianRational.from_parts(3, 4)

    # Addition
    assert z1 + z2 == GaussianRational.from_parts(4, 6)
    assert z1 + 5 == GaussianRational.from_parts(6, 2)

    # Subtraction
    assert z2 - z1 == GaussianRational.from_parts(2, 2)

    # Multiplication: (1 + 2i)(3 + 4i) = 3 + 4i + 6i - 8 = -5 + 10i
    assert z1 * z2 == GaussianRational.from_parts(-5, 10)

    # Norm squared: 1^2 + 2^2 = 5
    assert z1.norm_sq() == Fraction(5, 1)

    # Conjugate
    assert z1.conj() == GaussianRational.from_parts(1, -2)

    # Inverse of 1 + i: (1 - i)/2
    one_plus_i = GaussianRational.from_parts(1, 1)
    inv = one_plus_i.inverse()
    assert inv == GaussianRational(Fraction(1, 2), Fraction(-1, 2))
    assert one_plus_i * inv == GaussianRational.from_parts(1, 0)

    # Division by zero
    zero = GaussianRational.from_parts(0, 0)
    with pytest.raises(ZeroDivisionError):
        zero.inverse()


def test_gaussian_rational_equality():
    z = GaussianRational.from_parts(5, 0)
    assert z == 5
    assert z == Fraction(5, 1)
    assert z != GaussianRational.from_parts(5, 1)
    assert z != "5"


def test_rop_types():
    acc = Accepted(100)
    assert acc.value == 100

    ref = Refused(RefusalCode.CERTIFICATE_MISMATCH, "tampered")
    assert ref.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "tampered" in ref.message
