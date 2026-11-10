"""Regressions for the verify_quotient_certificate input firewall.

Source: review of the omega_codex PR #30 source-relevance audit (row 1), on baseline
2362584. Before the repair, short vectors raised IndexError, an over-long dual raised
ValueError, a float dual raised TypeError, and an over-long potential, float or bool
potential entries, and a float value were Accepted. Every case below must now return a
typed Refused and never raise.
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction

import pytest

from wdp.cochains import FiniteComplex
from wdp.core import Accepted, RefusalCode, Refused
from wdp.obstruction import QuotientCertificate, exact_quotient_l1, verify_quotient_certificate

F = Fraction


@pytest.fixture
def edge_complex() -> FiniteComplex:
    """Two vertices, one edge: the complex used in the review's executions."""
    return FiniteComplex(vertices=(0, 1), edges=((0, 1),), faces=())


@pytest.fixture
def edge_cert(edge_complex) -> QuotientCertificate:
    out = exact_quotient_l1(edge_complex, (F(1),), (F(1),))
    assert isinstance(out, Accepted)
    return out.value


@pytest.fixture
def triangle_cert() -> QuotientCertificate:
    """Hollow triangle with a non-exact cochain: value 2, nonzero dual."""
    k3 = FiniteComplex(vertices=(0, 1, 2), edges=((0, 1), (1, 2), (0, 2)), faces=())
    out = exact_quotient_l1(k3, (F(1), F(1), F(0)))
    assert isinstance(out, Accepted)
    assert out.value.value > 0
    return out.value


def _refused(cert: object, code: RefusalCode) -> Refused:
    out = verify_quotient_certificate(cert)  # type: ignore[arg-type]
    assert isinstance(out, Refused), out
    assert out.code == code, out
    return out


# Valid controls -----------------------------------------------------------------


def test_valid_control_edge_is_accepted(edge_cert):
    out = verify_quotient_certificate(edge_cert)
    assert isinstance(out, Accepted)
    assert out.value == edge_cert


def test_valid_control_triangle_is_accepted(triangle_cert):
    out = verify_quotient_certificate(triangle_cert)
    assert isinstance(out, Accepted)
    assert out.value == triangle_cert


def test_accepted_certificate_is_normalized_to_exact_tuples(edge_cert):
    """int entries and list containers are admitted, and come back as tuples of Fraction."""
    as_lists = replace(
        edge_cert,
        cochain=[1],
        weights=[1],
        potential=[int(p) for p in edge_cert.potential],
        residual=[0],
        value=0,
        dual=[0],
    )
    out = verify_quotient_certificate(as_lists)
    assert isinstance(out, Accepted)
    c = out.value
    for vec in (c.cochain, c.weights, c.potential, c.residual, c.dual):
        assert isinstance(vec, tuple)
        assert all(type(x) is Fraction for x in vec)
    assert type(c.value) is Fraction


# The eight cases of review row 1 -------------------------------------------------


def test_row1_case1_empty_potential_is_refused(edge_cert):
    """Previously IndexError."""
    _refused(replace(edge_cert, potential=()), RefusalCode.CERTIFICATE_MISMATCH)


def test_row1_case2_empty_dual_is_refused(edge_cert):
    """Previously IndexError."""
    _refused(replace(edge_cert, dual=()), RefusalCode.CERTIFICATE_MISMATCH)


def test_row1_case3_overlong_potential_is_refused(edge_cert):
    """Previously Accepted: the extra entry was ignored. Refused, not truncated."""
    out = _refused(
        replace(edge_cert, potential=edge_cert.potential + (F(7),)),
        RefusalCode.CERTIFICATE_MISMATCH,
    )
    assert "potential" in out.message


def test_row1_case4_overlong_dual_is_refused(edge_cert):
    """Previously ValueError from d0_adjoint."""
    _refused(replace(edge_cert, dual=edge_cert.dual + (F(0),)), RefusalCode.CERTIFICATE_MISMATCH)


def test_row1_case5_float_potential_is_refused(edge_cert):
    """Previously Accepted when the floats reproduced the residual exactly."""
    floats = tuple(float(p) for p in edge_cert.potential)
    _refused(replace(edge_cert, potential=floats), RefusalCode.INVALID_INPUT)


def test_row1_case6_bool_potential_is_refused(edge_cert):
    """Previously Accepted: (False, True) has d0 f = 1, the same as the valid potential."""
    assert edge_cert.potential[1] - edge_cert.potential[0] == 1
    _refused(replace(edge_cert, potential=(False, True)), RefusalCode.INVALID_INPUT)


def test_row1_case7_float_value_is_refused(edge_cert):
    """Previously Accepted: 0.0 == Fraction(0)."""
    assert edge_cert.value == 0
    _refused(replace(edge_cert, value=0.0), RefusalCode.INVALID_INPUT)


def test_row1_case8_float_dual_is_refused(edge_cert):
    """Previously TypeError from d0_adjoint."""
    _refused(replace(edge_cert, dual=(0.0,)), RefusalCode.INVALID_INPUT)


# Remaining fields and containers -------------------------------------------------


@pytest.mark.parametrize("field", ["cochain", "weights", "residual"])
def test_float_entry_in_other_vectors_is_refused(triangle_cert, field):
    vec = list(getattr(triangle_cert, field))
    vec[0] = float(vec[0])
    _refused(replace(triangle_cert, **{field: tuple(vec)}), RefusalCode.INVALID_INPUT)


@pytest.mark.parametrize("field", ["cochain", "weights", "residual", "dual"])
def test_bool_entry_in_other_vectors_is_refused(triangle_cert, field):
    vec = list(getattr(triangle_cert, field))
    vec[0] = True
    _refused(replace(triangle_cert, **{field: tuple(vec)}), RefusalCode.INVALID_INPUT)


def test_bool_value_is_refused(edge_cert):
    """False == Fraction(0), so without the firewall this would be Accepted."""
    assert edge_cert.value == 0
    _refused(replace(edge_cert, value=False), RefusalCode.INVALID_INPUT)


@pytest.mark.parametrize("field", ["cochain", "weights", "potential", "residual", "dual"])
def test_non_sequence_field_is_refused(triangle_cert, field):
    _refused(replace(triangle_cert, **{field: None}), RefusalCode.INVALID_INPUT)


@pytest.mark.parametrize("field", ["cochain", "weights", "potential", "residual", "dual"])
def test_short_vector_in_any_field_is_refused(triangle_cert, field):
    vec = getattr(triangle_cert, field)
    _refused(replace(triangle_cert, **{field: vec[:-1]}), RefusalCode.CERTIFICATE_MISMATCH)


def test_wrong_complex_type_is_refused(triangle_cert):
    _refused(replace(triangle_cert, complex_="not a complex"), RefusalCode.INVALID_INPUT)


@pytest.mark.parametrize("bad", [F(0), F(-1)])
def test_nonpositive_weight_is_refused(triangle_cert, bad):
    w = (bad,) + tuple(triangle_cert.weights[1:])
    _refused(replace(triangle_cert, weights=w), RefusalCode.INVALID_INPUT)


def test_forged_negative_weight_certificate_is_refused():
    """A certificate made self-consistent under a negative weight is still refused."""
    k3 = FiniteComplex(vertices=(0, 1, 2), edges=((0, 1), (1, 2), (0, 2)), faces=())
    forged = QuotientCertificate(
        complex_=k3,
        cochain=(F(1), F(1), F(0)),
        weights=(F(-1), F(1), F(1)),
        potential=(F(0), F(0), F(0)),
        residual=(F(1), F(1), F(0)),
        value=F(0),
        dual=(F(0), F(0), F(0)),
    )
    _refused(forged, RefusalCode.INVALID_INPUT)
