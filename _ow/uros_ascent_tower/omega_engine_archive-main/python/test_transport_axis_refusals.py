"""A5: transport axis refusals (CochainTransportRefusal / DiagonalTransportRefusal).

Spine §4 lens (L132-133) + §11.3 (L1019-1023): transport is NOT a differential
(d0/d1 mislabel -> CochainTransportRefusal); an undecomposed mixed vertical+
horizontal axis -> DiagonalTransportRefusal. Vertical = restriction/coarse-grain,
horizontal = representation translation; declared separately.

Firewall: evidence/refusal only -- no authority minted.
"""

from omega_category_theory.category import Object, Morphism
from omega_category_theory.transport import (
    CochainTransportRefusal,
    DiagonalTransportRefusal,
    TransportAxis,
    TransportCertificate,
    TransportRefusal,
)
from omega_higher_category_theory.higher_category_boundary import gate_transport_edge


def _ident(x):
    return x


# --- TransportCertificate axis/role discipline ------------------------------


def test_certificate_default_horizontal_validates():
    cert = TransportCertificate("A", "B", _ident, coherence_witness="w")
    assert cert.validate() is True
    assert cert.axis is TransportAxis.HORIZONTAL


def test_certificate_vertical_axis_validates():
    cert = TransportCertificate(
        "A", "B", _ident, coherence_witness="w", axis=TransportAxis.VERTICAL
    )
    assert cert.validate() is True


def test_certificate_as_differential_is_cochain_refusal():
    for role in ("d0", "d1", "differential"):
        cert = TransportCertificate("A", "B", _ident, coherence_witness="w", role=role)
        r = cert.validate()
        assert isinstance(r, CochainTransportRefusal)
        assert isinstance(r, TransportRefusal)
        assert "CochainTransport" in r.reason


def test_certificate_mixed_axis_undecomposed_is_diagonal_refusal():
    cert = TransportCertificate(
        "A", "B", _ident, coherence_witness="w", axis=TransportAxis.MIXED
    )
    r = cert.validate()
    assert isinstance(r, DiagonalTransportRefusal)
    assert "DiagonalTransport" in r.reason


def test_certificate_mixed_axis_with_factorization_passes():
    cert = TransportCertificate(
        "A",
        "B",
        _ident,
        coherence_witness="w",
        axis=TransportAxis.MIXED,
        factorization=(TransportAxis.VERTICAL, TransportAxis.HORIZONTAL),
    )
    assert cert.validate() is True


def test_differential_refusal_takes_priority_over_missing_witness():
    # role=d0 refuses before the missing-coherence-witness check.
    cert = TransportCertificate("A", "B", _ident, coherence_witness=None, role="d0")
    assert isinstance(cert.validate(), CochainTransportRefusal)


# --- bicategory-boundary edge gating ----------------------------------------


def test_gate_transport_edge_clean_returns_morphism():
    a, b = Object("A"), Object("B")
    f = Morphism(a, b, _ident, name="f")
    out = gate_transport_edge(f, TransportAxis.HORIZONTAL)
    assert out is f


def test_gate_transport_edge_differential_refuses():
    a, b = Object("A"), Object("B")
    f = Morphism(a, b, _ident, name="f")
    r = gate_transport_edge(f, TransportAxis.HORIZONTAL, role="d1")
    assert isinstance(r, CochainTransportRefusal)


def test_gate_transport_edge_mixed_axis_refuses():
    a, b = Object("A"), Object("B")
    f = Morphism(a, b, _ident, name="f")
    r = gate_transport_edge(f, TransportAxis.MIXED)
    assert isinstance(r, DiagonalTransportRefusal)


def test_gate_transport_edge_mixed_axis_with_factorization_passes():
    a, b = Object("A"), Object("B")
    f = Morphism(a, b, _ident, name="f")
    out = gate_transport_edge(
        f,
        TransportAxis.MIXED,
        factorization=(TransportAxis.VERTICAL, TransportAxis.HORIZONTAL),
    )
    assert out is f
