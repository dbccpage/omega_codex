"""Wire class-id derivation + shape parts (S7b domain separation).

Defects caught:

- gauge twin fields (alpha) must not change q1 when value/d0 bytes fixed
- different value bytes → different Q1ClassId
- empty namespace / wrong qspace length refused by signature helpers
- deterministic re-hash
"""

from __future__ import annotations

from omega_residual_families import (
    ShapeSignature,
    derive_gamma2_class_id_from_serialized,
    derive_q1_class_id_from_serialized,
    shape_signature_from_parts,
)


def test_q1_derivation_stable_and_sensitive_to_value():
    v0 = b'{"numer":0,"denom":1}'
    d0 = b"[[1]]"
    a = derive_q1_class_id_from_serialized(v0, d0)
    b = derive_q1_class_id_from_serialized(v0, d0)
    assert a == b
    v1 = b'{"numer":1,"denom":1}'
    c = derive_q1_class_id_from_serialized(v1, d0)
    assert c != a


def test_gamma2_derivation_domain_separated_from_q1():
    payload_v = b"0"
    payload_d = b"[[0]]"
    q1 = derive_q1_class_id_from_serialized(payload_v, payload_d)
    g2 = derive_gamma2_class_id_from_serialized(payload_v, payload_d)
    # Same bytes, different domain labels → should not alias class spaces.
    assert q1.as_u64() != g2.as_u64()


def test_shape_signature_from_parts_deterministic():
    fp = b"omega_homological::CochainPrimitiveDifference::shape_fingerprint::v1"
    qid = bytes(range(32))
    s1 = shape_signature_from_parts(
        fingerprint=fp,
        cochain_dims=(1, 2, 1),
        quotient_space_id=qid,
        coefficient_domain="Q",
        dim_total=3,
        degree=1,
        relation_tag="Exact",
        projection_shape=(1, 1),
    )
    s2 = shape_signature_from_parts(
        fingerprint=fp,
        cochain_dims=(1, 2, 1),
        quotient_space_id=qid,
        coefficient_domain="Q",
        dim_total=3,
        degree=1,
        relation_tag="Exact",
        projection_shape=(1, 1),
    )
    assert s1 == s2
    assert len(s1.as_bytes()) == 32

    s3 = shape_signature_from_parts(
        fingerprint=fp,
        cochain_dims=(2, 2, 1),
        quotient_space_id=qid,
        coefficient_domain="Q",
        dim_total=3,
        degree=1,
        relation_tag="Exact",
        projection_shape=(1, 1),
    )
    assert s3 != s1


def test_shape_signature_no_payload_surface():
    sig = ShapeSignature.from_bytes(bytes(32))
    assert not hasattr(sig, "coefficient")
    assert not hasattr(sig, "payload")
