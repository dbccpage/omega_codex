"""ShapeSignature — 32-byte shape-only key.

Mirror of ``omega_engine/crates/omega_residual_families/src/signature.rs``
for the opaque carrier. Full ``shape_signature(diff, quotient)`` over Rust
homological types is PROD-only; Python exposes ``from_bytes`` / ``shape_signature_from_parts``
for registry tests and dual-surface keys.

AuthorityEffect: None. No payload/coefficient accessors.
"""

from __future__ import annotations

from typing import Tuple

from omega_hashes import Blake3Hasher


class ShapeSignatureError(ValueError):
    """Failure to derive a namespaced exact-complex shape signature."""


class ShapeSignature:
    """Opaque 32-byte blake3-derived shape key."""

    __slots__ = ("_bytes",)

    def __init__(self, digest: bytes) -> None:
        if not isinstance(digest, (bytes, bytearray)) or len(digest) != 32:
            raise ValueError("ShapeSignature requires exactly 32 bytes")
        self._bytes = bytes(digest)

    @classmethod
    def from_bytes(cls, raw: bytes | bytearray | memoryview) -> "ShapeSignature":
        b = bytes(raw)
        if len(b) != 32:
            raise ValueError("ShapeSignature.from_bytes requires 32 bytes")
        return cls(b)

    def as_bytes(self) -> bytes:
        return self._bytes

    def __eq__(self, other: object) -> bool:
        return isinstance(other, ShapeSignature) and self._bytes == other._bytes

    def __hash__(self) -> int:
        return hash(self._bytes)

    def __repr__(self) -> str:
        return f"ShapeSignature({self._bytes.hex()[:16]}…)"


def shape_signature_from_parts(
    *,
    fingerprint: bytes,
    cochain_dims: Tuple[int, int, int],
    quotient_space_id: bytes,
    coefficient_domain: str,
    dim_total: int,
    degree: int,
    relation_tag: str,
    projection_shape: Tuple[int, int],
) -> ShapeSignature:
    """Derive ShapeSignature from shape parts (Rust ``signature_from_parts`` twin).

    Domain separation label matches Rust:
    ``omega_residual_families::shape_signature::v1``.
    """
    if len(quotient_space_id) != 32:
        raise ShapeSignatureError("quotient_space_id must be 32 bytes")
    c0, c1, c2 = cochain_dims
    pr, pc = projection_shape
    # Layout matches Rust ``signature_from_parts`` (relation as length-prefixed
    # bytes; coeff domain / dim / degree / projection without extra labels).
    h = Blake3Hasher()
    h.update(b"omega_residual_families::shape_signature::v1")
    h.update(fingerprint)
    h.update(b"arity")
    h.update(int(c0).to_bytes(8, "little", signed=False))
    h.update(int(c1).to_bytes(8, "little", signed=False))
    h.update(int(c2).to_bytes(8, "little", signed=False))
    h.update(b"qspace")
    h.update(quotient_space_id)
    h.update(coefficient_domain.encode("utf-8"))
    h.update(int(dim_total).to_bytes(8, "little", signed=False))
    h.update(int(degree).to_bytes(8, "little", signed=False))
    relation_bytes = relation_tag.encode("utf-8")
    h.update(len(relation_bytes).to_bytes(8, "little", signed=False))
    h.update(relation_bytes)
    h.update(int(pr).to_bytes(8, "little", signed=False))
    h.update(int(pc).to_bytes(8, "little", signed=False))
    return ShapeSignature(h.digest())
