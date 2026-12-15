"""Canonical packet preimage construction — ports Rust omega_prompt_packets exactly.

Domain separators, field ordering, UTF-8, lengths, and little-endian u16 tags
match ``canonical_bytes_v1`` / ``derive_shape_id`` / ``derive_packet_id`` in
``omega_engine/crates/omega_prompt_packets``. Do not hash independently
reserialized YAML.
"""

from __future__ import annotations

from typing import Final, Sequence

from .api import Blake3Hasher, blake3_hex

CANONICAL_DOMAIN_TAG: Final[bytes] = b"omega.canonical_shape_bytes.v1"
SHAPE_ID_DOMAIN_TAG: Final[bytes] = b"omega.prompt_shape.v1"
PACKET_ID_DOMAIN_TAG: Final[bytes] = b"omega.prompt_packet.v1"
STRUCTURE_DOMAIN_TAG: Final[bytes] = b"omega.prompt_shape.v1.structure"

# Carrier kind tags must match Rust carrier_kind::canonical_tag exactly.
CARRIER_KIND_TAGS: Final[dict[str, bytes]] = {
    # Rust omega_prompt_packets::CarrierKind
    "user_prompt": b"omega.carrier_kind.v1.user_prompt",
    "system_prompt": b"omega.carrier_kind.v1.system_prompt",
    "llm_response": b"omega.carrier_kind.v1.llm_response",
    "opaque_text": b"omega.carrier_kind.v1.opaque_text",
    # Python-era aliases (map onto user_prompt for packet-id derivation)
    "prompt": b"omega.carrier_kind.v1.user_prompt",
    "collection": b"omega.carrier_kind.v1.opaque_text",
    "diagnostic": b"omega.carrier_kind.v1.opaque_text",
}


def u16_le(n: int) -> bytes:
    if not 0 <= n <= 0xFFFF:
        raise ValueError("u16 out of range")
    return bytes((n & 0xFF, (n >> 8) & 0xFF))


def canonical_shape_bytes_v1(
    *,
    shape_version: int,
    byte_len_bucket: int,
    token_count_bucket: int,
    line_count_bucket: int,
    byte_class_histogram: Sequence[int],
    entropy_bucket: int,
    structure_sig: bytes,
) -> bytes:
    """Byte-deterministic encoding of a PromptShape (Rust ``canonical_bytes_v1``)."""
    if len(byte_class_histogram) != 5:
        raise ValueError("byte_class_histogram must have 5 entries")
    if len(structure_sig) != 32:
        raise ValueError("structure_sig must be 32 bytes")
    buf = bytearray()
    tag = CANONICAL_DOMAIN_TAG
    buf.extend(u16_le(len(tag)))
    buf.extend(tag)
    buf.append(shape_version & 0xFF)
    buf.append(byte_len_bucket & 0xFF)
    buf.append(token_count_bucket & 0xFF)
    buf.append(line_count_bucket & 0xFF)
    buf.extend(int(x) & 0xFF for x in byte_class_histogram)
    buf.append(entropy_bucket & 0xFF)
    buf.extend(structure_sig)
    return bytes(buf)


def structure_sig_from_class_seq(class_seq: Sequence[int]) -> bytes:
    """BLAKE3 over domain tag + class trigrams (no raw bytes)."""
    h = Blake3Hasher()
    h.update(STRUCTURE_DOMAIN_TAG)
    if len(class_seq) >= 3:
        for i in range(len(class_seq) - 2):
            h.update(
                bytes(
                    (
                        class_seq[i] & 0xFF,
                        class_seq[i + 1] & 0xFF,
                        class_seq[i + 2] & 0xFF,
                    )
                )
            )
    else:
        h.update(bytes(int(c) & 0xFF for c in class_seq))
    return h.digest()


def derive_shape_id_from_canonical(canonical_shape: bytes) -> bytes:
    h = Blake3Hasher()
    h.update(SHAPE_ID_DOMAIN_TAG)
    h.update(canonical_shape)
    return h.digest()


def derive_packet_id_from_shape(shape_id: bytes, carrier_kind: str) -> bytes:
    tag = CARRIER_KIND_TAGS.get(carrier_kind)
    if tag is None:
        raise ValueError(f"unknown carrier_kind: {carrier_kind!r}")
    if len(shape_id) != 32:
        raise ValueError("shape_id must be 32 bytes")
    h = Blake3Hasher()
    h.update(PACKET_ID_DOMAIN_TAG)
    h.update(shape_id)
    h.update(tag)
    return h.digest()


def canonical_packet_bytes_v1(
    *,
    shape_version: int,
    byte_len_bucket: int,
    token_count_bucket: int,
    line_count_bucket: int,
    byte_class_histogram: Sequence[int],
    entropy_bucket: int,
    structure_sig: bytes,
) -> bytes:
    """Alias of shape canonical preimage (the packet content-address preimage)."""
    return canonical_shape_bytes_v1(
        shape_version=shape_version,
        byte_len_bucket=byte_len_bucket,
        token_count_bucket=token_count_bucket,
        line_count_bucket=line_count_bucket,
        byte_class_histogram=byte_class_histogram,
        entropy_bucket=entropy_bucket,
        structure_sig=structure_sig,
    )


def canonical_packet_id_v1(
    *,
    shape_version: int,
    byte_len_bucket: int,
    token_count_bucket: int,
    line_count_bucket: int,
    byte_class_histogram: Sequence[int],
    entropy_bucket: int,
    structure_sig: bytes,
    carrier_kind: str = "prompt",
) -> str:
    """Lowercase hex packet id matching Rust derive_packet_id path."""
    canon = canonical_packet_bytes_v1(
        shape_version=shape_version,
        byte_len_bucket=byte_len_bucket,
        token_count_bucket=token_count_bucket,
        line_count_bucket=line_count_bucket,
        byte_class_histogram=byte_class_histogram,
        entropy_bucket=entropy_bucket,
        structure_sig=structure_sig,
    )
    shape_id = derive_shape_id_from_canonical(canon)
    packet_id = derive_packet_id_from_shape(shape_id, carrier_kind)
    return packet_id.hex()


def content_identity_hex(raw_utf8: str | bytes) -> str:
    """32-byte unkeyed BLAKE3 of raw prompt bytes, lowercase hex."""
    if isinstance(raw_utf8, str):
        data = raw_utf8.encode("utf-8")
    else:
        data = raw_utf8
    return blake3_hex(data)


__all__ = [
    "CANONICAL_DOMAIN_TAG",
    "CARRIER_KIND_TAGS",
    "PACKET_ID_DOMAIN_TAG",
    "SHAPE_ID_DOMAIN_TAG",
    "STRUCTURE_DOMAIN_TAG",
    "canonical_packet_bytes_v1",
    "canonical_packet_id_v1",
    "canonical_shape_bytes_v1",
    "content_identity_hex",
    "derive_packet_id_from_shape",
    "derive_shape_id_from_canonical",
    "structure_sig_from_class_seq",
    "u16_le",
]
