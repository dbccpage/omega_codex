"""Exhaustive 16-bit big-endian / little-endian transport control.

The producer writes two big-endian bytes. The consumer reads those bytes as
little-endian. Reversing the bytes is a transport, not another simulator.
"""

from __future__ import annotations

from fractions import Fraction

DOMAIN = range(2**16)
DIRECT_PASS = 256
TRANSPORTED_PASS = 65536
FAILURE_FRACTION = Fraction(255, 256)


def encode_big_endian(value: int) -> bytes:
    """Encode one domain integer as two big-endian bytes."""

    return value.to_bytes(2, "big")


def decode_little_endian(payload: bytes) -> int:
    """Decode two bytes as a little-endian integer."""

    return int.from_bytes(payload, "little")


def transport_reverse_bytes(payload: bytes) -> bytes:
    """Swap the two bytes. This is the transport, not a second encoding."""

    return payload[::-1]


def direct_image(value: int) -> int:
    """Compose little-endian decoding with big-endian encoding."""

    return decode_little_endian(encode_big_endian(value))


def transported_image(value: int) -> int:
    """Compose decoding with the byte reversal and the big-endian encoding."""

    return decode_little_endian(transport_reverse_bytes(encode_big_endian(value)))


def scan_domain(domain: range = DOMAIN) -> tuple[int, int, Fraction]:
    """Count direct and transported fixed points on the supplied carrier.

    The failure fraction uses the direct composition. It is an exact count
    on that carrier, not an empirical rate.
    """

    direct_pass = 0
    transported_pass = 0
    total = 0
    for value in domain:
        total += 1
        if direct_image(value) == value:
            direct_pass += 1
        if transported_image(value) == value:
            transported_pass += 1
    if total == 0:
        raise ValueError("byte-order scan requires a nonempty domain")
    return direct_pass, transported_pass, Fraction(total - direct_pass, total)
