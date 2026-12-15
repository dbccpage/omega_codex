"""Public BLAKE3 API used by Omega packet/content identities."""

from __future__ import annotations

from .backend import BackendHasher, backend_digest, backend_hex
from .pure_python import OUT_LEN


class Blake3Hasher:
    """Incremental BLAKE3 hasher (32-byte unkeyed digest by default)."""

    __slots__ = ("_inner",)

    def __init__(self) -> None:
        self._inner = BackendHasher()

    def update(self, data: bytes | bytearray | memoryview | str) -> "Blake3Hasher":
        if isinstance(data, str):
            raw: bytes | bytearray | memoryview = data.encode("utf-8")
        else:
            raw = data
        self._inner.update(raw)
        return self

    def digest(self, length: int = OUT_LEN) -> bytes:
        return self._inner.digest(length)

    def hexdigest(self, length: int = OUT_LEN) -> str:
        return self._inner.hexdigest(length)


def blake3_digest(
    data: bytes | bytearray | memoryview | str, length: int = OUT_LEN
) -> bytes:
    if isinstance(data, str):
        raw: bytes | bytearray | memoryview = data.encode("utf-8")
    else:
        raw = data
    return backend_digest(raw, length)


def blake3_hex(
    data: bytes | bytearray | memoryview | str, length: int = OUT_LEN
) -> str:
    if isinstance(data, str):
        raw: bytes | bytearray | memoryview = data.encode("utf-8")
    else:
        raw = data
    return backend_hex(raw, length)


__all__ = ["Blake3Hasher", "blake3_digest", "blake3_hex"]
