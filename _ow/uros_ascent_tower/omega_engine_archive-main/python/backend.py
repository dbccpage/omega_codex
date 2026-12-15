"""Backend selection: optional C accelerator, pure-Python fallback."""

from __future__ import annotations

from typing import Callable, Literal, Protocol

from .pure_python import PureBlake3Hasher, pure_blake3_digest, pure_blake3_hex

BackendKind = Literal["c_extension", "pure_python"]


class _HasherProto(Protocol):
    def update(self, data: bytes | bytearray | memoryview) -> object: ...

    def digest(self, length: int = 32) -> bytes: ...

    def hexdigest(self, length: int = 32) -> str: ...


def _try_load_c() -> (
    tuple[
        Callable[[bytes | bytearray | memoryview], bytes],
        Callable[[bytes | bytearray | memoryview], str],
        type,
    ]
    | None
):
    try:
        from . import _blake3_c  # type: ignore[attr-defined]
    except Exception:
        return None
    digest = getattr(_blake3_c, "blake3_digest", None)
    hexfn = getattr(_blake3_c, "blake3_hex", None)
    hasher = getattr(_blake3_c, "Blake3Hasher", None)
    if digest is None or hexfn is None or hasher is None:
        return None
    # Smoke: empty digest must match official vector
    empty = digest(b"")
    if (
        empty.hex()
        != "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    ):
        return None
    return digest, hexfn, hasher


_loaded = _try_load_c()
if _loaded is not None:
    BLAKE3_BACKEND_KIND: BackendKind = "c_extension"
    _c_digest, _c_hex, _CHasher = _loaded

    def backend_digest(data: bytes | bytearray | memoryview, length: int = 32) -> bytes:
        if length != 32:
            # C path currently emits 32; fall back for non-default lengths
            return pure_blake3_digest(data, length)
        return _c_digest(bytes(data))

    def backend_hex(data: bytes | bytearray | memoryview, length: int = 32) -> str:
        if length != 32:
            return pure_blake3_hex(data, length)
        return _c_hex(bytes(data))

    BackendHasher = _CHasher
    BLAKE3_BACKEND = "c_extension"
else:
    BLAKE3_BACKEND_KIND = "pure_python"
    BLAKE3_BACKEND = "pure_python"

    def backend_digest(data: bytes | bytearray | memoryview, length: int = 32) -> bytes:
        return pure_blake3_digest(data, length)

    def backend_hex(data: bytes | bytearray | memoryview, length: int = 32) -> str:
        return pure_blake3_hex(data, length)

    BackendHasher = PureBlake3Hasher


__all__ = [
    "BLAKE3_BACKEND",
    "BLAKE3_BACKEND_KIND",
    "BackendHasher",
    "backend_digest",
    "backend_hex",
]
