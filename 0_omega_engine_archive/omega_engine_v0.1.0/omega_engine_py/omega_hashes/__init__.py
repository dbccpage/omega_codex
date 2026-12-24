"""omega_hashes — native BLAKE3 without PyO3 or the PyPI blake3 package.

Public surface:
  blake3_digest(data) -> bytes   # 32-byte digest
  blake3_hex(data) -> str        # lowercase hex
  Blake3Hasher                   # incremental hasher

Implementation selection (identical bytes either way):
  1. Optional C accelerator (official BLAKE3 C, pinned vendor tree)
  2. Pure-Python portable reference (correctness oracle + fallback)

Do not install the PyPI ``blake3`` package (PyO3-based). Do not call Rust
via subprocess, ctypes to omega_core, or Maturin bridges from this package.
"""

from __future__ import annotations as annotations

from .api import (
    Blake3Hasher as Blake3Hasher,
    blake3_digest as blake3_digest,
    blake3_hex as blake3_hex,
)
from .backend import (
    BLAKE3_BACKEND as BLAKE3_BACKEND,
    BLAKE3_BACKEND_KIND as BLAKE3_BACKEND_KIND,
)

__all__ = [
    "BLAKE3_BACKEND",
    "BLAKE3_BACKEND_KIND",
    "Blake3Hasher",
    "blake3_digest",
    "blake3_hex",
]
