"""Optional build for the official BLAKE3 C accelerator.

Usage (from repo root or omega_engine_py):
  python omega_hashes/setup_blake3_c.py build_ext --inplace

Failure to build is non-fatal: pure Python remains the default backend.
Pinned vendor: BLAKE3-team/BLAKE3 tag 1.5.5 under vendor/blake3_c/.
"""

from __future__ import annotations

import os
from pathlib import Path

from setuptools import Extension, setup

HERE = Path(__file__).resolve().parent
VENDOR = HERE / "vendor" / "blake3_c"
SRC = HERE / "_c_src"

# Portable-only build: define BLAKE3_USE_NEON=0 / no SIMD sources so MSVC and
# gcc both compile without architecture probes.
ext = Extension(
    "omega_hashes._blake3_c",
    sources=[
        str(SRC / "blake3_module.c"),
        str(VENDOR / "blake3.c"),
        str(VENDOR / "blake3_dispatch.c"),
        str(VENDOR / "blake3_portable.c"),
    ],
    include_dirs=[str(VENDOR)],
    define_macros=[
        ("BLAKE3_NO_SSE2", "1"),
        ("BLAKE3_NO_SSE41", "1"),
        ("BLAKE3_NO_AVX2", "1"),
        ("BLAKE3_NO_AVX512", "1"),
        ("BLAKE3_USE_NEON", "0"),
    ],
)

if __name__ == "__main__":
    os.chdir(HERE.parent)  # build under omega_engine_py package root
    setup(
        name="omega-hashes-blake3-c",
        version="0.1.0",
        description="Optional official BLAKE3 C accelerator for omega_hashes",
        ext_modules=[ext],
    )
