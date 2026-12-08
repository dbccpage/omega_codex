"""Read the Rust DDC alphabet and install it into the stage domain.

The alphabet is `DdcOp::letter` in `code/rust/core/types/ddc_op.rs`, its one definition.
The historical `code/rust/core_operad_canon/src/lib.rs` path is accepted when that file
is still present.

The domain parser does not open this file. AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

_SOURCES = (
    Path("code") / "rust" / "core" / "types" / "ddc_op.rs",
    Path("code") / "rust" / "core_operad_canon" / "src" / "lib.rs",
)


def read_ddc_alphabet_source() -> str:
    here = Path(__file__).resolve()
    for parent in here.parents:
        for relative in _SOURCES:
            candidate = parent / relative
            if candidate.is_file():
                return candidate.read_text(encoding="utf-8")
    raise FileNotFoundError("code/rust/core/types/ddc_op.rs was not found")


def install_ddc_alphabet() -> None:
    from adversary.stage.domain.ddc import bind_ddc_alphabet

    bind_ddc_alphabet(read_ddc_alphabet_source())
