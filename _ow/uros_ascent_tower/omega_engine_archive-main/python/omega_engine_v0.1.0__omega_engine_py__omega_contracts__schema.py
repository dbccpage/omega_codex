"""Python re-export of the Rust omega_contracts `schema.rs` surface.

Rust source: src/schema.rs
Rust SHA-256: d575facea52a376faf899503ab24ba07e5b2e7f78934cb9817dad23dafad221e
"""

from __future__ import annotations

from omega_contract_core.schema import *  # noqa: F401,F403

RUST_SOURCE_PATH = "src/schema.rs"
RUST_SOURCE_SHA256 = "d575facea52a376faf899503ab24ba07e5b2e7f78934cb9817dad23dafad221e"
PORT_STATUS = "python_reexport_of_omega_contract_core"


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
