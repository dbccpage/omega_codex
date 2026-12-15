"""Python re-export of the Rust omega_contracts `kinds.rs` surface.

Rust source: src/kinds.rs
Rust SHA-256: ffef8493b2ed350d4ff398d56d512e1f50a34fba2b4aebed184120513f0fcdec
"""

from __future__ import annotations

from omega_contract_core.kinds import *  # noqa: F401,F403

RUST_SOURCE_PATH = "src/kinds.rs"
RUST_SOURCE_SHA256 = "ffef8493b2ed350d4ff398d56d512e1f50a34fba2b4aebed184120513f0fcdec"
PORT_STATUS = "python_reexport_of_omega_contract_core"


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
