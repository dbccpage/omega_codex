"""Python re-export of the Rust omega_contracts `sealed.rs` surface."""

from __future__ import annotations

from omega_contract_core.sealed import *  # noqa: F401,F403

RUST_SOURCE_PATH = "src/sealed.rs"
RUST_SOURCE_SHA256 = "ab99ca14cc11ed2a4e18d5f1178df34604f4b43e384f2d2a49bb7a72a7db0c39"
PORT_STATUS = "python_reexport_of_omega_contract_core"


def source_identity() -> dict[str, str]:
    return {
        "path": RUST_SOURCE_PATH,
        "sha256": RUST_SOURCE_SHA256,
        "status": PORT_STATUS,
    }
