"""Infrastructure bridge to Rust general-relativity and DFM verification receipts.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.infrastructure.rust_bridge.physics_crates_bridge import (
    RustPhysicsCratesBridge,
    default_ravera_dfm_dossier_path,
    load_ravera_dfm_dossier_pillar9,
    parse_and_verify_finite_cli_qm122_json,
    parse_and_verify_ravera_dfm_json,
    run_live_finite_cli_qm122,
    run_live_ravera_dfm_pillar9,
    run_rust_crate_tests,
)
from gr_l1.infrastructure.rust_bridge.regge_4d_receipt import (
    OrthogonalPentatopeCheck,
    Regge4DReceipt,
    RustRegge4DBridge,
    default_cargo_manifest_path,
    default_regge_4d_receipt_path,
    load_and_verify_regge_4d_receipt,
    parse_and_verify_regge_4d_json,
    resolve_rust_binary,
    run_live_regge_4d_receipt,
    verify_orthogonal_pentatope_parity,
)

__all__ = [
    "OrthogonalPentatopeCheck",
    "Regge4DReceipt",
    "RustPhysicsCratesBridge",
    "RustRegge4DBridge",
    "default_cargo_manifest_path",
    "default_ravera_dfm_dossier_path",
    "default_regge_4d_receipt_path",
    "load_and_verify_regge_4d_receipt",
    "load_ravera_dfm_dossier_pillar9",
    "parse_and_verify_finite_cli_qm122_json",
    "parse_and_verify_ravera_dfm_json",
    "parse_and_verify_regge_4d_json",
    "resolve_rust_binary",
    "run_live_finite_cli_qm122",
    "run_live_ravera_dfm_pillar9",
    "run_live_regge_4d_receipt",
    "run_rust_crate_tests",
    "verify_orthogonal_pentatope_parity",
]
