"""Retired: catalog-bound, effect-free composition harness for the WAS shadow adapter.

The harness compiled estate skills into higher-operad terms, authorized one
against a catalog-derived license and replayed it through
`WasShadowHostAdapter`. Every step needed the Python higher-operad kernel,
retired in f4c6fcf3 with no Python seam to its Rust successor
`omega_engine/crates_rs/omega_operad_theory`. Under
RULE_RUST_CRATES_RS_EXCLUSIVE_001 the entry point fails closed with a typed
`RUNTIME_RETIRED` refusal: it parses no estate, writes no receipt and claims no
replay. The implementation remains in git history before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

from anomalon.omega_engine.os.adapters.kernel_retirement import kernel_retired
from anomalon.omega_engine.operations.domain.rop.result import Refusal, Result


def run_was_consolidation_replay(
    repo_root: Path,
    output_receipt_path: Path | None = None,
) -> Result[Any, Refusal]:
    """Refuse without parsing the estate or writing a receipt."""
    del repo_root, output_receipt_path
    return kernel_retired("anomalon.omega_engine.operations.infrastructure.was_shadow_replay_harness")


__all__ = ["run_was_consolidation_replay"]
