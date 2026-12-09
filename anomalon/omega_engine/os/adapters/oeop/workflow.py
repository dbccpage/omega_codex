"""Retired: workflow v2 DAG compiler for the finite OEWAS estate.

It was built on the Python higher-operad kernel, retired in f4c6fcf3; the Rust
successor `omega_engine/crates_rs/omega_operad_theory` has no Python seam yet.
Under RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a
typed `RUNTIME_RETIRED` refusal (see `..kernel_retirement`); no workflow is
compiled or licensed. The implementation remains in git history before this
retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

from anomalon.omega_engine.operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "anomalon.omega_engine.os.adapters.oeop.workflow"


def compile_workflow(spec: Any, estate: Any, license: Any) -> Result[Any, Refusal]:
    del spec, estate, license
    return kernel_retired(_LOCUS)


__all__ = ["compile_workflow"]
