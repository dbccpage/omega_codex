"""Retired: exhaustive finite equivalence replay for OEWAS operation terms.

It was built on the Python higher-operad kernel, retired in f4c6fcf3; the Rust
successor `omega_engine/crates_rs/omega_operad_theory` has no Python seam yet.
Under RULE_RUST_CRATES_RS_EXCLUSIVE_001 every entry point fails closed with a
typed `RUNTIME_RETIRED` refusal (see `..kernel_retirement`); no equivalence is
replayed, verified or admitted. The implementation remains in git history
before this retirement.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

from anomalon.omega_engine.operations.domain.rop.result import Refusal, Result

from ..kernel_retirement import kernel_retired

_LOCUS = "anomalon.omega_engine.os.adapters.oeop.equivalence"


def replay_finite_equivalence(
    receipt: Any,
    source: Any,
    target: Any,
    fixtures: Any,
    isomorphism: Any,
    verifier: Any,
    catalog: Any,
    broker: Any,
) -> Result[Any, Refusal]:
    del receipt, source, target, fixtures, isomorphism, verifier, catalog, broker
    return kernel_retired(_LOCUS)


def verify_and_admit_finite_equivalence(
    source: Any,
    target: Any,
    fixtures: Any,
    isomorphism: Any,
    *,
    relation_id: str,
    scope_digest: str,
    environment_digest: str,
    producer_ref: str,
    verifier: Any,
    catalog: Any,
    broker: Any,
) -> Result[Any, Refusal]:
    del source, target, fixtures, isomorphism, relation_id, scope_digest
    del environment_digest, producer_ref, verifier, catalog, broker
    return kernel_retired(_LOCUS)


__all__ = ["replay_finite_equivalence", "verify_and_admit_finite_equivalence"]
