"""Admission self-judge detector domain logic (STORY-034-003).

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (STORY-034-003)
Claim: urn:omega:operations:cicd:self_judge_admission:v1
Scope fence: Pure domain self-judge path intersection check; creates no execution authority.
"""

from __future__ import annotations

from collections.abc import Iterable

DEFAULT_EVALUATOR_DEPENDENCY_PATHS: frozenset[str] = frozenset(
    {
        "anomalon/omega_engine/operations/domain/packet_gate.py",
        "anomalon/omega_engine/operations/domain/evaluation.py",
        "anomalon/omega_engine/operations/domain/gate_truth.yaml",
        "scripts/local_ci.py",
        ".githooks/c2s2_pilot_contract_gate.ps1",
    }
)


def detect_self_judge_admission(
    mutated_paths: Iterable[str],
    evaluator_dependency_paths: Iterable[str] | None = None,
) -> tuple[bool, str]:
    """Detect if packet mutates any evaluator or gate logic it relies on for admission."""
    if evaluator_dependency_paths is None:
        eval_set: set[str] | frozenset[str] = DEFAULT_EVALUATOR_DEPENDENCY_PATHS
    else:
        eval_set = set(evaluator_dependency_paths)

    normalized_mutated = [p.replace("\\", "/") for p in mutated_paths]

    hits = [p for p in normalized_mutated if p in eval_set]
    if hits:
        return True, f"SELF_JUDGE_DETECTED:{hits[0]}"

    return False, "CLEAN"
