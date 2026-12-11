"""Discrete coboundary scoring: a thin boundary over the native engine.

Every norm, drop, cost, efficiency and ranking is computed by the Rust
`scoring_frontier` actions (`score_discrete_proposal`, `score_cochain_proposal`,
`rank_candidate_proposals`, `rank_scored_candidates`). This module only shapes
the wire and decodes the result; it computes no score. The float helpers that
used to live here (`l1_float`, `mass_from_magnitudes`, `residual_drop_*`, and a
Python `EvaluateCoboundaryScoreUseCase`) had no production caller and were
removed; their exact Rust counterparts stay in `scoring_frontier.rs`.

AuthorityEffect: None (const).
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping, Sequence

from ..domain.aggregates.llm_turn_run_root import (
    OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    REFUSAL_CONSEQUENTIAL_WITHOUT_PACKET,
    REFUSAL_MARKDOWN_CLAIM_INJECTION,
    REFUSAL_MODEL_VERDICT_UNTRUSTED,
    REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY,
    REFUSAL_PROSE_PROMPT_REFUSED,
    REFUSAL_REFUSAL_ERASURE,
    REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN,
)
from ..domain.entities.coboundary_score import (
    CandidateProposal,
    CoboundaryScoreResult,
)
from ..domain.ports.scoring_port import ScoringPort, get_default_scoring_port
from ..domain.shared_kernel.exact import Exact, NotExactError, coerce_exact, to_canonical_string

REFUSAL_AUTHORITY_NON_NONE = "AUTHORITY_EFFECT_NON_NONE"
REFUSAL_EXACT_WITHOUT_DUAL_WITNESS = "EXACT_WITHOUT_DUAL_WITNESS"
# The omega cochain arrived carrying a value that is not an exact rational.
# There is no exact residual to report, so the score refuses instead of
# converting at the boundary.
REFUSAL_INEXACT_COCHAIN = "INEXACT_COCHAIN"

KILL_CONDITION_MAP: dict[str, str] = {
    "F-01_inherited_meaning": REFUSAL_PROSE_PROMPT_REFUSED,
    "F-02_syntax_implies_semantic": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "F-03_untested_equality": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "F-04_ontology_smuggling": REFUSAL_PROSE_PROMPT_REFUSED,
    "F-05_silent_quotient": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "F-06_ungrounded_extension": REFUSAL_CONSEQUENTIAL_WITHOUT_PACKET,
    "F-07_phantom_convergence": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "F-08_scope_creep_as_progress": REFUSAL_CONSEQUENTIAL_WITHOUT_PACKET,
    "F-09_authority_from_model_output": REFUSAL_MODEL_VERDICT_UNTRUSTED,
    "F-10_refusal_erasure": REFUSAL_REFUSAL_ERASURE,
    "F-11_answer_shaped_prompting": REFUSAL_CONSEQUENTIAL_WITHOUT_PACKET,
    "F-12_model_output_implies_execution": REFUSAL_MODEL_VERDICT_UNTRUSTED,
    "F-13_receipt_without_evidence": REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY,
    "F-14_markdown_claim_injection": REFUSAL_MARKDOWN_CLAIM_INJECTION,
    "F-15_verified_proposal_forbidden": REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN,
    "F-16_exact_without_dual_witness": REFUSAL_EXACT_WITHOUT_DUAL_WITNESS,
    "F-17_coverage_as_proof": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "F-18_lean_toy_as_mechanized": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "F-19_continuum_from_finite": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "F-20_authority_promotion": REFUSAL_AUTHORITY_NON_NONE,
    "SYNTAX_VALID_IMPLIES_SEMANTIC_TRUE": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "MODEL_OUTPUT_IMPLIES_EXECUTION": REFUSAL_MODEL_VERDICT_UNTRUSTED,
    "AUTHORITY_PROMOTION": REFUSAL_AUTHORITY_NON_NONE,
    "RECEIPT_WITHOUT_REPLAYABLE_EVIDENCE": REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY,
    "NO_TEST_IMPLIES_PROVED_SAME": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "ADMITTED_WHOLE_IMPLIES_DECOMPOSITION": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "CONTINUUM_FROM_FINITE": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "SYNTHETIC_CURVE": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "LEAN_TOY_AS_MECHANIZED": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "COVERAGE_AS_PROOF": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
    "DUAL_WITNESS_MISSING": REFUSAL_EXACT_WITHOUT_DUAL_WITNESS,
    "ONTOLOGY_SMUGGLING": REFUSAL_PROSE_PROMPT_REFUSED,
    "MARKDOWN_CLAIM_INJECTION": REFUSAL_MARKDOWN_CLAIM_INJECTION,
    "REFUSAL_ERASURE": REFUSAL_REFUSAL_ERASURE,
    "VERIFIED_PROPOSAL_FORBIDDEN": REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN,
    "FORCED_A_FROM_EMPTY_REGIME": REFUSAL_PROSE_PROMPT_REFUSED,
    "ONE_RULE_BUNDLES_UNDECLARED_PRIMITIVES": OBSTRUCTION_CLAIM_EVALUATOR_REQUIRED,
}

REGISTERED_KILL_CONDITIONS = frozenset(KILL_CONDITION_MAP)


def _illegal_score(
    proposal: CandidateProposal,
    prior_norm: int | Fraction,
    refusal_reason: str,
) -> CoboundaryScoreResult:
    norm = Fraction(prior_norm)
    cost = coerce_exact(proposal.structural_cost, field="structural_cost")
    return CoboundaryScoreResult(
        proposal_id=proposal.proposal_id,
        prior_residual_norm=norm,
        post_residual_norm=norm,
        residual_drop=Fraction(0),
        structural_cost=cost,
        normalized_efficiency=None,
        is_legal=False,
        refusal_reason=refusal_reason,
    )


def _proposal_wire(proposal: CandidateProposal) -> dict[str, Any]:
    return {
        "proposal_id": proposal.proposal_id,
        "repaired_obstruction_ids": list(proposal.repaired_obstruction_ids),
        "cochain_delta": [
            [key, to_canonical_string(value)] for key, value in proposal.cochain_delta
        ],
        "structural_cost": to_canonical_string(proposal.structural_cost),
        "kill_triggers": list(proposal.kill_triggers),
        "admitted_constructors_used": list(proposal.admitted_constructors_used),
        "dual_witness_ref": proposal.dual_witness_ref,
        "authority_effect": proposal.authority_effect,
    }


def _policy(
    known_kill_conditions: Mapping[str, str] | None,
    admitted_constructors: Sequence[str] | set[str] | frozenset[str] | None,
) -> dict[str, Any]:
    return {
        "known_kill_conditions": dict(
            KILL_CONDITION_MAP if known_kill_conditions is None else known_kill_conditions
        ),
        "admitted_constructors": sorted(admitted_constructors)
        if admitted_constructors is not None
        else None,
    }


def score_discrete_proposal(
    current_obstruction_ids: Sequence[str] | set[str] | frozenset[str],
    proposal: CandidateProposal,
    *,
    known_kill_conditions: Mapping[str, str] | None = None,
    admitted_constructors: frozenset[str] | set[str] | Sequence[str] | None = None,
    scoring_port: ScoringPort | None = None,
) -> CoboundaryScoreResult:
    port = scoring_port or get_default_scoring_port()
    result = port.invoke_scoring(
        "score_discrete_proposal",
        {
            "obstructions": sorted(set(current_obstruction_ids)),
            "proposal": _proposal_wire(proposal),
            **_policy(known_kill_conditions, admitted_constructors),
        },
    )
    return CoboundaryScoreResult.from_dict(result)


def score_cochain_proposal(
    omega_cochain: Mapping[str, Exact | int | str],
    proposal: CandidateProposal,
    *,
    known_kill_conditions: Mapping[str, str] | None = None,
    admitted_constructors: frozenset[str] | set[str] | Sequence[str] | None = None,
    scoring_port: ScoringPort | None = None,
) -> CoboundaryScoreResult:
    # Boundary normalization only; Rust owns every norm, subtraction and comparison.
    try:
        wire = {
            key: to_canonical_string(coerce_exact(value, field=f"omega_cochain[{key!r}]"))
            for key, value in omega_cochain.items()
        }
    except NotExactError as exc:
        return _illegal_score(proposal, Fraction(0), f"{REFUSAL_INEXACT_COCHAIN}: {exc}")
    port = scoring_port or get_default_scoring_port()
    result = port.invoke_scoring(
        "score_cochain_proposal",
        {
            "omega_cochain": wire,
            "proposal": _proposal_wire(proposal),
            **_policy(known_kill_conditions, admitted_constructors),
        },
    )
    return CoboundaryScoreResult.from_dict(result)


def rank_candidate_proposals(
    *args: Any, scoring_port: ScoringPort | None = None, **kwargs: Any
) -> list[CoboundaryScoreResult]:
    port = scoring_port or get_default_scoring_port()
    if len(args) == 1 and isinstance(args[0], Sequence):
        if kwargs:
            raise TypeError("rank of existing scores accepts no proposal policy")
        action = "rank_scored_candidates"
        payload = {"scores": [result.to_dict() for result in args[0]]}
        for score in payload["scores"]:
            for field in ("schema_version", "family", "authority_effect"):
                score.pop(field)
    elif len(args) == 2:
        action = "rank_candidate_proposals"
        payload = {
            "obstructions": sorted(set(args[0])),
            "proposals": [_proposal_wire(proposal) for proposal in args[1]],
            **_policy(
                kwargs.pop("known_kill_conditions", None), kwargs.pop("admitted_constructors", None)
            ),
        }
        if kwargs:
            raise TypeError(f"Unexpected ranking options: {sorted(kwargs)}")
    else:
        raise TypeError("Invalid arguments for rank_candidate_proposals")
    return [
        CoboundaryScoreResult.from_dict(result) for result in port.invoke_scoring(action, payload)
    ]


__all__ = [
    "KILL_CONDITION_MAP",
    "REGISTERED_KILL_CONDITIONS",
    "rank_candidate_proposals",
    "score_cochain_proposal",
    "score_discrete_proposal",
]
