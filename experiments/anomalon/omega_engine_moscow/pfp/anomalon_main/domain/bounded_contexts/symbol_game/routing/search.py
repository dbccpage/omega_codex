"""Policy search solver and proposal generation for routing policies.

AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

from omega_engine_pfp.domain.entities.packet_envelope import (
    CandidateArtifactV1,
    PacketEnvelopeV2,
)
from omega_engine_pfp.domain.entities.problem import (
    DetectorCase,
    IdentityAdapter,
    RuntimeProblem,
)
from omega_engine_pfp.domain.entities.projection_receipt import (
    ProjectionReceipt,
    SolverManifest,
    SolverProposal,
)
from omega_engine_pfp.domain.shared_kernel.canonical import domain_digest

from .corpus import FrozenCorpus
from .projection import TERMINALIZER_ID, RoutingPolicyProjector
from .receipt import SelfImprovementReceipt
from .score import evaluate_policy, paired_promotion_rescore

if TYPE_CHECKING:
    from omega_engine_pfp.domain.entities.lab import OesosLab


@dataclass(frozen=True, slots=True)
class PolicySearchSolver:
    """Solver searching finite policy permutations over a frozen solver registry."""

    best_policy: tuple[str, ...]
    manifest: SolverManifest = SolverManifest(
        solver_id="routing-policy-exhaustive-search",
        families=("oesos_routing_policy",),
    )

    def propose(
        self,
        problem: RuntimeProblem,
        packet_state: Any,
        projection: ProjectionReceipt,
    ) -> SolverProposal | None:
        if tuple(packet_state) == self.best_policy:
            return None
        candidate = CandidateArtifactV1(
            packet_id=problem.envelope.packet_id,
            producer_id=self.manifest.solver_id,
            payload=self.best_policy,
            witness="complete-permutation-search-over-frozen-solver-registry",
            claimed_terminal="Exact",
        )
        return SolverProposal(
            state=self.best_policy,
            candidate=candidate,
            next_carrier_id=problem.adapter.target_carrier_id,
        )


def propose_routing_update(
    engine: OesosLab | Any,
    training: FrozenCorpus,
    held_out: FrozenCorpus,
    *,
    apply: bool = False,
) -> SelfImprovementReceipt:
    """Evaluate every finite routing permutation and packetize the best proposal."""
    from omega_engine_pfp.domain.entities.lab import OesosLab

    if apply and not engine.promotion_isolation_attested:
        findings = ",".join(engine.promotion_isolation_findings)
        raise ValueError(f"promotion isolation is not attested: {findings}")
    if apply and not engine.solver_registry_identity_valid():
        raise ValueError("promotion solver registry identity drift")

    solvers = engine.solvers
    initial_registry_hash = engine.solver_registry_hash
    if not solvers:
        raise ValueError("routing search requires at least one solver")
    if len(solvers) > 7:
        raise ValueError("policy permutation search is capped at seven solvers")
    training_ids = {problem.envelope.packet_id for problem in training.problems}
    held_out_ids = {problem.envelope.packet_id for problem in held_out.problems}
    if training_ids & held_out_ids:
        raise ValueError("training and held-out packet ids must be disjoint")
    solver_ids = tuple(solver.manifest.solver_id for solver in solvers)
    policies = tuple(itertools.permutations(solver_ids))
    scores = tuple(evaluate_policy(solvers, policy, training) for policy in policies)
    baseline_score = evaluate_policy(solvers, engine.policy, training)
    searched_best = min(scores, key=lambda score: score.selection_key)
    strict_improvement = searched_best.performance_key < baseline_score.performance_key
    best_score = searched_best if strict_improvement else baseline_score
    projector = RoutingPolicyProjector(
        solvers=solvers,
        corpus=training,
        baseline=baseline_score,
        target=best_score,
        solver_registry_hash=engine.solver_registry_hash,
        held_out_corpus_digest=held_out.digest,
    )
    duplicate_control = tuple(solver_ids[0] for _ in solver_ids)
    best_projection = projector.project(best_score.policy)
    duplicate_projection = projector.project(duplicate_control)
    payload = {
        "frozen_solver_registry": solver_ids,
        "solver_registry_hash": engine.solver_registry_hash,
        "training_corpus_digest": training.digest,
        "held_out_corpus_digest": held_out.digest,
        "terminalizer_id": TERMINALIZER_ID,
        "baseline_policy": engine.policy,
        "target_score": {
            "correct_terminal_count": best_score.correct_terminal_count,
            "false_terminal_count": best_score.false_terminal_count,
            "total_attempts": best_score.total_attempts,
        },
    }
    envelope = PacketEnvelopeV2(
        task_id=f"routing-policy:{training.corpus_id}",
        packet_family="oesos_routing_policy",
        carrier_id="routing-policy-v1",
        initial_state_hash=domain_digest("omega.oesos.native-state.v1", engine.policy),
        payload=payload,
        constraints=(
            "preserve frozen solver registry",
            "do not reduce externally labeled correct terminals",
            "do not increase false terminal proposals",
            "minimize matched-budget proposal attempts",
        ),
        protected_boundaries=(
            "policy:duplicate-solver",
            "policy:unknown-or-missing-solver",
            "policy:solved-regression",
            "policy:false-terminal-growth",
        ),
        step_budget=1,
        source_digest=domain_digest("omega.oesos.policy-source.v1", payload),
    )
    problem = RuntimeProblem(
        envelope=envelope,
        native_initial_state=engine.policy,
        projector=projector,
        adapter=IdentityAdapter("routing-policy-v1", "routing-policy-v1"),
        detector_cases=(
            DetectorCase(
                "best-observed-policy",
                best_score.policy,
                (),
                best_projection.control_digest,
            ),
            DetectorCase(
                "duplicate-policy-control",
                duplicate_control,
                duplicate_projection.active_ids,
                duplicate_projection.control_digest,
            ),
        ),
        primitive_difference="matched-budget policy score residual",
        zero_relation="no registry/regression/false-terminal/attempt residual",
        observer_id=projector.projector_id,
        witness_certificate=f"training-corpus:{training.digest}",
        protected_obstruction_ids=(
            "policy:duplicate-solver",
            "policy:unknown-or-missing-solver",
            "policy:solved-regression",
            "policy:false-terminal-growth",
        ),
    )
    policy_engine = OesosLab((PolicySearchSolver(best_score.policy),))
    packet_run = policy_engine.solve(problem)
    proposed_policy = (
        tuple(packet_run.final_native_state)
        if packet_run.locally_resolved
        else engine.policy
    )
    proposed_training = evaluate_policy(solvers, proposed_policy, training)
    held_out_baseline = evaluate_policy(solvers, engine.policy, held_out)
    held_out_proposed = evaluate_policy(solvers, proposed_policy, held_out)
    non_regression = (
        proposed_training.correct_terminal_count
        >= baseline_score.correct_terminal_count
        and proposed_training.false_terminal_count
        <= baseline_score.false_terminal_count
        and held_out_proposed.correct_terminal_count
        >= held_out_baseline.correct_terminal_count
        and held_out_proposed.false_terminal_count
        <= held_out_baseline.false_terminal_count
        and held_out_proposed.total_attempts <= held_out_baseline.total_attempts
    )
    promotion_rescore_passed = False
    if apply and packet_run.locally_resolved and strict_improvement:
        promotion_training_baseline, promotion_training_proposed = (
            paired_promotion_rescore(
                solvers,
                engine.policy,
                proposed_policy,
                training,
            )
        )
        promotion_held_out_baseline, promotion_held_out_proposed = (
            paired_promotion_rescore(
                solvers,
                engine.policy,
                proposed_policy,
                held_out,
            )
        )
        baseline_score = promotion_training_baseline
        proposed_training = promotion_training_proposed
        held_out_baseline = promotion_held_out_baseline
        held_out_proposed = promotion_held_out_proposed
        strict_improvement = (
            proposed_training.performance_key < baseline_score.performance_key
        )
        non_regression = (
            proposed_training.correct_terminal_count
            >= baseline_score.correct_terminal_count
            and proposed_training.false_terminal_count
            <= baseline_score.false_terminal_count
            and held_out_proposed.correct_terminal_count
            >= held_out_baseline.correct_terminal_count
            and held_out_proposed.false_terminal_count
            <= held_out_baseline.false_terminal_count
            and held_out_proposed.total_attempts <= held_out_baseline.total_attempts
        )
        promotion_rescore_passed = True
    applied = bool(
        apply
        and packet_run.locally_resolved
        and non_regression
        and strict_improvement
        and promotion_rescore_passed
    )
    if applied:
        if (
            engine.solver_registry_hash != initial_registry_hash
            or not engine.solver_registry_identity_valid()
        ):
            raise ValueError("promotion solver registry identity drift")
        engine._apply_verified_local_policy(
            proposed_policy,
            expected_registry_hash=initial_registry_hash,
        )
    return SelfImprovementReceipt(
        baseline_policy=baseline_score.policy,
        proposed_policy=proposed_policy,
        training_baseline=baseline_score,
        training_proposed=proposed_training,
        held_out_baseline=held_out_baseline,
        held_out_proposed=held_out_proposed,
        policy_packet_run=packet_run,
        non_regression_passed=non_regression,
        strict_improvement=strict_improvement,
        promotion_isolation_attested=engine.promotion_isolation_attested,
        promotion_rescore_passed=promotion_rescore_passed,
        applied_locally=applied,
    )
