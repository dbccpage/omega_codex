"""Unit tests for the routing domain capability package.

AuthorityEffect: None.
Governing standards:
- Clean Architecture DDD Domain Purity
- Explicit boundaries for solvers, projectors, scoring, and hypotheses
"""

from __future__ import annotations

import unittest
from typing import Any

from omega_engine_pfp.domain.entities.packet_envelope import PacketEnvelopeV2
from omega_engine_pfp.domain.entities.problem import (
    IdentityAdapter,
    RuntimeProblem,
)
from omega_engine_pfp.domain.entities.projection_receipt import (
    SolverManifest,
)
from omega_engine_pfp.domain.routing import (
    TERMINALIZER_ID,
    FrozenCorpus,
    LearningPolicyV1,
    PolicyScore,
    PolicySearchSolver,
    RoutingHypothesis,
    RoutingPolicyProjector,
    SelfImprovementReceipt,
)
from omega_engine_pfp.domain.shared_kernel.canonical import domain_digest


class DummyProjector:
    projector_id: str = "dummy-projector-v1"
    config_digest: str = "dummy-config-digest"


class MockSolver:
    def __init__(self, solver_id: str) -> None:
        self.manifest = SolverManifest(
            solver_id=solver_id,
            families=("oesos_routing_policy",),
        )

    def propose(self, problem: Any, packet_state: Any, projection: Any) -> Any:
        return None


def _make_dummy_problem(packet_id: str) -> RuntimeProblem:
    envelope = PacketEnvelopeV2(
        task_id=f"task:{packet_id}",
        packet_family="oesos_routing_policy",
        carrier_id="routing-policy-v1",
        initial_state_hash=domain_digest("omega.oesos.native-state.v1", ("s1",)),
        payload={"dummy": True},
        constraints=(),
        protected_boundaries=(),
        step_budget=1,
        source_digest=domain_digest("omega.oesos.policy-source.v1", {"dummy": True}),
    )
    return RuntimeProblem(
        envelope=envelope,
        native_initial_state=("s1",),
        projector=DummyProjector(),
        adapter=IdentityAdapter("routing-policy-v1", "routing-policy-v1"),
        detector_cases=(),
        primitive_difference="",
        zero_relation="",
        observer_id="test_observer",
        witness_certificate="",
        protected_obstruction_ids=(),
    )


class TestFrozenCorpus(unittest.TestCase):
    """Test FrozenCorpus value object invariants and methods."""

    def test_valid_corpus_creation(self) -> None:
        p1 = _make_dummy_problem("p1")
        p2 = _make_dummy_problem("p2")
        corpus = FrozenCorpus(
            corpus_id="c_001",
            problems=(p1, p2),
            expected_terminal_statuses=("Exact", "Refused"),
        )
        self.assertEqual(corpus.corpus_id, "c_001")
        self.assertEqual(len(corpus.problems), 2)
        self.assertEqual(len(corpus.digest), 64)

    def test_corpus_mismatched_labels_rejected(self) -> None:
        p1 = _make_dummy_problem("p1")
        with self.assertRaises(ValueError) as ctx:
            FrozenCorpus(
                corpus_id="c_bad",
                problems=(p1,),
                expected_terminal_statuses=("Exact", "Refused"),
            )
        self.assertIn("one external label per problem", str(ctx.exception))

    def test_corpus_duplicate_packet_ids_rejected(self) -> None:
        p1 = _make_dummy_problem("duplicate_id")
        p2 = _make_dummy_problem("duplicate_id")
        with self.assertRaises(ValueError) as ctx:
            FrozenCorpus(
                corpus_id="c_dup",
                problems=(p1, p2),
                expected_terminal_statuses=("Exact", "Exact"),
            )
        self.assertIn("packet ids must be unique", str(ctx.exception))

    def test_corpus_create_factory(self) -> None:
        corpus = FrozenCorpus.create(
            corpus_id="c_factory",
            corpus_sha256="abc123sha",
            sample_ids=["s1", "s2"],
        )
        self.assertEqual(corpus.corpus_id, "c_factory")
        self.assertEqual(corpus.sample_ids, ("s1", "s2"))
        d = corpus.to_dict()
        self.assertEqual(d["corpus_id"], "c_factory")
        self.assertEqual(d["sample_ids"], ["s1", "s2"])


class TestPolicyScore(unittest.TestCase):
    """Test PolicyScore performance and selection keys."""

    def test_score_ranking_and_keys(self) -> None:
        score1 = PolicyScore(
            policy=("s1", "s2"),
            correct_terminal_count=5,
            false_terminal_count=0,
            total_attempts=10,
        )
        score2 = PolicyScore(
            policy=("s2", "s1"),
            correct_terminal_count=4,
            false_terminal_count=1,
            total_attempts=12,
        )
        # Higher correct terminal count should rank before lower
        self.assertLess(score1.performance_key, score2.performance_key)
        self.assertEqual(score1.performance_key, (-5, 0, 10))
        self.assertEqual(score1.selection_key, (-5, 0, 10, ("s1", "s2")))

    def test_score_factory_and_dict(self) -> None:
        score = PolicyScore.create(
            policy_id="pol_1",
            corpus_id="corp_1",
            success_rate=0.95,
            average_residual_drop=0.8,
            efficiency=0.9,
        )
        self.assertEqual(score.policy_id, "pol_1")
        d = score.to_dict()
        self.assertEqual(d["success_rate"], 0.95)


class TestRoutingHypothesis(unittest.TestCase):
    """Test RoutingHypothesis value object."""

    def test_hypothesis_creation_and_alias(self) -> None:
        hyp = RoutingHypothesis.create(
            hypothesis_id="hyp_001",
            target_regime="exact_integer",
            routing_weights={"solver_a": 0.7, "solver_b": 0.3},
            predicted_efficiency=0.85,
        )
        self.assertEqual(hyp.hypothesis_id, "hyp_001")
        self.assertEqual(hyp.routing_weights["solver_a"], 0.7)
        self.assertIs(LearningPolicyV1, RoutingHypothesis)

        d = hyp.to_dict()
        self.assertEqual(d["hypothesis_id"], "hyp_001")
        self.assertEqual(d["predicted_efficiency"], 0.85)


class TestRoutingPolicyProjector(unittest.TestCase):
    """Test RoutingPolicyProjector obstruction detection and validation."""

    def setUp(self) -> None:
        self.s1 = MockSolver(solver_id="s1")
        self.s2 = MockSolver(solver_id="s2")
        self.corpus = FrozenCorpus(corpus_id="train_corp")
        self.baseline = PolicyScore(policy=("s1", "s2"))
        self.target = PolicyScore(policy=("s2", "s1"))
        self.projector = RoutingPolicyProjector(
            solvers=(self.s1, self.s2),
            corpus=self.corpus,
            baseline=self.baseline,
            target=self.target,
            solver_registry_hash="hash123",
            held_out_corpus_digest="held_out_sha",
        )

    def test_projector_properties(self) -> None:
        self.assertEqual(self.projector.solver_ids, ("s1", "s2"))
        self.assertEqual(len(self.projector.config_digest), 64)
        self.assertEqual(TERMINALIZER_ID, "routing-policy-terminalizer-v1")

    def test_project_detects_duplicate_solver(self) -> None:
        receipt = self.projector.project(("s1", "s1"))
        ob_ids = [ob.obstruction_id for ob in receipt.obstructions]
        self.assertIn("policy:duplicate-solver", ob_ids)

    def test_project_detects_missing_solver(self) -> None:
        receipt = self.projector.project(("s1", "unknown_solver"))
        ob_ids = [ob.obstruction_id for ob in receipt.obstructions]
        self.assertIn("policy:unknown-or-missing-solver", ob_ids)

    def test_verify_retraction(self) -> None:
        # Matches target policy ("s2", "s1") and solver_id
        valid_retraction = self.projector.verify_retraction(
            solver_id="routing-policy-exhaustive-search",
            before_state=("s1", "s2"),
            after_state=("s2", "s1"),
        )
        self.assertTrue(valid_retraction)

        wrong_solver = self.projector.verify_retraction(
            solver_id="wrong-solver",
            before_state=("s1", "s2"),
            after_state=("s2", "s1"),
        )
        self.assertFalse(wrong_solver)


class TestPolicySearchSolver(unittest.TestCase):
    """Test PolicySearchSolver proposal generation."""

    def test_propose_returns_proposal_when_state_differs(self) -> None:
        solver = PolicySearchSolver(best_policy=("s2", "s1"))
        problem = _make_dummy_problem("prob_search")
        proposal = solver.propose(problem, packet_state=("s1", "s2"), projection=None)  # type: ignore[arg-type]
        self.assertIsNotNone(proposal)
        self.assertEqual(proposal.state, ("s2", "s1"))

    def test_propose_returns_none_when_state_already_best(self) -> None:
        solver = PolicySearchSolver(best_policy=("s2", "s1"))
        problem = _make_dummy_problem("prob_search")
        proposal = solver.propose(problem, packet_state=("s2", "s1"), projection=None)  # type: ignore[arg-type]
        self.assertIsNone(proposal)


class TestSelfImprovementReceipt(unittest.TestCase):
    """Test SelfImprovementReceipt construction and properties."""

    def test_receipt_construction(self) -> None:
        score_a = PolicyScore(policy=("s1", "s2"), correct_terminal_count=8, total_attempts=10)
        score_b = PolicyScore(policy=("s2", "s1"), correct_terminal_count=9, total_attempts=10)
        receipt = SelfImprovementReceipt(
            baseline_policy=("s1", "s2"),
            proposed_policy=("s2", "s1"),
            training_baseline=score_a,
            training_proposed=score_b,
            held_out_baseline=score_a,
            held_out_proposed=score_b,
            policy_packet_run=None,
            non_regression_passed=True,
            strict_improvement=True,
            promotion_isolation_attested=True,
            promotion_rescore_passed=True,
            applied_locally=True,
        )
        self.assertEqual(receipt.baseline_policy, ("s1", "s2"))
        self.assertEqual(receipt.proposed_policy, ("s2", "s1"))
        self.assertEqual(receipt.training_baseline, score_a)
        self.assertEqual(receipt.training_proposed, score_b)
        self.assertTrue(receipt.strict_improvement)
        self.assertTrue(receipt.applied_locally)
        self.assertEqual(receipt.authority_effect, "None")


class TestBackwardCompatibilityReexports(unittest.TestCase):
    """Test that omega_engine_pfp.domain.aggregates.learning_policy maintains full parity."""

    def test_reexports_match(self) -> None:
        import omega_engine_pfp.domain.aggregates.learning_policy as legacy
        import omega_engine_pfp.domain.routing as canonical

        self.assertIs(legacy.FrozenCorpus, canonical.FrozenCorpus)
        self.assertIs(legacy.PolicyScore, canonical.PolicyScore)
        self.assertIs(legacy.PolicySearchSolver, canonical.PolicySearchSolver)
        self.assertIs(legacy.RoutingHypothesis, canonical.RoutingHypothesis)
        self.assertIs(legacy.RoutingPolicyProjector, canonical.RoutingPolicyProjector)
        self.assertIs(legacy.SelfImprovementReceipt, canonical.SelfImprovementReceipt)
        self.assertIs(legacy.evaluate_policy, canonical.evaluate_policy)
        self.assertIs(legacy.paired_promotion_rescore, canonical.paired_promotion_rescore)
        self.assertIs(legacy.propose_routing_update, canonical.propose_routing_update)
        self.assertEqual(legacy.TERMINALIZER_ID, canonical.TERMINALIZER_ID)


if __name__ == "__main__":
    unittest.main()
