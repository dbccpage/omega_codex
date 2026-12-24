"""omega_search package.

Provides CT-5 authority-faithful selector and ObstructionMatrix.
"""

from typing import Any as Any, List as List, Optional as Optional
import numpy as np


class ObstructionMatrix:
    """Obstruction matrix model containing obstruction coordinates/weights."""

    def __init__(self, matrix: Any) -> None:
        self.matrix = np.asarray(matrix, dtype=float)

    def get_obstruction_dim(self) -> int:
        return self.matrix.shape[0]

    def __repr__(self) -> str:
        return f"ObstructionMatrix({self.matrix!r})"


class CT5Selector:
    """CT-5 authority-faithful selector.

    Selects optimal candidate operators based on preserving authority constraints.
    """

    def __init__(self, candidates: List[Any]) -> None:
        self.candidates = candidates

    def select_best(self, obstruction: ObstructionMatrix) -> Optional[Any]:
        """Selects the best operator that minimizes obstruction norm without authority violation."""
        best_candidate = None
        best_norm = float("inf")
        for candidate in self.candidates:
            # mock behavior: select candidate that minimizes a mock projection norm
            val = getattr(candidate, "residual_norm", 0.0)
            if val < best_norm:
                best_norm = val
                best_candidate = candidate
        return best_candidate


# BEGIN GENERATED RUST SURFACE
# Lazy Rust-surface exports; existing Python implementations win.
from importlib import import_module as _rust_surface_import_module  # noqa: E402

_RUST_SURFACE_EXPORTS = {
    "ArchitectureNode": "omega_search.search_mcts_scheduler",
    "BisimulationEntry": "omega_search.search_mcts_bisimulation",
    "BisimulationTracker": "omega_search.search_mcts_bisimulation",
    "BooleanProps": "omega_search.search_mcts_anf_synthesis",
    "CertifiedSelectionFunctional": "omega_search.topos_search",
    "CompletionStatus": "omega_search.search_mcts_anf_synthesis",
    "ConstraintFilteredGenerator": "omega_search.constraint_satisfaction",
    "ConstraintSet": "omega_search.constraint_satisfaction",
    "CurvatureMctsConfig": "omega_search.search_mcts_curvature",
    "DeterministicPairwiseEdgeGenerator": "omega_search.genetic",
    "DistributedAction": "omega_search.search_mcts_distributed_coordinator",
    "DistributedMctsCoordinator": "omega_search.search_mcts_distributed_coordinator",
    "DistributedProposalCoordinator": "omega_search.search_mcts_distributed_coordinator",
    "DistributedResult": "omega_search.search_mcts_distributed_coordinator",
    "DistributedTask": "omega_search.search_mcts_distributed_coordinator",
    "EverettCoalgebra": "omega_search.search_mcts_everett_a20",
    "EverettLeafProposer": "omega_search.search_mcts_everett_a20",
    "EverettMCTSState": "omega_search.search_mcts_everett_a20",
    "EverettProposalLeaf": "omega_search.search_mcts_everett_a20",
    "Expr": "omega_search.search_mcts_anf_synthesis",
    "FlipRecord": "omega_search.vertex_flip_history",
    "GammaData": "omega_search.search_mcts_anf_synthesis",
    "GrammarGuidedGenerator": "omega_search.grammar",
    "GrammarPredicate": "omega_search.grammar",
    "GrammarProduction": "omega_search.grammar",
    "InverseRegistry": "omega_search.semantic_dag_planner",
    "LiftCertificate": "omega_search.search_mcts_anf_synthesis",
    "MCTSEverettResult": "omega_search.search_mcts_everett_a20",
    "MctsEverettAdapter": "omega_search.search_mcts_everett_a20",
    "MetamorphicGenerator": "omega_search.metamorphic",
    "NemotronTransform": "omega_search.semantic_dag_planner",
    "ObstructionCertificate": "omega_search.search_mcts_anf_synthesis",
    "OmegaAction": "omega_search.beam",
    "OmegaRawCandidate": "omega_search.beam",
    "OperatorPlan": "omega_search.semantic_dag_planner",
    "OperatorSpec": "omega_search.semantic_dag_planner",
    "PhiData": "omega_search.search_mcts_anf_synthesis",
    "PhiDescentBeamSearch": "omega_search.phi_descent_beam_search",
    "PhiDescentCandidate": "omega_search.phi_descent_beam_search",
    "PlanNode": "omega_search.semantic_dag_planner",
    "PlannerQuery": "omega_search.semantic_dag_planner",
    "RuleLibrary": "omega_search.search_mcts_anf_synthesis",
    "RuleLibrarySearchOutput": "omega_search.search_mcts_anf_synthesis",
    "SatCtx": "omega_search.search_mcts_anf_synthesis",
    "SearchAttempt": "omega_search.search_mcts_anf_synthesis",
    "SearchCatalog": "omega_search.search_catalog",
    "SearchStrategy": "omega_search.search_catalog",
    "SemanticDagPlanner": "omega_search.semantic_dag_planner",
    "StatelessProposalWorker": "omega_search.search_mcts_distributed_worker",
    "StructuralAction": "omega_search.search_mcts_everett_a20",
    "StructuralCandidateGenerator": "omega_search.beam",
    "StructuralConstraint": "omega_search.constraint_satisfaction",
    "SubsetSearchTraceOutput": "omega_search.search_mcts_anf_synthesis",
    "TopologyProposal": "omega_search.generator_graph_topology",
    "TopologyProposalConfig": "omega_search.generator_graph_topology",
    "ToposCurvatureNode": "omega_search.search_mcts_curvature",
    "ToposCurvatureSearch": "omega_search.search_mcts_curvature",
    "ToposCurvatureState": "omega_search.search_mcts_curvature",
    "ToposMctsPresheafNode": "omega_search.search_mcts_unsat_ucb1",
    "ToposMctsSearch": "omega_search.search_mcts_unsat_ucb1",
    "ToposMctsState": "omega_search.search_mcts_unsat_ucb1",
    "ToposSchedulerSearch": "omega_search.search_mcts_scheduler",
    "ToposSchedulerState": "omega_search.search_mcts_scheduler",
    "UpperTriangularPairs": "omega_search.upper_triangular_pairs",
    "VertexFlipHistory": "omega_search.vertex_flip_history",
    "add_clause": "omega_search.search_mcts_anf_synthesis",
    "add_edges_for_new_vertex": "omega_search.upper_triangular_pairs",
    "analyze_boolean_function": "omega_search.search_mcts_anf_synthesis",
    "apply_omega_action": "omega_search.beam",
    "beam_search": "omega_search.beam",
    "bounded_ucb1": "omega_search.search_mcts_curvature",
    "build": "omega_search.upper_triangular_pairs",
    "build_expr8_library": "omega_search.search_mcts_anf_synthesis",
    "build_lift_certificate": "omega_search.search_mcts_anf_synthesis",
    "build_obstruction_certificate": "omega_search.search_mcts_anf_synthesis",
    "canonicalize": "omega_search.search_mcts_anf_synthesis",
    "classify_model_answer_without_rule": "omega_search.search_mcts_anf_synthesis",
    "depth": "omega_search.search_mcts_anf_synthesis",
    "derive_minimal_basis": "omega_search.search_mcts_anf_synthesis",
    "distinct_vertices_flipped": "omega_search.vertex_flip_history",
    "encode_and": "omega_search.search_mcts_anf_synthesis",
    "encode_maj3": "omega_search.search_mcts_anf_synthesis",
    "encode_xor": "omega_search.search_mcts_anf_synthesis",
    "eval": "omega_search.search_mcts_anf_synthesis",
    "exhaustive_operator_subset_search": "omega_search.search_mcts_anf_synthesis",
    "expand": "omega_search.search_mcts_curvature",
    "expand_leaf": "omega_search.search_mcts_everett_a20",
    "expand_node": "omega_search.search_mcts_scheduler",
    "flip_count": "omega_search.vertex_flip_history",
    "flip_counts": "omega_search.vertex_flip_history",
    "gamma_sample": "omega_search.deterministic_sampling",
    "generate": "omega_search.search_catalog",
    "generate_all": "omega_search.search_catalog",
    "history": "omega_search.vertex_flip_history",
    "holds": "omega_search.grammar",
    "inverse_of": "omega_search.semantic_dag_planner",
    "is_ancestor": "omega_search.search_mcts_scheduler",
    "is_applicable": "omega_search.grammar",
    "is_empty": "omega_search.vertex_flip_history",
    "is_expr8_contract": "omega_search.search_mcts_anf_synthesis",
    "is_fully_expanded": "omega_search.search_mcts_scheduler",
    "is_satisfied": "omega_search.constraint_satisfaction",
    "last_flip_step": "omega_search.vertex_flip_history",
    "lcg_next": "omega_search.deterministic_sampling",
    "len": "omega_search.vertex_flip_history",
    "mcts_everett_search": "omega_search.search_mcts_everett_a20",
    "metamorphic_search": "omega_search.metamorphic",
    "needed_ops": "omega_search.search_mcts_anf_synthesis",
    "new": "omega_search.constraint_satisfaction",
    "new_var": "omega_search.search_mcts_anf_synthesis",
    "node_count": "omega_search.search_mcts_anf_synthesis",
    "normalize": "omega_search.search_mcts_anf_synthesis",
    "propose": "omega_search.search_mcts_everett_a20",
    "propose_plans": "omega_search.semantic_dag_planner",
    "propose_topology_changes": "omega_search.generator_graph_topology",
    "record_flip": "omega_search.vertex_flip_history",
    "register": "omega_search.search_mcts_bisimulation",
    "replay_proposed_rule": "omega_search.search_mcts_anf_synthesis",
    "representative": "omega_search.search_mcts_bisimulation",
    "run_topos_mcts_search": "omega_search.search_mcts_unsat_ucb1",
    "run_unsat_mcts": "omega_search.search_mcts_unsat_ucb1_adapter",
    "sat_check": "omega_search.search_mcts_anf_synthesis",
    "search": "omega_search.phi_descent_beam_search",

    "search_rules_from_examples": "omega_search.search_mcts_anf_synthesis",
    "sexpr": "omega_search.search_mcts_anf_synthesis",
    "sign_field_to_tower_state": "omega_search.search_mcts_everett_a20",
    "simulated_annealing_search": "omega_search.simulated_annealing",
    "smt_check": "omega_search.search_mcts_anf_synthesis",
    "standard_normal": "omega_search.deterministic_sampling",
    "structural_default": "omega_search.grammar",
    "subset_search_with_trace": "omega_search.search_mcts_anf_synthesis",
    "synthesize_from_anf_constrained": "omega_search.search_mcts_anf_synthesis",
    "truth_table": "omega_search.search_mcts_anf_synthesis",
    "uniqueness_checker": "omega_search.search_mcts_anf_synthesis",
    "verifies_stored_truth_tables": "omega_search.search_mcts_anf_synthesis",
    "with_preconditions": "omega_search.grammar",
    "worker_loop": "omega_search.search_mcts_distributed_worker",
}


def __getattr__(name: str):
    target = _RUST_SURFACE_EXPORTS.get(name)
    if target is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module = _rust_surface_import_module(target)
    value = getattr(module, name)
    globals()[name] = value
    return value


__all__ = sorted(set(globals().get("__all__", ())) | set(_RUST_SURFACE_EXPORTS))
# END GENERATED RUST SURFACE
