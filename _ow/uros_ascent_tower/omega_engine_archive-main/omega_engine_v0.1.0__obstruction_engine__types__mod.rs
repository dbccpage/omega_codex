pub mod cycle_lift_result;
pub mod cycle_lift_spec;
pub mod finite_poset_graph;
pub mod hodge_structs;
pub mod incidence_matrix;
pub mod lattice_region;
pub mod meta_00_selection;
pub mod node_id;
pub mod obstruction;
pub mod operator_signature;
pub mod safe_step_result;
pub mod solver_config;
pub mod solver_error;
pub mod topology;
pub mod trace_artifact_id;
pub mod trace_config;
pub mod trace_paths;
pub use topology::Topology;
pub mod section;
pub mod two_cell_complex;
pub use finite_poset_graph::{FinitePosetGraph, FinitePosetGraphError};
pub use obstruction::{Obstruction, ObstructionError};
pub use section::Section;
pub use two_cell_complex::{TwoCell, TwoCellComplex};
pub mod presheaf_simplex;
pub use presheaf_simplex::PresheafSimplex;
pub mod chain0;
pub mod chain1;
pub mod chain2;
pub mod cochain;
pub mod cocycle;
pub mod cycle;
pub mod sheaf_cohomology_result;
pub mod sheaf_cohomology_types;
pub mod sheaf_edge;
pub use chain0::Chain0;
pub use chain1::Chain1;
pub use chain2::Chain2;
pub use cochain::{Cochain0, Cochain1, Cochain2};
pub use cocycle::Cocycle1;
pub use cycle::{Cycle1, CycleError};
pub mod simplicial_complex_2;
pub use simplicial_complex_2::SimplicialComplex2;
pub mod architecture_loop;
pub mod trace_step;
pub use architecture_loop::ArchitectureLoop;
pub mod causal_trace;
pub use causal_trace::{is_allowed_successor, validate_causal_trace, CausalStageKind};
pub mod coboundary_matrix;
pub use coboundary_matrix::{CoboundaryEntry, CoboundaryMatrix, TypedEdge};
pub mod discrete_bundle;
pub mod discrete_fields;
pub mod index_build_error;
pub mod mcts_scheduler;
pub mod nemotron_problem;
pub use mcts_scheduler::{CoinductiveSignature, TowerState};
pub mod category_base;
pub mod category_errors;
pub use category_base::{Mor as NamedMor, MorName, Obj as NamedObj, ObjName};
pub mod alternating_projection_dtos;
pub mod analysis_kernel;
pub mod density_matrix;
pub mod everett_dag_state;
pub mod expr;
pub mod failure_lambda;
pub mod failure_operator;
pub mod failure_reducer;
pub mod failure_transform;
pub mod fragment_delta;
pub mod fragment_importance;
pub mod general_relativity;
pub mod gf2;
pub mod integral_test;
pub mod lanczos_types;
pub mod lift_primitive;
pub mod math_notation;
pub mod observer;
pub mod operator;
pub mod operator_metadata;
pub mod packed_hermitian;
pub mod physics_domain;
pub mod power_series;
pub mod precubical_cell;
pub mod precubical_complex;
pub mod reasoning_kernel;
pub mod reasoning_topology;
pub mod tree_types;
pub mod universal_kernel;
pub use precubical_cell::PrecubicalCell;
pub use precubical_complex::PrecubicalComplex;
pub use reasoning_kernel::{
    ReasoningAnswer, ReasoningDomain, ReasoningFrame, ReasoningOperatorCall, ReasoningProblem,
};
pub use universal_kernel::{
    BoundaryFace, CoherenceWord, FiniteCategorySpec, FiniteMorphismSpec, IndexedFamilySpec,
    KanExtensionInput, KanExtensionResult, LawvereTerm, LawvereValue, SimplexSpec,
    SimplicialBoundary, SimplicialMapInput, SimplicialMapResult, TotalCategorySpec, YonedaProfile,
};
pub mod proof_state;
pub use proof_state::{Goal, MathObject, MathObjectKind, Permutation, ProofState};
pub mod algebraic_lift_result;
pub mod category;
pub mod finite_causal_poset;
pub mod hypothesis;
pub mod ir;
pub mod ir_node;
pub mod literal_kind;
pub mod monoidal_types;
pub mod morphism_id;
pub mod nat_trans;
pub mod operad;
pub mod sign_graph_types;
pub mod sign_topology;
pub mod sign_value;
pub mod string_topology;
pub mod tensor;
pub mod zero_sum_types;
pub use crate::obstruction_engine::diagnostics::categorical_lift::{
    AdjunctionInfo, CategoricalLiftResult, FunctorType, NaturalTransformationInfo,
};
pub mod calculus_types;
pub mod linear_algebra_types;

pub use crate::obstruction_engine::observables::topology_lift::TopologicalLiftResult;
pub use algebraic_lift_result::{
    AlgebraicIdentity, AlgebraicLiftResult, AlgebraicStructure, AlgebraicType, OperationSignature,
    Term,
};
pub use analysis_kernel::{
    AlternatingSeriesInput, AlternatingSeriesResult, DerivativeSamples1D, GrowthOrder,
    JacobianMatrix, ScalarFieldJet, ScalarFieldJetInput, ScalarSamples1D, SeriesComparisonInput,
    SeriesComparisonResult, VectorFieldJetInput,
};
pub use monoidal_types::{GradedMor, GradedOb, Parity, ProdMor, ProdOb, VecMor, VecOb};
pub use morphism_id::MorphismId;
pub use nat_trans::NatTrans;
pub use operad::{LocalObs, Region};
pub use packed_hermitian::{PackedHermitian, PackedHermitianError};
pub use sign_value::{SignValue, SignValueError};
pub mod epistemic_sieve;
pub use epistemic_sieve::TrapDetector;
pub mod fredholm_index;
pub mod sign_cancellation;
pub mod symplectic_witnesses;

pub mod infinity_groupoid;
pub mod quantum_types;
pub mod quip_trace;
pub mod sbe_config;
pub mod sbe_obstruction;
pub mod sbe_state;
pub mod simplicial_complex;

// Backward-compatible re-export shims so existing `types::quip::quantum_types`
// and `types::sbe::obstruction` paths continue to resolve.
pub mod quip {
    pub use super::quantum_types;
    pub use super::quip_trace;
}
pub mod sbe {
    pub use super::sbe_config as config;
    pub use super::sbe_obstruction as obstruction;
    pub use super::sbe_state as state;
}
pub mod coherence_structures;
pub mod coherence_world;

pub mod dirichlet_state;
pub mod dirichlet_error;
