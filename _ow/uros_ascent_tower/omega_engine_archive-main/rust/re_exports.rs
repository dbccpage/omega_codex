// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_domain__re_exports.rs bytes=4314 sha256=9e46dab5252a2bfc83f26e18a683d2f5c8f5ebea8024a75d058161e7550ef7c8
//! Consolidated re-exports for oe_domain layer.
//!
//! Groups tower lambda shims by source: L029 (Homological Algebra),
//! L084 (Internal Logic), L096 (Type Systems), L161 (Structured Categories).

// --- L029: Homological Algebra ---

pub mod omega_engine_k1_invariant {
    pub use crate::ascent::algebra::lambdas::l028::invariant::*;
}
pub mod omega_engine_mcts {
    pub use crate::ascent::engine::reasoning::mcts::*;
}
pub mod omega_engine_proof_mcts {
    pub use crate::ascent::engine::reasoning::proof_mcts::*;
}
pub mod proof_state {
    pub use crate::ascent::engine::reasoning::proof_state::*;
}
pub mod propagator {
    pub use crate::ascent::lambdas::l028::propagator::*;
}
pub mod reasoning_category {
    /// Formally describes the category structure of reasoning:
    /// objects = reasoning states, morphisms = inference steps.
    /// This is Ontology, not an Engine — it defines what the reasoning IS,
    /// not the search strategy used to compose it.
    pub use crate::ascent::theory::ontology::reasoning_category::*;
}
pub mod reasoning_graph {
    pub use crate::ascent::engine::reasoning::reasoning_graph::*;
}
pub mod omega_engine_toc {
    pub use crate::omega_engine::oe_infrastructure::toc_engine::*;
}
pub mod topological_reasoning_map {
    pub use crate::ascent::engine::reasoning::topological_reasoning_map::*;
}
pub mod omega_engine_lefschetz_thimble {
    pub use crate::ascent::lambdas::l023::lefschetz_thimble::*;
}
pub mod omega_engine_coboundary {
    pub use crate::ascent::lambdas::l028::coboundary::*;
}

// --- L084: Type Verification (relocated by audit) ---
// Engine files → engine/pipeline/
pub mod omega_engine_curator {
    pub use crate::ascent::engine::pipeline::acceptance_gate::*;
}
pub mod constructor_verdict {
    pub use crate::ascent::theory::metas::meta_18::constructor_verdict::*;
}
pub mod derived_verdict {
    pub use crate::ascent::theory::metas::meta_32::derived_verdict::*;
}
pub mod omega_engine_domain_rules {
    pub use crate::ascent::theory::metas::meta_09::domain_rules::*;
}
pub mod omega_engine_sieve {
    pub use crate::ascent::engine::pipeline::epistemic_sieve::*;
}
pub mod omega_engine_thermodynamic_gate {
    pub use crate::ascent::engine::pipeline::thermodynamic_gate::*;
}

// --- L096: Type Systems ---

pub mod omega_engine_physics {
    pub use crate::ascent::lambdas::l096::physics_domain::*;
}

// --- L161: Structured Categories ---

pub mod agent_functor {
    pub use crate::ascent::lambdas::l161::agent_functor::*;
}
pub mod agent_parser {
    pub use crate::ascent::lambdas::l161::agent_parser::*;
}
pub mod dsl_gen {
    pub use crate::ascent::lambdas::l161::dsl_gen::*;
}
pub mod family_category {
    pub use crate::ascent::lambdas::l161::family_category::*;
}
pub mod family_parser {
    pub use crate::ascent::lambdas::l161::family_parser::*;
}
pub mod omega_engine_fitness {
    pub use crate::ascent::lambdas::l161::fitness::*;
}
pub mod omega_engine_forge {
    pub use crate::ascent::lambdas::l161::forge::*;
}
pub mod omega_engine_genealogy {
    pub use crate::ascent::lambdas::l161::genealogy::*;
}
pub mod iterative_drop {
    pub use crate::ascent::lambdas::l161::iterative_drop::*;
}
pub mod registry {
    pub use crate::ascent::lambdas::l161::lambda_registry::*;
}
pub mod lean4_bridge {
    pub use crate::ascent::lambdas::l161::lean4_bridge::*;
}
pub mod manifest {
    pub use crate::ascent::lambdas::l161::manifest::*;
}
pub mod meta_skill_nat_trans {
    pub use crate::ascent::lambdas::l161::meta_skill_nat_trans::*;
}
pub mod morphism_dsl {
    pub use crate::ascent::lambdas::l161::morphism_dsl::*;
}
pub mod morphism_registry {
    pub use crate::ascent::lambdas::l161::morphism_registry::*;
}
pub mod omega_engine_morphism {
    pub use crate::ascent::lambdas::l161::prompt_morphism::*;
}
pub mod session {
    pub use crate::ascent::lambdas::l161::session::*;
}
pub mod skill_representation {
    pub use crate::ascent::lambdas::l161::skill_representation::*;
}
pub mod omega_engine_solve_router {
    pub use crate::ascent::lambdas::l161::solve_router::*;
}
pub mod unified_registry {
    pub use crate::ascent::lambdas::l161::unified_registry::*;
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_domain__re_exports.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_application__re_exports.rs bytes=2346 sha256=3f46da69cb485923e81febab8f875197d62030bd7f3a207bf6f61018827f4d64
//! Consolidated re-exports for oe_application layer.
//!
//! Groups tower lambda shims by source: L108 (Self-Audit / Autopoietic).
//! Canonical paths updated by Phase 1 Location Repair.

// --- L108: Self-Audit / Autopoietic (canonical: ascent/algebra/lambdas/l108/) ---

pub mod omega_engine_antibody_system {
    pub use crate::ascent::algebra::lambdas::l108::antibody_system::*;
}
pub mod omega_engine_crystallizer {
    pub use crate::ascent::algebra::lambdas::l108::crystallizer::*;
}
pub mod omega_engine_diamond_audit {
    pub use crate::ascent::algebra::lambdas::l108::diamond_audit::*;
}
pub mod omega_engine_epistemic_immune {
    pub use crate::ascent::algebra::lambdas::l108::epistemic_immune::*;
}
pub mod omega_engine_bezdomny {
    pub use crate::ascent::algebra::lambdas::l108::bezdomny::*;
}
pub mod omega_engine_hamiltonian_antibody {
    pub use crate::ascent::algebra::lambdas::l108::hamiltonian_antibody::*;
}
pub mod omega_engine_abadonna {
    pub use crate::ascent::algebra::lambdas::l108::autopoietic_builder::*;
}
pub mod omega_engine_immune {
    pub use crate::ascent::algebra::lambdas::l108::immune::*;
}
pub mod omega_engine_obstruction_map {
    pub use crate::ascent::algebra::lambdas::l108::obstruction_map::*;
}
pub mod omega_engine_omphalos {
    pub use crate::ascent::engine::pontius_pilate::*;
}
pub mod lambda_discovery {
    pub use crate::ascent::algebra::lambdas::l108::lambda_discovery::*;
}
pub mod lambda_sandbox {
    pub use crate::ascent::algebra::lambdas::l108::lambda_sandbox::*;
}

// --- Special relocations (not l108) ---

pub mod omega_engine_trace {
    pub use crate::omega_engine::oe_domain::epistemic_trace::*;
}

// --- Relocated to ascent/engine/ (Phase 2 Procedural Repair) ---

pub mod omega_engine_hella {
    pub use crate::ascent::engine::pipeline::hygiene_gate::*;
}
pub mod omega_engine_intern {
    pub use crate::ascent::engine::runtime::intern::*;
}
pub mod omega_engine_motifs {
    pub use crate::ascent::engine::reasoning::motif_miner::*;
}
pub mod omega_engine_uns {
    pub use crate::ascent::engine::runtime::narrative_service::*;
}

// --- Remaining in adapters (not relocated) ---

pub mod omega_engine_lean4_sentinel {
    pub use crate::omega_engine::oe_adapters::lean4_bridge::sentinel::*;
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_application__re_exports.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__re_exports.rs bytes=1587 sha256=57cc1a3f26bb923f4e4323fea9c07a89ebe83475ebe7712d8cfe2d8ff35a0618
//! Consolidated re-exports for oe_adapters layer.
//!
//! Groups tower lambda shims by source: L040 (Frustration Transport),
//! L079 (Topos & Sheaf Theory).

pub mod omega_engine_sign_topology {
    pub use crate::ascent::lambdas::l028_1::sign_topology::*;
}

// --- L040: Frustration Transport ---

pub mod constructor_thermodynamics {
    pub use crate::ascent::lambdas::l040::constructor_thermodynamics::*;
}
pub mod omega_engine_embedding {
    pub use crate::ascent::engine::runtime::embedding::*;
}
pub mod omega_engine_energy_auditor {
    // Relocated from l040 to meta_09 (2026-03-22) — code analyzer, not domain lambda
    pub use crate::ascent::theory::metas::meta_09::energy_auditor::*;
}
pub mod omega_engine_frustration_transport {
    pub use crate::ascent::lambdas::l040::frustration_transport::*;
}

// --- L079: Topos & Sheaf Theory ---

pub mod first_cut {
    pub use crate::ascent::lambdas::l079::first_cut::*;
}
pub mod omega_engine_code_presheaf {
    pub use crate::ascent::theory::ontology::violation_presheaf::*;
}
pub mod omega_engine_m5_coherence {
    pub use crate::ascent::lambdas::l079::m5_coherence::*;
}
pub mod omega_engine_presheaf {
    pub use crate::ascent::theory::ontology::tier_presheaf::*;
}
pub mod omega_engine_prompt_geometry {
    pub use crate::ascent::theory::metas::meta_04::prompt_geometry::*;
}
pub mod omega_engine_topos {
    pub use crate::ascent::lambdas::l079::obstruction::*;
}
pub mod omega_engine_topos_quantum {
    pub use crate::ascent::lambdas::l079::topos_quantum::*;
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__re_exports.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_infrastructure__re_exports.rs bytes=991 sha256=f107ac9da1741212f15f2ccc9fbcef0f0596ac0f7dbdf7e8ab60874382d5e653
//! Consolidated re-exports for oe_infrastructure layer.
//!
//! Groups tower lambda shims by source: L097 (Quantum Computation),
//! L035 (Symmetry Analysis).

// --- L097: Quantum Computation ---

pub mod omega_engine_fsp_program {}
pub mod omega_engine_quantum {
    pub use crate::ascent::lambdas::l097::quantum_density::*;
}
pub mod omega_engine_quip {
    pub use crate::ascent::lambdas::l097::quip::*;
}
pub mod omega_engine_sbe {
    pub use crate::ascent::lambdas::l097::symmetry_breaking_engine::*;
}
pub mod omniversal_bridge {
    pub use crate::ascent::lambdas::l097_5::omniversal_bridge::*;
}
pub mod omega_engine_sign_resolution {
    pub use crate::ascent::lambdas::l097_3::sign_resolution::*;
}

// --- L035: Symmetry Analysis ---

pub mod omega_engine_symmetry_analysis {
    pub use crate::ascent::lambdas::l035::symmetry_analysis::*;
}
pub mod omega_engine_gauge_optimizer {
    pub use crate::ascent::lambdas::l035::gauge_optimizer::*;
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_infrastructure__re_exports.rs
