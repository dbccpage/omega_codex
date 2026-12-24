//! --- yaml
//! title: catkit_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

pub mod a_infinity;
pub mod adjunction;
pub mod anomalon;
pub mod category;
pub mod category_laws;
pub mod codensity;
pub mod comonad;
pub mod constructor_thermodynamics;
pub mod free; // NOTE: Previously disabled due to lifetime issues with generic HKT pattern (A, F need 'static for Box)
pub mod free_group;
pub mod functor;
pub mod group;
pub mod heyting;
pub mod infinity_groupoid;
pub mod iterative_drop;
pub mod kan_finite;
pub mod monad;
pub mod monoid;
pub mod morphism;
pub mod morphism_dsl;
pub mod morphism_registry;
pub mod operad;
pub mod presheaf;
pub mod profunctor;
pub mod python_bridge;
pub mod registry;
pub mod session;
pub mod topos;
pub mod yoneda;

// Fermionic sign problem infrastructure (Sprint 130)
pub mod grassmann;
// Type-state Grassmann with compile-time theta^2=0 enforcement
// DISABLED: grassmann_typed requires #![feature(generic_const_exprs)] which is unstable
// pub mod grassmann_typed;
pub mod fermionic;
pub mod fusion;
pub mod sign_tracker;

// Gauge-colored operads and BV-BRST for Yang-Mills descent (ANA000000004)
pub mod bv_algebra;
pub mod descent;
pub mod gauge_operad;

// Descent bridge: operadic topos → OmegaVerdict functor (FSP Phase D)
pub mod descent_bridge;
// Agent as Functor architecture (Sprint 138 - Phase 009)
pub mod agent_functor;
// Semantic Sheaf for the Sovereign Sign Problem
pub mod semantic_sheaf;
// Quantum Causal Graph / Base Space
pub mod causal_set;
// ZW-Calculus diagrammatic reasoning
pub mod zx;
// Z₂-graded fermionic chain complex (categorified Z)
pub mod fermionic_complex;
// Weighted fermionic complex: chi_weighted = Z_free
pub mod weighted_complex;
// Enriched verdict preserving graded Betti and spectral data
pub mod agent_parser;
pub mod derived_verdict;
pub mod string_topology;
pub mod worldline_complex;

pub mod code_hilb_profunctor;

// Grothendieck construction (Attack 7 Phase 009)
pub mod grothendieck;
// Single Obstruction Theory (SOT paper implementation)
pub mod single_obstruction;
// Cancellation differential on quotient Fock complex
pub mod cancellation_differential;
// Type-level combinatorial compression for Fock space
pub mod fock_compress;

// Substrate Architecture: Auto-Poietic Computational Self-Transcendence
// Enables recognition of substrate limits and design of extensions/new substrates
pub mod substrate;

// Sheafification Functor (a: PSh(C) -> Sh(C))
// Grothendieck Plus-Construction for healing topological tears (H^1 != 0)
pub mod first_cut;
pub mod poset_genesis;
pub mod sheafification;
pub mod zero_computation;

// Étale topology and stalks (BOUNTY_044)
pub mod stalks;
// Comparison lemma - site independence (BOUNTY_045)
pub mod comparison;
// Topos forcing and independence (BOUNTY_046)
pub mod internal_logic;
// Type-safe chain complexes with d²=0 at type level
// DISABLED: chain_complex_typed requires #![feature(generic_const_exprs)] which is unstable
// pub mod chain_complex_typed;
// Module manifest for Omega Engine self-introspection
pub mod manifest;
// DSL Generation via Free Functors - Auto-poietic DSL synthesis
// Given a functor signature F, FreeDsl<F, A> is the free monad (syntax tree)
pub mod dsl_gen;
pub mod hilbert_space;
pub mod lean4_bridge;
