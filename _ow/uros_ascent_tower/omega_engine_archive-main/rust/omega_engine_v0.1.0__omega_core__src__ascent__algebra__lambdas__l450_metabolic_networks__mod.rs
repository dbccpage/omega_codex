//! --- yaml
//! title: l450_metabolic_networks
//! lambda: L450
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Metabolic Network Sheaf Theory
//! substrate: Rust
//! ---
//!
//! # L450 — Metabolic Network Sheaf Theory
//!
//! ## Overview
//!
//! Metabolic networks are constraint satisfaction systems: the stoichiometric
//! matrix S encodes mass-balance constraints (S * v = 0 at steady state).
//! This lambda formalizes metabolic networks as diagrams in Ab (abelian groups),
//! where steady states are categorical limits (equalizers/kernels).
//!
//! ## Categorical Structure
//!
//! | Component | Categorical Object |
//! |-----------|-------------------|
//! | Metabolite | Object in Ab |
//! | Reaction | Morphism (weighted edge in diagram) |
//! | Stoichiometric matrix S | Diagram D: J -> Ab |
//! | Steady state (S * v = 0) | Limit of diagram (ker S) |
//! | Flux bounds | Sub-presheaf constraint |
//! | Elementary flux mode | Minimal cone element |
//! | Control coefficient | Elasticity of natural transformation |
//!
//! ## Tower bridges
//! ```text
//! down -> L082 (Sheaf Theory: metabolite concentration as sheaf sections)
//! down -> L028 (Homological Algebra: chain complex of pathway)
//! down -> L052 (Convex Analysis: linear programming for FBA)
//! peer -> L461 (Biological Cobordisms: cell metabolism)
//! peer -> L055_2 (Pharmaceuticals: drug targets in metabolic pathways)
//! up   -> L451 (Cell Cycle: metabolic checkpoints)
//! ```
//!
//! ## Module Structure
//!
//! - `flux_balance.rs` — Flux Balance Analysis as categorical kernel
//! - `enzyme_kinetics.rs` — Enzyme kinetics as natural transformations
//! - `pathway_analysis.rs` — Elementary modes, control analysis, thermodynamics

pub mod enzyme_kinetics;
pub mod flux_balance;
pub mod pathway_analysis;
