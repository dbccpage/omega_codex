//! Omega Codex repository checks, group 08.
//!
//! Finite censuses (chord square, morphism classes, exchange sign, one way of seeing), the
//! exact rational interval calculus and Neville extrapolation checks, the Genesis record
//! verifier, the Codex spine page generator, the evidence-class schema, paper audits and
//! generators, the mutation census, and the shared harness of the Lean statement-mutation
//! tests. Each binary in `src/bin` is a thin entry point over one module here.

pub mod chord_square;
pub mod codex_spine;
pub mod dag_evidence_class;
pub mod exchange_sign;
pub mod frontmatter;
pub mod ftc_interval_calculus;
pub mod ftc_neville;
pub mod ftc_rational_intervals;
pub mod genesis_record;
pub mod lean_mutation;
pub mod m5_papers;
pub mod m5_template;
pub mod morphism_classes;
pub mod mutation_census;
pub mod one_way_of_seeing;
pub mod oq05_to_oq08;
pub mod po_papers;
pub mod proc;
pub mod pyjson;
pub mod wave2_dag_nodes;
pub mod presentation_identity_census;
