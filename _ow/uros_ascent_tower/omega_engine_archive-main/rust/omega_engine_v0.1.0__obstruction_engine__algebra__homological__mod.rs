//! Layer 3: Homological Algebra
//!
//! Chain complexes, cochains, differentials, DGA, A∞, L∞,
//! Massey products, formality, invariants, exterior algebra,
//! cohomology groups, boundary maps, crossed modules, descent data,
//! and the ObstructionProblem — the organizing principle.
pub mod a_infinity;
pub mod boundary_map;
pub mod chain_arithmetic;
pub mod chain_complex;
pub mod coboundary;
pub mod coboundary_space;
pub mod cochain_complex;
pub mod cochain_space;
pub mod cohomology_group;
pub mod critical_graph;
pub mod crossed_module;
pub mod cycle;
pub mod defect_ranking;
pub mod descent_data;
pub mod dga;
pub mod differential_graded;
pub mod exterior;
pub mod factorization_algebra;
pub mod formality;
pub mod graded_element;
pub mod graded_monoidal;
pub mod higher_product_algebra;
pub mod higher_product_map;
pub mod higher_product_relation;
pub mod hodge;
pub mod integral_test;
pub mod invariants;
pub mod l_infinity;
pub mod l_infinity_operad;
pub mod l_infinity_operations;
pub mod lefschetz;
pub mod lift_composition;
pub mod massey;
pub mod maurer_cartan;
pub mod obstruction;
pub mod operad_composition;
pub mod simplex_boundary;
pub mod simplicial_boundary;
pub mod transition_scorer;
