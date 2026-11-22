//! engine_holonomy — Exact Discrete Gauge Holonomy, Connection Laplacians,
//! and Curvature Commutators for the engine.
//!
//! AuthorityEffect: None.
//! Governing Rule: RULE[user_global] (Strict Zero-Float Law, Soviet Builder discipline).

extern crate self as engine_holonomy;
pub mod connection;
pub mod curvature;
pub mod error;
pub mod gauge_fixing;
pub mod gauge_quotient;
pub mod graph;
pub mod holonomy;
pub mod laplacian;
pub mod matrix;
pub mod matrix2;

pub use connection::{Connection, DiscreteConnection};
pub use curvature::{
    curvature_commutator, curvature_commutator_vanishes, group_commutator, plaquette_curvature,
    verify_discrete_bianchi_identity, CurvatureEngine,
};
pub use error::HolonomyError;
pub use graph::{CellComplex, Edge, Face, OrientedStep, Vertex};
pub use holonomy::{
    compute_loop_holonomy, compute_path_holonomy, cycle_homology_pairing, is_flat,
    wilson_loop_trace, HolonomyEngine, HolonomyLoop,
};
pub use laplacian::{
    compute_connection_laplacian, ConnectionLaplacian, PerturbationCertificate, RealDiagonal,
};
pub use matrix::{ExactMatrix, ExactScalar, GaussianRational, RationalMatrix};

pub mod signed_transport;

pub mod prelude {
    pub use crate::{
        compute_connection_laplacian, compute_loop_holonomy, compute_path_holonomy,
        curvature_commutator, curvature_commutator_vanishes, cycle_homology_pairing, is_flat,
        plaquette_curvature, verify_discrete_bianchi_identity, wilson_loop_trace, CellComplex,
        Connection, ConnectionLaplacian, CurvatureEngine, DiscreteConnection, Edge, ExactMatrix,
        ExactScalar, Face, GaussianRational, HolonomyEngine, HolonomyError, HolonomyLoop,
        RationalMatrix,
    };
}
pub mod functional_graph;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalkError {
    kind: &'static str,
    left: i128,
    right: i128,
}

impl WalkError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self {
        Self { kind, left, right }
    }
    pub const fn kind(&self) -> &'static str {
        self.kind
    }
}

fn euclidean_residue(lhs: i128, modulus: u64) -> Result<u64, WalkError> {
    if modulus == 0 {
        return Err(WalkError::new("the cyclic order is positive", 0, 0));
    }
    let modulus_i = i128::from(modulus);
    let residue = lhs.rem_euclid(modulus_i);
    if residue < 0 || residue >= modulus_i {
        return Err(WalkError::new(
            "residue lies outside the cyclic order",
            residue,
            modulus_i,
        ));
    }
    verify_congruence_division(lhs, residue, modulus_i)?;
    u64::try_from(residue).map_err(|_| WalkError::new("residue exceeds u64", residue, modulus_i))
}

fn verify_congruence_division(
    lhs: i128,
    residue: i128,
    modulus_i: i128,
) -> Result<(), WalkError> {
    let delta = lhs
        .checked_sub(residue)
        .ok_or_else(|| WalkError::new("congruence difference overflow", lhs, residue))?;
    let quotient = delta
        .checked_div(modulus_i)
        .ok_or_else(|| WalkError::new("congruence quotient overflow", delta, modulus_i))?;
    let restored = quotient
        .checked_mul(modulus_i)
        .ok_or_else(|| WalkError::new("congruence product overflow", quotient, modulus_i))?;
    if restored != delta {
        return Err(WalkError::new(
            "residue is not congruent to the displacement",
            restored,
            delta,
        ));
    }
    Ok(())
}

/// A closed integer walk: the displacement is congruent to zero modulo the cyclic order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClosedDisplacement {
    order: u64,
    steps: u64,
    residue: u64,
}

impl ClosedDisplacement {
    pub fn try_closed(order: u64, steps: &[i64]) -> Result<Self, WalkError> {
        if order == 0 {
            return Err(WalkError::new("the cyclic order is positive", 0, 0));
        }
        if steps.is_empty() {
            return Err(WalkError::new("a walk has a step", 0, 0));
        }
        let mut sum = 0i128;
        let mut count = 0u64;
        for step in steps {
            sum = sum
                .checked_add(i128::from(*step))
                .ok_or_else(|| WalkError::new("displacement overflow", sum, i128::from(*step)))?;
            count = count
                .checked_add(1)
                .ok_or_else(|| WalkError::new("step count overflow", i128::from(count), 1))?;
        }
        let residue = euclidean_residue(sum, order)?;
        if residue != 0 {
            return Err(WalkError::new(
                "a closed walk has residue zero",
                i128::from(residue),
                sum,
            ));
        }
        Ok(Self {
            order,
            steps: count,
            residue,
        })
    }
    pub const fn residue(&self) -> u64 {
        self.residue
    }
}

#[cfg(test)]
mod closed_walk_checks {
    use super::ClosedDisplacement;

    #[test]
    fn opposite_steps_close_in_order_five() {
        assert_eq!(
            ClosedDisplacement::try_closed(5, &[2, -7])
                .as_ref()
                .map(ClosedDisplacement::residue),
            Ok(0)
        );
    }

    #[test]
    fn a_single_step_of_one_is_not_closed() {
        assert_eq!(
            ClosedDisplacement::try_closed(5, &[1])
                .map(|_| ())
                .map_err(|e| e.kind()),
            Err("a closed walk has residue zero")
        );
    }
}
