//! Free fermion physics observables.
//!
//! MUST NOT be used for candidate acceptance, ranking,
//! reward, pruning, or descent.
//!
//! Descent is governed ONLY by Φ₁ and Ξ.

use crate::obstruction_engine::algebra::linear::eigen::compute_sorted_symmetric_eigenvalues;
use crate::obstruction_engine::algebra::physics::hamiltonian::build_symmetric_adjacency_matrix;
use crate::obstruction_engine::types::sign_graph_types::HamiltonianDescriptor;

/// Diagnostic thermodynamic observable only.
pub fn free_fermion_log_z_observable(desc: &HamiltonianDescriptor, beta: f64) -> f64 {
    assert!(beta.is_finite(), "beta must be finite");

    if desc.n_sites == 0 {
        return 0.0;
    }

    let adj_matrix = build_symmetric_adjacency_matrix(desc);
    let eigenvalues = compute_sorted_symmetric_eigenvalues(&adj_matrix);

    2.0 * eigenvalues
        .iter()
        .map(|&e| {
            let x = -beta * e;
            if x > 20.0 {
                x
            } else if x < -20.0 {
                0.0
            } else {
                (1.0_f64 + x.exp()).ln()
            }
        })
        .sum::<f64>()
}

/// Diagnostic thermodynamic observable only.
pub fn free_fermion_z_observable(desc: &HamiltonianDescriptor, beta: f64) -> f64 {
    free_fermion_log_z_observable(desc, beta).exp()
}

#[deprecated(note = "Use free_fermion_log_z_observable; diagnostics only.")]
pub fn free_fermion_log_z(desc: &HamiltonianDescriptor, beta: f64) -> f64 {
    free_fermion_log_z_observable(desc, beta)
}

#[deprecated(note = "Use free_fermion_z_observable; diagnostics only.")]
pub fn free_fermion_z(desc: &HamiltonianDescriptor, beta: f64) -> f64 {
    free_fermion_z_observable(desc, beta)
}
