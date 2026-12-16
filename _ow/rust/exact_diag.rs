// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__exact_diag.rs bytes=11173 sha256=6280b4d0c90152b519df942d41caa952cf6b68d42d4a8b4716013f009a474a10
//! --- yaml
//! title: exact_diag
//! file_name: exact_diag.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l097/exact_diag.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: FSP Exact Diagonalization Reference
//! substrate: Rust
//! content_hash: e875c4891d7566c42059944e03bc4d9c7c1cfba7fb7558d7626ae48b9fc2598b
//! version: 2
//! ---
//! # Exact Diagonalization Reference Solver
//!
//! Constructs the Hubbard Hamiltonian in Fock space for small lattices
//! and computes exact eigenvalues via nalgebra's symmetric eigendecomposition.
//!
//! Used as a benchmark oracle for Lefschetz thimble results.
//!
//! Fock space dimension: 4^N (2 spins per site, each occupied or empty).
//! N=2: 16×16,  N=4: 256×256.

use nalgebra::DMatrix;

/// Parameters for the Hubbard model.
#[derive(Debug, Clone)]
pub struct HubbardParams {
    /// Number of lattice sites.
    pub n_sites: usize,
    /// Hopping amplitude t.
    pub t: f64,
    /// On-site interaction U.
    pub u: f64,
    /// Inverse temperature β = 1/T.
    pub beta: f64,
}

/// Result of exact diagonalization.
#[derive(Debug, Clone)]
pub struct ExactDiagResult {
    /// All eigenvalues sorted ascending.
    pub eigenvalues: Vec<f64>,
    /// Partition function Z = Tr[exp(-β H)].
    pub partition_function: f64,
    /// Ground state energy (smallest eigenvalue).
    pub ground_state_energy: f64,
    /// Free energy F = -T ln(Z) = -(1/β) ln(Z).
    pub free_energy: f64,
}

/// Jordan-Wigner sign for creating/annihilating fermion at orbital `orb`
/// in Fock state `state`. Counts the number of occupied orbitals below `orb`.
fn jw_sign(state: usize, orb: usize) -> f64 {
    let mask = (1 << orb) - 1;
    let n_below = (state & mask).count_ones();
    if n_below.is_multiple_of(2) {
        1.0
    } else {
        -1.0
    }
}

/// Build the Hubbard Hamiltonian in the full Fock space.
///
/// Orbital ordering: sites 0..N are spin-up, sites N..2N are spin-down.
/// Fock space dimension: 2^(2N) = 4^N.
///
/// H = -t Σ_{<i,j>,σ} (c†_{iσ} c_{jσ} + h.c.) + U Σ_i n_{i↑} n_{i↓}
pub fn build_hubbard_hamiltonian(
    params: &HubbardParams,
    adjacency: &[(usize, usize)],
) -> DMatrix<f64> {
    let n = params.n_sites;
    let dim = 1 << (2 * n); // 4^N
    let mut h = DMatrix::zeros(dim, dim);

    // Hopping: -t Σ_{<i,j>,σ} (c†_{iσ} c_{jσ} + h.c.)
    {
        let mut __iter = (adjacency).into_iter();
        loop {
            match __iter.next() {
                Some(&(i, j)) => {
                    {
                        let mut __iter = ([0, n]).into_iter();
                        loop {
                            match __iter.next() {
                                Some(spin_offset) => {
                                    let orb_i = i + spin_offset;
                                    let orb_j = j + spin_offset;

                                    {
                                        let mut __iter = (0..dim).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(state) => {
                                                    // c†_i c_j : annihilate j, create i
                                                    if (state >> orb_j) & 1 == 1
                                                        && (state >> orb_i) & 1 == 0
                                                    {
                                                        let sign_j = jw_sign(state, orb_j);
                                                        let after_annihilate = state ^ (1 << orb_j);
                                                        let sign_i =
                                                            jw_sign(after_annihilate, orb_i);
                                                        let new_state =
                                                            after_annihilate ^ (1 << orb_i);
                                                        h[(new_state, state)] +=
                                                            -params.t * sign_i * sign_j;
                                                    }
                                                    // Hermitian conjugate: c†_j c_i
                                                    if (state >> orb_i) & 1 == 1
                                                        && (state >> orb_j) & 1 == 0
                                                    {
                                                        let sign_i = jw_sign(state, orb_i);
                                                        let after_annihilate = state ^ (1 << orb_i);
                                                        let sign_j =
                                                            jw_sign(after_annihilate, orb_j);
                                                        let new_state =
                                                            after_annihilate ^ (1 << orb_j);
                                                        h[(new_state, state)] +=
                                                            -params.t * sign_i * sign_j;
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    // On-site interaction: U Σ_i n_{i↑} n_{i↓}
    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(state) => {
                    let mut u_energy = 0.0;
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(site) => {
                                    let n_up = ((state >> site) & 1) as f64;
                                    let n_down = ((state >> (site + n)) & 1) as f64;
                                    u_energy += params.u * n_up * n_down;
                                }
                                None => break,
                            }
                        }
                    }
                    h[(state, state)] += u_energy;
                }
                None => break,
            }
        }
    }

    h
}

/// Perform exact diagonalization of the Hubbard model.
pub fn exact_diag(params: &HubbardParams, adjacency: &[(usize, usize)]) -> ExactDiagResult {
    let h = build_hubbard_hamiltonian(params, adjacency);

    // Symmetrize to eliminate numerical asymmetry
    let h_sym = (&h + h.transpose()) * 0.5;

    let eigen = h_sym.symmetric_eigen();
    let mut eigenvalues: Vec<f64> = eigen.eigenvalues.iter().copied().collect();
    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap());

    let ground_state_energy = eigenvalues[0];

    // Compute Z = Σ exp(-β E_i), using shift for numerical stability
    let e_min = ground_state_energy;
    let z_shifted: f64 = eigenvalues
        .iter()
        .map(|&e| (-params.beta * (e - e_min)).exp())
        .sum();
    let partition_function = z_shifted * (-params.beta * e_min).exp();

    let free_energy = if params.beta > 0.0 {
        -(1.0 / params.beta) * partition_function.ln()
    } else {
        f64::NAN
    };

    ExactDiagResult {
        eigenvalues,
        partition_function,
        ground_state_energy,
        free_energy,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_2site_free_fermion() {
        // 2-site chain, U=0 (free fermions).
        // Single-particle energies: ε = ∓t → E₀ = -2t (both spins fill lowest).
        let params = HubbardParams {
            n_sites: 2,
            t: 1.0,
            u: 0.0,
            beta: 10.0,
        };
        let adj = vec![(0, 1)];
        let result = exact_diag(&params, &adj);

        assert!(
            (result.ground_state_energy - (-2.0)).abs() < 1e-10,
            "E₀ = {} (expected -2.0)",
            result.ground_state_energy
        );
    }

    #[test]
    fn test_2site_strong_coupling() {
        // 2-site chain, U=10, t=1.
        // Ground state of half-filled 2-site Hubbard:
        // E₀ = U/2 - sqrt((U/2)² + 4t²)
        let t: f64 = 1.0;
        let u: f64 = 10.0;
        let expected = u / 2.0 - ((u / 2.0).powi(2) + 4.0 * t * t).sqrt();
        let params = HubbardParams {
            n_sites: 2,
            t,
            u,
            beta: 10.0,
        };
        let adj = vec![(0, 1)];
        let result = exact_diag(&params, &adj);

        // The global ground state (across all particle number sectors) should be
        // at most as low as the half-filled sector ground state.
        assert!(
            result.ground_state_energy <= expected + 1e-6,
            "E₀ = {} (expected ≤ {})",
            result.ground_state_energy,
            expected
        );
    }

    #[test]
    fn test_high_temp_partition_function() {
        // At β→0 (high T), Z → dim(Hilbert space) = 4^N.
        // For N=2, Z → 16.
        let params = HubbardParams {
            n_sites: 2,
            t: 1.0,
            u: 1.0,
            beta: 1e-6, // very high temperature
        };
        let adj = vec![(0, 1)];
        let result = exact_diag(&params, &adj);

        let expected_dim = 16.0; // 4^2
        assert!(
            (result.partition_function - expected_dim).abs() / expected_dim < 0.01,
            "Z = {} (expected ~{})",
            result.partition_function,
            expected_dim
        );
    }

    #[test]
    fn test_4site_ring() {
        // 4-site ring: dim = 4^4 = 256 eigenvalues, Z > 0.
        let params = HubbardParams {
            n_sites: 4,
            t: 1.0,
            u: 2.0,
            beta: 1.0,
        };
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let result = exact_diag(&params, &adj);

        assert_eq!(result.eigenvalues.len(), 256);
        assert!(
            result.partition_function > 0.0,
            "Z = {} (must be > 0)",
            result.partition_function
        );
        assert!(
            result.ground_state_energy < 0.0,
            "E₀ = {} (expected < 0 for t > 0)",
            result.ground_state_energy
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__exact_diag.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__exact_diag.rs bytes=8331 sha256=1933f967f27d69832b8cc47bef2210f0bffaa9936722c4137f342c14a1153565

use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct HubbardParams {
    pub n_sites: usize,
    pub t: f64,
    pub u: f64,
    pub beta: f64,
}

#[derive(Debug, Clone)]
pub struct ExactDiagResult {
    pub eigenvalues: Vec<f64>,
    pub partition_function: f64,
    pub ground_state_energy: f64,
    pub free_energy: f64,
}

fn jw_sign(state: usize, orb: usize) -> f64 {
    let mask = (1 << orb) - 1;
    let n_below = (state & mask).count_ones();
    if n_below.is_multiple_of(2) {
        1.0
    } else {
        -1.0
    }
}

pub fn build_hubbard_hamiltonian(
    params: &HubbardParams,
    adjacency: &[(usize, usize)],
) -> DMatrix<f64> {
    let n = params.n_sites;
    let dim = 1 << (2 * n); // 4^N
    let mut h = DMatrix::zeros(dim, dim);

    {
        let mut __iter = (adjacency).into_iter();
        loop {
            match __iter.next() {
                Some(&(i, j)) => {
                    {
                        let mut __iter = ([0, n]).into_iter();
                        loop {
                            match __iter.next() {
                                Some(spin_offset) => {
                                    let orb_i = i + spin_offset;
                                    let orb_j = j + spin_offset;

                                    {
                                        let mut __iter = (0..dim).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(state) => {
                                                    if (state >> orb_j) & 1 == 1
                                                        && (state >> orb_i) & 1 == 0
                                                    {
                                                        let sign_j = jw_sign(state, orb_j);
                                                        let after_annihilate = state ^ (1 << orb_j);
                                                        let sign_i =
                                                            jw_sign(after_annihilate, orb_i);
                                                        let new_state =
                                                            after_annihilate ^ (1 << orb_i);
                                                        h[(new_state, state)] +=
                                                            -params.t * sign_i * sign_j;
                                                    }
                                                    if (state >> orb_i) & 1 == 1
                                                        && (state >> orb_j) & 1 == 0
                                                    {
                                                        let sign_i = jw_sign(state, orb_i);
                                                        let after_annihilate = state ^ (1 << orb_i);
                                                        let sign_j =
                                                            jw_sign(after_annihilate, orb_j);
                                                        let new_state =
                                                            after_annihilate ^ (1 << orb_j);
                                                        h[(new_state, state)] +=
                                                            -params.t * sign_i * sign_j;
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (0..dim).into_iter();
        loop {
            match __iter.next() {
                Some(state) => {
                    let mut u_energy = 0.0;
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(site) => {
                                    let n_up = ((state >> site) & 1) as f64;
                                    let n_down = ((state >> (site + n)) & 1) as f64;
                                    u_energy += params.u * n_up * n_down;
                                }
                                None => break,
                            }
                        }
                    }
                    h[(state, state)] += u_energy;
                }
                None => break,
            }
        }
    }

    h
}

pub fn exact_diag(params: &HubbardParams, adjacency: &[(usize, usize)]) -> ExactDiagResult {
    let h = build_hubbard_hamiltonian(params, adjacency);

    let h_sym = (&h + h.transpose()) * 0.5;

    let eigen = h_sym.symmetric_eigen();
    let mut eigenvalues: Vec<f64> = eigen.eigenvalues.iter().copied().collect();
    eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap());

    let ground_state_energy = eigenvalues[0];

    let e_min = ground_state_energy;
    let z_shifted: f64 = eigenvalues
        .iter()
        .map(|&e| (-params.beta * (e - e_min)).exp())
        .sum();
    let partition_function = z_shifted * (-params.beta * e_min).exp();

    let free_energy = if params.beta > 0.0 {
        -(1.0 / params.beta) * partition_function.ln()
    } else {
        f64::NAN
    };

    ExactDiagResult {
        eigenvalues,
        partition_function,
        ground_state_energy,
        free_energy,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_2site_free_fermion() {
        let params = HubbardParams {
            n_sites: 2,
            t: 1.0,
            u: 0.0,
            beta: 10.0,
        };
        let adj = vec![(0, 1)];
        let result = exact_diag(&params, &adj);

        assert!(
            (result.ground_state_energy - (-2.0)).abs() < 1e-10,
            "E₀ = {} (expected -2.0)",
            result.ground_state_energy
        );
    }

    #[test]
    fn test_2site_strong_coupling() {
        let t: f64 = 1.0;
        let u: f64 = 10.0;
        let expected = u / 2.0 - ((u / 2.0).powi(2) + 4.0 * t * t).sqrt();
        let params = HubbardParams {
            n_sites: 2,
            t,
            u,
            beta: 10.0,
        };
        let adj = vec![(0, 1)];
        let result = exact_diag(&params, &adj);

        assert!(
            result.ground_state_energy <= expected + 1e-6,
            "E₀ = {} (expected ≤ {})",
            result.ground_state_energy,
            expected
        );
    }

    #[test]
    fn test_high_temp_partition_function() {
        let params = HubbardParams {
            n_sites: 2,
            t: 1.0,
            u: 1.0,
            beta: 1e-6, // very high temperature
        };
        let adj = vec![(0, 1)];
        let result = exact_diag(&params, &adj);

        let expected_dim = 16.0; // 4^2
        assert!(
            (result.partition_function - expected_dim).abs() / expected_dim < 0.01,
            "Z = {} (expected ~{})",
            result.partition_function,
            expected_dim
        );
    }

    #[test]
    fn test_4site_ring() {
        let params = HubbardParams {
            n_sites: 4,
            t: 1.0,
            u: 2.0,
            beta: 1.0,
        };
        let adj = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let result = exact_diag(&params, &adj);

        assert_eq!(result.eigenvalues.len(), 256);
        assert!(
            result.partition_function > 0.0,
            "Z = {} (must be > 0)",
            result.partition_function
        );
        assert!(
            result.ground_state_energy < 0.0,
            "E₀ = {} (expected < 0 for t > 0)",
            result.ground_state_energy
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__exact_diag.rs
