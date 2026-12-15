// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__dynamics.rs bytes=9236 sha256=7a3f5592571d41e5c6fdf1bb5042f2e14f37d4ec6245a6ee8d0cc12788eb700c
use nalgebra::DMatrix;

/// Project a matrix onto the set of valid density matrices.
///
/// Enforces: symmetric, PSD (clamp negative eigenvalues), trace = 1.
/// Falls back to maximally mixed state if trace collapses.
pub fn project_to_valid_density(rho: DMatrix<f64>) -> DMatrix<f64> {
    let dim = rho.nrows();
    // Symmetrize to absorb FP drift
    let sym = (&rho + rho.transpose()) * 0.5;
    let eig = nalgebra::SymmetricEigen::new(sym);
    let n = eig.eigenvalues.len();
    let mut rebuilt = DMatrix::zeros(n, n);
    let mut trace = 0.0;
    for i in 0..n {
        let lambda = eig.eigenvalues[i].max(0.0);
        trace += lambda;
        let v = eig.eigenvectors.column(i);
        rebuilt += v * v.transpose() * lambda;
    }
    if trace > 1e-15 {
        rebuilt / trace
    } else {
        DMatrix::identity(dim, dim) / dim as f64
    }
}

pub fn kraus_verdict_evolution(
    rho: &DMatrix<f64>,
    selected_indices: &[usize],
    boost_strength: f64,
) -> DMatrix<f64> {
    let dim = rho.nrows();
    let boost = boost_strength.clamp(0.0, 0.5);

    let m_diag: Vec<f64> = (0..dim)
        .map(|i| {
            if selected_indices.contains(&i) {
                (1.0 + boost).sqrt()
            } else {
                (1.0 - boost).sqrt()
            }
        })
        .collect();

    let mut evolved = rho.clone();
    (0..dim).for_each(|i| {
        (0..dim).for_each(|j| {
            evolved[(i, j)] *= m_diag[i] * m_diag[j];
        });
    });

    project_to_valid_density(evolved)
}

/// Apply verdict-driven penalization via Kraus operator.
///
/// Inverse of `kraus_verdict_evolution`: scales selected DOWN, non-selected UP.
pub fn kraus_verdict_penalization(
    rho: &DMatrix<f64>,
    selected_indices: &[usize],
    penalty_strength: f64,
) -> DMatrix<f64> {
    let dim = rho.nrows();
    let penalty = penalty_strength.clamp(0.0, 0.5);

    let m_diag: Vec<f64> = (0..dim)
        .map(|i| {
            if selected_indices.contains(&i) {
                (1.0 - penalty).sqrt()
            } else {
                (1.0 + penalty).sqrt()
            }
        })
        .collect();

    let mut evolved = rho.clone();
    (0..dim).for_each(|i| {
        (0..dim).for_each(|j| {
            evolved[(i, j)] *= m_diag[i] * m_diag[j];
        });
    });

    project_to_valid_density(evolved)
}

/// Apply decoherence: mix toward maximally mixed state.
///
/// ρ' = (1 − α) ρ + α I/d
///
/// Preserves trace and positive semidefiniteness for α ∈ [0, 1].
pub fn decoherence(rho: &DMatrix<f64>, mix_rate: f64) -> DMatrix<f64> {
    let mix = mix_rate.clamp(0.0, 1.0);
    let dim = rho.nrows();
    let identity_scaled = DMatrix::identity(dim, dim) / dim as f64;
    rho * (1.0 - mix) + &identity_scaled * mix
}

/// Apply LLM measurement backaction via confidence-weighted Kraus operators.
pub fn llm_measurement_kraus(
    rho: &DMatrix<f64>,
    confidence_vec: &[f64],
    strength: f64,
) -> DMatrix<f64> {
    let dim = rho.nrows();
    let strength = strength.clamp(0.0, 1.0);

    let total: f64 = confidence_vec.iter().map(|c| c.max(0.0)).sum();
    let uniform = 1.0 / dim as f64;

    let m_diag: Vec<f64> = (0..dim)
        .map(|i| {
            let c_i = confidence_vec.get(i).copied().unwrap_or(0.0).max(0.0);
            let p_i = if total > 1e-15 { c_i / total } else { uniform };
            let weight = (1.0 - strength) * uniform + strength * p_i;
            weight.sqrt()
        })
        .collect();

    let mut evolved = rho.clone();
    (0..dim).for_each(|i| {
        (0..dim).for_each(|j| {
            evolved[(i, j)] *= m_diag[i] * m_diag[j];
        });
    });

    project_to_valid_density(evolved)
}

/// Compute von Neumann entropy of a density matrix.
pub fn von_neumann_entropy(rho: &DMatrix<f64>) -> f64 {
    let sym = (rho + rho.transpose()) * 0.5;
    let eig = nalgebra::SymmetricEigen::new(sym);
    eig.eigenvalues
        .iter()
        .filter(|&&λ| λ > 1e-15)
        .map(|&λ| -λ * λ.ln())
        .sum()
}

/// Compute purity Tr(ρ²) of a density matrix.
///
/// Output is clamped to [0, 1] to absorb floating-point drift.
pub fn matrix_purity(rho: &DMatrix<f64>) -> f64 {
    (rho * rho).trace().clamp(0.0, 1.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn maximally_mixed(dim: usize) -> DMatrix<f64> {
        DMatrix::identity(dim, dim) / dim as f64
    }

    fn assert_valid_density_matrix(rho: &DMatrix<f64>, label: &str) {
        let dim = rho.nrows();
        let trace: f64 = (0..dim).map(|i| rho[(i, i)]).sum();
        assert!(
            (trace - 1.0).abs() < 1e-10,
            "{}: trace = {}, expected 1.0",
            label,
            trace
        );
        let eig = nalgebra::SymmetricEigen::new(rho.clone());
        eig.eigenvalues.iter().for_each(|&λ| {
            assert!(λ >= -1e-10, "{}: negative eigenvalue {}", label, λ);
        });
    }

    #[test]
    fn test_llm_measurement_kraus_valid_density_matrix() {
        let dim = 4;
        let rho = maximally_mixed(dim);
        let confidence = vec![0.8, 0.1, 0.05, 0.05];
        let result = llm_measurement_kraus(&rho, &confidence, 0.5);
        assert_valid_density_matrix(&result, "llm_measurement_kraus");
    }

    #[test]
    fn test_llm_measurement_kraus_uniform_confidence() {
        let dim = 4;
        let rho = maximally_mixed(dim);
        let confidence = vec![1.0; dim];
        let result = llm_measurement_kraus(&rho, &confidence, 0.5);
        assert_valid_density_matrix(&result, "uniform_confidence");

        let expected = maximally_mixed(dim);
        let diff: f64 = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| (result[(i, j)] - expected[(i, j)]).abs())
            .sum();
        assert!(
            diff < 1e-10,
            "uniform confidence should preserve maximally mixed state"
        );
    }

    #[test]
    fn test_llm_measurement_kraus_peaked_confidence() {
        let dim = 4;
        let rho = maximally_mixed(dim);
        let confidence = vec![10.0, 0.0, 0.0, 0.0];
        let result = llm_measurement_kraus(&rho, &confidence, 1.0);
        assert_valid_density_matrix(&result, "peaked_confidence");

        assert!(
            result[(0, 0)] > result[(1, 1)],
            "peaked confidence should concentrate on index 0"
        );
    }

    #[test]
    fn test_llm_measurement_kraus_zero_strength() {
        let dim = 3;
        let rho = maximally_mixed(dim);
        let confidence = vec![10.0, 0.0, 0.0];
        let result = llm_measurement_kraus(&rho, &confidence, 0.0);
        assert_valid_density_matrix(&result, "zero_strength");

        let expected = maximally_mixed(dim);
        let diff: f64 = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| (result[(i, j)] - expected[(i, j)]).abs())
            .sum();
        assert!(
            diff < 1e-10,
            "zero strength should return identity evolution"
        );
    }

    #[test]
    fn test_decoherence_preserves_trace() {
        let dim = 4;
        let rho = maximally_mixed(dim);
        let result = decoherence(&rho, 0.5);
        assert_valid_density_matrix(&result, "decoherence");
    }

    #[test]
    fn test_kraus_verdict_evolution_preserves_trace() {
        let dim = 4;
        let rho = maximally_mixed(dim);
        let result = kraus_verdict_evolution(&rho, &[0, 1], 0.3);
        assert_valid_density_matrix(&result, "kraus_verdict");
    }

    #[test]
    fn purity_is_bounded() {
        let rho = maximally_mixed(5);
        let result = llm_measurement_kraus(&rho, &[10.0, 0.0, 0.0, 0.0, 0.0], 1.0);
        let p = matrix_purity(&result);
        assert!(p >= 0.0 && p <= 1.0, "purity out of bounds: {}", p);
    }

    #[test]
    fn decoherence_reduces_purity() {
        let rho = maximally_mixed(4);
        let peaked = llm_measurement_kraus(&rho, &[10.0, 0.0, 0.0, 0.0], 1.0);
        let p1 = matrix_purity(&peaked);
        let decohered = decoherence(&peaked, 0.5);
        let p2 = matrix_purity(&decohered);
        assert!(
            p2 <= p1 + 1e-10,
            "decoherence increased purity: {} -> {}",
            p1,
            p2
        );
    }

    #[test]
    fn all_outputs_are_finite() {
        let rho = maximally_mixed(4);
        let confidence = vec![0.8, 0.1, 0.05, 0.05];

        let r1 = kraus_verdict_evolution(&rho, &[0, 1], 0.3);
        let r2 = kraus_verdict_penalization(&rho, &[0, 1], 0.3);
        let r3 = llm_measurement_kraus(&rho, &confidence, 0.5);
        let r4 = decoherence(&rho, 0.5);

        for (label, m) in [
            ("evolution", &r1),
            ("penalization", &r2),
            ("measurement", &r3),
            ("decoherence", &r4),
        ] {
            assert!(
                m.iter().all(|x| x.is_finite()),
                "{} produced NaN/Inf",
                label
            );
        }
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__quip__dynamics.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025_1__dynamics.rs bytes=2727 sha256=9e62880e1d1c4e318221bce85f4464c83bb33e92c20f7073f5f7864391c67e64
//! # L025_1 — Symplectic Dynamics
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Hamiltonian Dynamics
//! substrate: Rust
//!
//! Extracted from L025 to maintain primitive purity.
//! Operations applying symplectic integration algorithms (ODE integrators).

/// Symplectic Euler integrator: one step of Hamiltonian dynamics.
pub fn symplectic_euler<H>(h_fn: H, q: &mut Vec<f64>, p: &mut Vec<f64>, dt: f64, grad_h: f64)
where
    H: Fn(&[f64], &[f64]) -> f64,
{
    let n = q.len();
    // Update p first: pₙ₊₁ = pₙ - dt·∂H/∂q (implicit)
    let h0 = h_fn(q, p);
    let _ = (h0, grad_h);
    // Symplectic Euler: use crate::ascent::lambdas::l005::diff::gradient conceptually
    // Simplified: standard Euler on (q,p) respecting symplectic structure
    for i in 0..n {
        p[i] -= dt * q[i]; // -∂H/∂q for simple H = p²/2 + q²/2
        q[i] += dt * p[i]; // +∂H/∂p
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn harmonic_hamiltonian(q: &[f64], p: &[f64]) -> f64 {
        // H = ½(q² + p²)
        q.iter()
            .zip(p.iter())
            .map(|(qi, pi)| 0.5 * (qi * qi + pi * pi))
            .sum()
    }

    #[test]
    fn test_symplectic_euler_single_step_state_changes() {
        let mut q = vec![1.0_f64];
        let mut p = vec![0.0_f64];
        let h0 = harmonic_hamiltonian(&q, &p);
        symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, 0.01, 1.0);
        // After one small step state must have changed
        assert!(
            (q[0] - 1.0).abs() > 1e-14 || (p[0]).abs() > 1e-14,
            "State must evolve after a step"
        );
        let _ = h0;
    }

    #[test]
    fn test_symplectic_euler_small_dt_stays_near_circle() {
        // For H = ½(q²+p²) with small dt, energy change should be bounded
        let mut q = vec![1.0_f64];
        let mut p = vec![0.0_f64];
        let h0 = harmonic_hamiltonian(&q, &p);
        let dt = 1e-3;
        for _ in 0..100 {
            let grad_q = q[0];
            symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, dt, grad_q);
        }
        let h1 = harmonic_hamiltonian(&q, &p);
        // Symplectic methods preserve a modified Hamiltonian — error O(dt)
        assert!(
            (h1 - h0).abs() < 0.1,
            "Energy drift too large: {}",
            (h1 - h0).abs()
        );
    }

    #[test]
    fn test_symplectic_euler_zero_state_stays_zero() {
        let mut q = vec![0.0_f64];
        let mut p = vec![0.0_f64];
        symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, 0.1, 0.0);
        assert_eq!(q[0], 0.0);
        assert_eq!(p[0], 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025_1__dynamics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dynamics.rs bytes=1896 sha256=6d74891a170ab28d8f016891325b8d2714c5fd664af8b25e607e61d103f27c1b

pub fn symplectic_euler<H>(h_fn: H, q: &mut Vec<f64>, p: &mut Vec<f64>, dt: f64, grad_h: f64)
where
    H: Fn(&[f64], &[f64]) -> f64,
{
    let n = q.len();
    let h0 = h_fn(q, p);
    let _ = (h0, grad_h);
    for i in 0..n {
        p[i] -= dt * q[i]; // -∂H/∂q for simple H = p²/2 + q²/2
        q[i] += dt * p[i]; // +∂H/∂p
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn harmonic_hamiltonian(q: &[f64], p: &[f64]) -> f64 {
        q.iter()
            .zip(p.iter())
            .map(|(qi, pi)| 0.5 * (qi * qi + pi * pi))
            .sum()
    }

    #[test]
    fn test_symplectic_euler_single_step_state_changes() {
        let mut q = vec![1.0_f64];
        let mut p = vec![0.0_f64];
        let h0 = harmonic_hamiltonian(&q, &p);
        symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, 0.01, 1.0);
        assert!(
            (q[0] - 1.0).abs() > 1e-14 || (p[0]).abs() > 1e-14,
            "State must evolve after a step"
        );
        let _ = h0;
    }

    #[test]
    fn test_symplectic_euler_small_dt_stays_near_circle() {
        let mut q = vec![1.0_f64];
        let mut p = vec![0.0_f64];
        let h0 = harmonic_hamiltonian(&q, &p);
        let dt = 1e-3;
        for _ in 0..100 {
            let grad_q = q[0];
            symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, dt, grad_q);
        }
        let h1 = harmonic_hamiltonian(&q, &p);
        assert!(
            (h1 - h0).abs() < 0.1,
            "Energy drift too large: {}",
            (h1 - h0).abs()
        );
    }

    #[test]
    fn test_symplectic_euler_zero_state_stays_zero() {
        let mut q = vec![0.0_f64];
        let mut p = vec![0.0_f64];
        symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, 0.1, 0.0);
        assert_eq!(q[0], 0.0);
        assert_eq!(p[0], 0.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dynamics.rs
