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
