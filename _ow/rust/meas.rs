// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l015__meas.rs bytes=10335 sha256=447b4eb2507c04586cd80836dbb50c9e93c774f20576ff6eef881d2afd102ecb
//! # L015 — Measure-Theoretic Probability: Lebesgue Integral & Radon-Nikodým
//!
//! status: Liquid
//! invariance_level: Tier 3
//! logic_system: Measure-Theoretic Probability
//! substrate: Rust
//!
//! ## Operators implemented
//!
//! | Operator                  | Definition                                          |
//! |---------------------------|-----------------------------------------------------|
//! | `lebesgue_integral`       | ∫ f dμ by Riemann approximation on a finite measure |
//! | `conditional_expectation` | E[f | G] on a finite σ-algebra partition            |
//! | `total_variation`         | TV(μ, ν) = sup_A |μ(A) − ν(A)|                    |
//! | `radon_nikodym_density`   | dν/dμ pointwise density (discrete)                  |
//! | `entropy_functional`      | H(μ) = −∫ f ln f dμ (differential entropy)         |
//! | `kl_divergence`           | D_KL(P ‖ Q) = Σ pᵢ ln(pᵢ/qᵢ) (discrete)          |
//!
//! ## Tower bridges
//!
//! ```text
//! down → l002 (numerical integration)
//! down → l003 (scalar arithmetic)
//! up → l015_1 (quantum measures — von Neumann entropy, purity)
//! up → l018 (normal distribution as a concrete measure)
//! ```
//!
//! Note: Von Neumann entropy and purity live in `l015_1/quantum_measures.rs`
//! (bridge to l097/sbe). This module handles the classical measure-theoretic layer.

// ---------------------------------------------------------------------------
// 1. Lebesgue Integral (Riemann approximation on a discrete measure)
// ---------------------------------------------------------------------------

/// Approximate ∫ f dμ via a Riemann sum on a regular grid [a, b].
///
/// For a Lebesgue integral this is exact when μ is Lebesgue measure and
/// f is Riemann-integrable. Uses the midpoint rule.
pub fn lebesgue_integral<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    assert!(n > 0 && b > a);
    let dx = (b - a) / n as f64;
    (0..n)
        .map(|i| {
            let mid = a + (i as f64 + 0.5) * dx;
            f(mid) * dx
        })
        .sum()
}

/// Lebesgue integral with respect to a discrete measure μ on atoms x.
///
/// ∫ f dμ = Σᵢ f(xᵢ) · μ({xᵢ})
pub fn discrete_integral<F: Fn(f64) -> f64>(f: F, atoms: &[f64], weights: &[f64]) -> f64 {
    atoms.iter().zip(weights).map(|(&x, &w)| f(x) * w).sum()
}

// ---------------------------------------------------------------------------
// 2. Conditional Expectation
// ---------------------------------------------------------------------------

/// Conditional expectation E[f | G] on a partition P of [0..n).
///
/// `partition[i]` = which cell atom i belongs to (0-indexed).
/// Returns a vector where result[i] = E[f | cell(i)].
pub fn conditional_expectation(f_values: &[f64], measure: &[f64], partition: &[usize]) -> Vec<f64> {
    let n = f_values.len();
    let n_cells = *partition.iter().max().unwrap_or(&0) + 1;

    let mut cell_mass = vec![0.0_f64; n_cells];
    let mut cell_integral = vec![0.0_f64; n_cells];

    for i in 0..n {
        let c = partition[i];
        cell_mass[c] += measure[i];
        cell_integral[c] += f_values[i] * measure[i];
    }

    // E[f | G](ω) = (∫_cell f dμ) / μ(cell)
    let cell_expectation: Vec<f64> = (0..n_cells)
        .map(|c| {
            if cell_mass[c] > f64::EPSILON {
                cell_integral[c] / cell_mass[c]
            } else {
                0.0
            }
        })
        .collect();

    (0..n).map(|i| cell_expectation[partition[i]]).collect()
}

// ---------------------------------------------------------------------------
// 3. Total Variation Distance
// ---------------------------------------------------------------------------

/// Total variation distance between two discrete probability measures P and Q.
///
/// TV(P, Q) = ½ Σᵢ |pᵢ − qᵢ|
///
/// Equivalent to supₐ |P(A) − Q(A)|.
pub fn total_variation(p: &[f64], q: &[f64]) -> f64 {
    0.5 * p.iter().zip(q).map(|(pi, qi)| (pi - qi).abs()).sum::<f64>()
}

// ---------------------------------------------------------------------------
// 4. Radon-Nikodým Density (discrete)
// ---------------------------------------------------------------------------

/// Radon-Nikodým derivative dν/dμ at each atom.
///
/// Defined where μ({xᵢ}) > 0.  Returns `None` at atoms where μ = 0 but ν > 0
/// (ν is not absolutely continuous w.r.t. μ at that point).
pub fn radon_nikodym_density(nu: &[f64], mu: &[f64]) -> Vec<Option<f64>> {
    nu.iter()
        .zip(mu)
        .map(|(&ni, &mi)| {
            if mi > f64::EPSILON {
                Some(ni / mi)
            } else if ni.abs() < f64::EPSILON {
                Some(0.0) // 0/0 convention: density = 0 on null set
            } else {
                None // ν ≪̸ μ at this atom
            }
        })
        .collect()
}

// ---------------------------------------------------------------------------
// 5. Differential Entropy
// ---------------------------------------------------------------------------

/// Shannon / differential entropy H(p) = −Σ pᵢ ln pᵢ (in nats).
///
/// Convention: 0 · ln 0 = 0.
pub fn entropy_functional(p: &[f64]) -> f64 {
    -p.iter()
        .filter(|&&pi| pi > f64::EPSILON)
        .map(|&pi| pi * pi.ln())
        .sum::<f64>()
}

// ---------------------------------------------------------------------------
// 6. KL Divergence
// ---------------------------------------------------------------------------

/// Kullback-Leibler divergence D_KL(P ‖ Q) = Σᵢ pᵢ · ln(pᵢ/qᵢ).
///
/// Returns `f64::INFINITY` where pᵢ > 0 and qᵢ = 0.
pub fn kl_divergence(p: &[f64], q: &[f64]) -> f64 {
    p.iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            if pi < f64::EPSILON {
                0.0
            } else if qi < f64::EPSILON {
                f64::INFINITY
            } else {
                pi * (pi / qi).ln()
            }
        })
        .sum()
}

// ---------------------------------------------------------------------------
// 7. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-8;

    // --- Lebesgue integral ---

    #[test]
    fn test_lebesgue_integral_constant() {
        // ∫₀¹ 3 dx = 3
        let val = lebesgue_integral(|_| 3.0, 0.0, 1.0, 1000);
        assert!((val - 3.0).abs() < 1e-6);
    }

    #[test]
    fn test_lebesgue_integral_quadratic() {
        // ∫₀¹ x² dx = 1/3
        let val = lebesgue_integral(|x| x * x, 0.0, 1.0, 10_000);
        assert!((val - 1.0 / 3.0).abs() < 1e-4, "Expected 1/3, got {}", val);
    }

    #[test]
    fn test_discrete_integral() {
        // Σᵢ i · (1/4) for i = 0..3 = (0+1+2+3)/4 = 1.5
        let atoms = [0.0_f64, 1.0, 2.0, 3.0];
        let weights = [0.25_f64; 4];
        let val = discrete_integral(|x| x, &atoms, &weights);
        assert!((val - 1.5).abs() < EPS);
    }

    // --- Conditional expectation ---

    #[test]
    fn test_conditional_expectation_trivial_partition() {
        // All atoms in one cell → E[f | trivial σ-algebra] = E[f]
        let f = [0.0_f64, 1.0, 2.0, 3.0];
        let mu = [0.25_f64; 4];
        let partition = [0usize; 4];
        let result = conditional_expectation(&f, &mu, &partition);
        // E[f] = 1.5
        for &v in &result {
            assert!((v - 1.5).abs() < EPS, "Expected 1.5, got {}", v);
        }
    }

    #[test]
    fn test_conditional_expectation_two_cells() {
        // Cell 0: atoms 0,1 with equal mass; Cell 1: atoms 2,3
        let f = [0.0_f64, 2.0, 4.0, 6.0];
        let mu = [0.25_f64; 4];
        let partition = [0usize, 0, 1, 1];
        let result = conditional_expectation(&f, &mu, &partition);
        assert!((result[0] - 1.0).abs() < EPS); // E[f | cell 0] = (0+2)/2 = 1
        assert!((result[2] - 5.0).abs() < EPS); // E[f | cell 1] = (4+6)/2 = 5
    }

    // --- Total variation ---

    #[test]
    fn test_total_variation_identical() {
        let p = [0.5_f64, 0.5];
        assert_eq!(total_variation(&p, &p), 0.0);
    }

    #[test]
    fn test_total_variation_disjoint() {
        // P = [1,0], Q = [0,1] → TV = 1
        let p = [1.0_f64, 0.0];
        let q = [0.0_f64, 1.0];
        assert!((total_variation(&p, &q) - 1.0).abs() < EPS);
    }

    // --- Radon-Nikodym ---

    #[test]
    fn test_radon_nikodym_uniform_change_of_measure() {
        // dν/dμ = constant when ν = c·μ
        let mu = [0.25_f64; 4];
        let nu: Vec<f64> = mu.iter().map(|x| 2.0 * x).collect();
        let densities = radon_nikodym_density(&nu, &mu);
        for d in densities {
            assert!((d.unwrap() - 2.0).abs() < EPS);
        }
    }

    #[test]
    fn test_radon_nikodym_singular() {
        // ν has mass where μ = 0 → None
        let mu = [1.0_f64, 0.0];
        let nu = [0.0_f64, 1.0];
        let d = radon_nikodym_density(&nu, &mu);
        assert_eq!(d[0].unwrap(), 0.0);
        assert!(d[1].is_none(), "Should be None for singular measure");
    }

    // --- Shannon entropy ---

    #[test]
    fn test_entropy_uniform_2() {
        // H(1/2, 1/2) = ln 2
        let p = [0.5_f64, 0.5];
        assert!((entropy_functional(&p) - 2.0_f64.ln()).abs() < EPS);
    }

    #[test]
    fn test_entropy_degenerate_is_zero() {
        // H(1, 0) = 0
        let p = [1.0_f64, 0.0];
        assert!(entropy_functional(&p).abs() < EPS);
    }

    // --- KL divergence ---

    #[test]
    fn test_kl_divergence_equal_is_zero() {
        let p = [0.4_f64, 0.6];
        assert!(kl_divergence(&p, &p).abs() < EPS);
    }

    #[test]
    fn test_kl_divergence_asymmetry() {
        let p = [0.9_f64, 0.1];
        let q = [0.5_f64, 0.5];
        let kl_pq = kl_divergence(&p, &q);
        let kl_qp = kl_divergence(&q, &p);
        assert!(kl_pq > 0.0);
        assert!(kl_qp > 0.0);
        // D_KL is not symmetric
        assert!((kl_pq - kl_qp).abs() > 1e-6, "KL should be asymmetric");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l015__meas.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__meas.rs bytes=5626 sha256=e3539137cb73dca4055516191ef8751c7b411bd7b770a8933a75e7336384d5fb


pub fn lebesgue_integral<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    assert!(n > 0 && b > a);
    let dx = (b - a) / n as f64;
    (0..n)
        .map(|i| {
            let mid = a + (i as f64 + 0.5) * dx;
            f(mid) * dx
        })
        .sum()
}

pub fn discrete_integral<F: Fn(f64) -> f64>(f: F, atoms: &[f64], weights: &[f64]) -> f64 {
    atoms.iter().zip(weights).map(|(&x, &w)| f(x) * w).sum()
}

pub fn conditional_expectation(f_values: &[f64], measure: &[f64], partition: &[usize]) -> Vec<f64> {
    let n = f_values.len();
    let n_cells = *partition.iter().max().unwrap_or(&0) + 1;

    let mut cell_mass = vec![0.0_f64; n_cells];
    let mut cell_integral = vec![0.0_f64; n_cells];

    for i in 0..n {
        let c = partition[i];
        cell_mass[c] += measure[i];
        cell_integral[c] += f_values[i] * measure[i];
    }

    let cell_expectation: Vec<f64> = (0..n_cells)
        .map(|c| {
            if cell_mass[c] > f64::EPSILON {
                cell_integral[c] / cell_mass[c]
            } else {
                0.0
            }
        })
        .collect();

    (0..n).map(|i| cell_expectation[partition[i]]).collect()
}

pub fn total_variation(p: &[f64], q: &[f64]) -> f64 {
    0.5 * p.iter().zip(q).map(|(pi, qi)| (pi - qi).abs()).sum::<f64>()
}

pub fn radon_nikodym_density(nu: &[f64], mu: &[f64]) -> Vec<Option<f64>> {
    nu.iter()
        .zip(mu)
        .map(|(&ni, &mi)| {
            if mi > f64::EPSILON {
                Some(ni / mi)
            } else if ni.abs() < f64::EPSILON {
                Some(0.0) // 0/0 convention: density = 0 on null set
            } else {
                None // ν ≪̸ μ at this atom
            }
        })
        .collect()
}

pub fn entropy_functional(p: &[f64]) -> f64 {
    -p.iter()
        .filter(|&&pi| pi > f64::EPSILON)
        .map(|&pi| pi * pi.ln())
        .sum::<f64>()
}

pub fn kl_divergence(p: &[f64], q: &[f64]) -> f64 {
    p.iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            if pi < f64::EPSILON {
                0.0
            } else if qi < f64::EPSILON {
                f64::INFINITY
            } else {
                pi * (pi / qi).ln()
            }
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-8;

    #[test]
    fn test_lebesgue_integral_constant() {
        let val = lebesgue_integral(|_| 3.0, 0.0, 1.0, 1000);
        assert!((val - 3.0).abs() < 1e-6);
    }

    #[test]
    fn test_lebesgue_integral_quadratic() {
        let val = lebesgue_integral(|x| x * x, 0.0, 1.0, 10_000);
        assert!((val - 1.0 / 3.0).abs() < 1e-4, "Expected 1/3, got {}", val);
    }

    #[test]
    fn test_discrete_integral() {
        let atoms = [0.0_f64, 1.0, 2.0, 3.0];
        let weights = [0.25_f64; 4];
        let val = discrete_integral(|x| x, &atoms, &weights);
        assert!((val - 1.5).abs() < EPS);
    }

    #[test]
    fn test_conditional_expectation_trivial_partition() {
        let f = [0.0_f64, 1.0, 2.0, 3.0];
        let mu = [0.25_f64; 4];
        let partition = [0usize; 4];
        let result = conditional_expectation(&f, &mu, &partition);
        for &v in &result {
            assert!((v - 1.5).abs() < EPS, "Expected 1.5, got {}", v);
        }
    }

    #[test]
    fn test_conditional_expectation_two_cells() {
        let f = [0.0_f64, 2.0, 4.0, 6.0];
        let mu = [0.25_f64; 4];
        let partition = [0usize, 0, 1, 1];
        let result = conditional_expectation(&f, &mu, &partition);
        assert!((result[0] - 1.0).abs() < EPS); // E[f | cell 0] = (0+2)/2 = 1
        assert!((result[2] - 5.0).abs() < EPS); // E[f | cell 1] = (4+6)/2 = 5
    }

    #[test]
    fn test_total_variation_identical() {
        let p = [0.5_f64, 0.5];
        assert_eq!(total_variation(&p, &p), 0.0);
    }

    #[test]
    fn test_total_variation_disjoint() {
        let p = [1.0_f64, 0.0];
        let q = [0.0_f64, 1.0];
        assert!((total_variation(&p, &q) - 1.0).abs() < EPS);
    }

    #[test]
    fn test_radon_nikodym_uniform_change_of_measure() {
        let mu = [0.25_f64; 4];
        let nu: Vec<f64> = mu.iter().map(|x| 2.0 * x).collect();
        let densities = radon_nikodym_density(&nu, &mu);
        for d in densities {
            assert!((d.unwrap() - 2.0).abs() < EPS);
        }
    }

    #[test]
    fn test_radon_nikodym_singular() {
        let mu = [1.0_f64, 0.0];
        let nu = [0.0_f64, 1.0];
        let d = radon_nikodym_density(&nu, &mu);
        assert_eq!(d[0].unwrap(), 0.0);
        assert!(d[1].is_none(), "Should be None for singular measure");
    }

    #[test]
    fn test_entropy_uniform_2() {
        let p = [0.5_f64, 0.5];
        assert!((entropy_functional(&p) - 2.0_f64.ln()).abs() < EPS);
    }

    #[test]
    fn test_entropy_degenerate_is_zero() {
        let p = [1.0_f64, 0.0];
        assert!(entropy_functional(&p).abs() < EPS);
    }

    #[test]
    fn test_kl_divergence_equal_is_zero() {
        let p = [0.4_f64, 0.6];
        assert!(kl_divergence(&p, &p).abs() < EPS);
    }

    #[test]
    fn test_kl_divergence_asymmetry() {
        let p = [0.9_f64, 0.1];
        let q = [0.5_f64, 0.5];
        let kl_pq = kl_divergence(&p, &q);
        let kl_qp = kl_divergence(&q, &p);
        assert!(kl_pq > 0.0);
        assert!(kl_qp > 0.0);
        assert!((kl_pq - kl_qp).abs() > 1e-6, "KL should be asymmetric");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__meas.rs
