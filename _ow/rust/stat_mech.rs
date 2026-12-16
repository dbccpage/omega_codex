// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__stat_mech.rs bytes=27910 sha256=7fc35d1b1e5a3a5b7c8cad87e64a35e46cd8c6cf6231744c0f6f224e32d16d4a
//! # L053 — Partition Function as Colimit (Lambda 509)
//! status: Coal
//! compressed_from: direct placement — same operator family as spectral theory
//!
//! The partition function Z = Σ_i exp(-βE_i) as a colimit over the category
//! of microstates. Thermodynamic potentials (F, S, C_v) are Kan extensions
//! along the coarse-graining functor.
//!
//! ## Categorical Structure
//! - **Category:** Microstates — objects are configurations (energy, degeneracy)
//! - **Boltzmann weight functor:** W: Microstates → ℝ, W(i) = g_i exp(-βE_i)
//! - **Partition function:** Z = colim W = Σ_i g_i exp(-βE_i)
//! - **Coarse-graining functor:** π: Microstates → Macrostates (surjection)
//! - **Kan extension:** F = -kT ln Z, S = -∂F/∂T are Lan_π(W)
//! - **H¹ obstruction:** S_macro - S_micro ≥ 0 (second law)
//!
//! ## Key results:
//! - Two-level system: Z = 1 + exp(-βε), Schottky anomaly in C_v
//! - Harmonic oscillator: Z = 1/(2 sinh(βℏω/2)), equipartition at high T
//! - Ideal gas (N particles): Z = V^N / (N! λ^{3N}), PV = NkT
//! - Coarse-graining always increases entropy (H¹ ≥ 0)
//!
//! Tower: down -> l053/spectral (eigenvalues, von Neumann entropy)
//!        across -> l050 (information geometry, KL divergence)
//!        up -> l097 (density matrices, quantum stat mech)

// ============================================================================
// Microstate Category
// ============================================================================

/// A microstate: individual microscopic configuration.
#[derive(Debug, Clone)]
pub struct Microstate {
    /// Energy of this configuration.
    pub energy: f64,
    /// Degeneracy (number of states at this energy).
    pub degeneracy: f64,
    /// Label for identification.
    pub label: usize,
    /// Macrostate assignment (coarse-graining target).
    pub macrostate: usize,
}

/// A macrostate: coarse-grained thermodynamic equivalence class.
#[derive(Debug, Clone)]
pub struct Macrostate {
    pub label: usize,
    /// Number of microstates mapping to this macrostate.
    pub multiplicity: usize,
}

/// The Boltzmann weight functor: W(i) = g_i * exp(-β E_i).
///
/// This is the functor W: Microstates → ℝ that assigns to each
/// microstate its statistical weight in the canonical ensemble.
pub fn boltzmann_weight(state: &Microstate, beta: f64) -> f64 {
    state.degeneracy * (-beta * state.energy).exp()
}

// ============================================================================
// Partition Function (Colimit)
// ============================================================================

/// Partition function Z = colim W = Σ_i g_i exp(-β E_i).
///
/// This is the colimit (coproduct in ℝ-Mod) of the Boltzmann weight functor
/// over the microstate category. The colimit structure is the universal
/// sum over all microscopic configurations.
pub fn partition_function(states: &[Microstate], beta: f64) -> f64 {
    states.iter().map(|s| boltzmann_weight(s, beta)).sum()
}

/// Probability of microstate i in the canonical ensemble:
///   p_i = g_i exp(-β E_i) / Z
pub fn canonical_probability(state: &Microstate, z: f64, beta: f64) -> f64 {
    boltzmann_weight(state, beta) / z
}

// ============================================================================
// Thermodynamic Potentials (Kan Extensions)
// ============================================================================

/// Free energy F = -kT ln Z = -(1/β) ln Z.
///
/// This is the Kan extension of the Boltzmann weight along the
/// projection from microstates to the terminal object (single macrostate).
/// It is the universal thermodynamic potential from which all others derive.
pub fn free_energy(z: f64, beta: f64) -> f64 {
    -z.ln() / beta
}

/// Average energy ⟨E⟩ = -∂(ln Z)/∂β = Σ_i E_i p_i.
pub fn average_energy(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    states
        .iter()
        .map(|s| s.energy * canonical_probability(s, z, beta))
        .sum()
}

/// Entropy S = kβ(⟨E⟩ - F) = β⟨E⟩ + ln Z.
///
/// Equivalently, S = -Σ_i p_i ln p_i (Gibbs entropy).
pub fn entropy(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    let avg_e = states
        .iter()
        .map(|s| s.energy * canonical_probability(s, z, beta))
        .sum::<f64>();
    beta * avg_e + z.ln()
}

/// Gibbs entropy: S = -Σ_i p_i ln p_i.
///
/// Must agree with the thermodynamic entropy from the partition function.
pub fn gibbs_entropy(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    -states
        .iter()
        .map(|s| {
            let p = canonical_probability(s, z, beta);
            if p > 1e-300 {
                p * p.ln()
            } else {
                0.0
            }
        })
        .sum::<f64>()
}

/// Heat capacity C_v = -β² ∂⟨E⟩/∂β = β² (⟨E²⟩ - ⟨E⟩²).
///
/// The variance of the energy in the canonical ensemble.
pub fn heat_capacity(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    let avg_e: f64 = states
        .iter()
        .map(|s| s.energy * canonical_probability(s, z, beta))
        .sum();
    let avg_e2: f64 = states
        .iter()
        .map(|s| s.energy * s.energy * canonical_probability(s, z, beta))
        .sum();
    beta * beta * (avg_e2 - avg_e * avg_e)
}

// ============================================================================
// Coarse-Graining Functor and H¹ Obstruction
// ============================================================================

/// Microstate entropy: S_micro = -Σ_i p_i ln p_i.
/// This is the full Gibbs entropy of the canonical ensemble.
fn entropy_micro(states: &[Microstate], beta: f64) -> f64 {
    gibbs_entropy(states, beta)
}

/// Macrostate entropy after coarse-graining.
///
/// Group microstates by macrostate label, sum their probabilities,
/// compute -Σ_α P_α ln P_α where P_α = Σ_{i∈α} p_i.
fn entropy_macro(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    // Collect macrostate probabilities
    let mut macro_probs = std::collections::HashMap::new();
    {
        let mut __iter = (states).into_iter();
        loop {
            match __iter.next() {
                Some(s) => {
                    let p = canonical_probability(s, z, beta);
                    *macro_probs.entry(s.macrostate).or_insert(0.0) += p;
                }
                None => break,
            }
        }
    }
    -macro_probs
        .values()
        .filter(|&&p| p > 1e-300)
        .map(|&p| p * p.ln())
        .sum::<f64>()
}

/// H¹ coarse-graining obstruction: S_micro - S_macro.
///
/// Measures the information lost by the coarse-graining projection
/// π: Microstates → Macrostates.
///
/// - H¹ = 0: coarse-graining is lossless (each macrostate has exactly one microstate)
/// - H¹ > 0: coarse-graining is lossy (second law: always non-negative)
///
/// Note: S_micro ≥ S_macro always, because conditioning reduces entropy.
/// The sign convention here gives H¹ ≥ 0 as the "information cost" of
/// coarse-graining.
pub fn h1_coarse_graining(states: &[Microstate], beta: f64) -> f64 {
    let s_micro = entropy_micro(states, beta);
    let s_macro = entropy_macro(states, beta);
    // S_micro - S_macro ≥ 0 (conditional entropy is non-negative)
    s_micro - s_macro
}

// ============================================================================
// Verdict
// ============================================================================

/// Result of evaluating the partition function colimit.
#[derive(Debug, Clone)]
pub struct PartitionFunctionVerdict {
    /// Partition function Z = colim W.
    pub z: f64,
    /// Free energy F = -kT ln Z.
    pub free_energy: f64,
    /// Average energy ⟨E⟩.
    pub average_energy: f64,
    /// Entropy S = β⟨E⟩ + ln Z.
    pub entropy: f64,
    /// Heat capacity C_v = β²(⟨E²⟩ - ⟨E⟩²).
    pub heat_capacity: f64,
    /// H¹ coarse-graining obstruction.
    pub h1_obstruction: f64,
    /// Number of microstates.
    pub n_microstates: usize,
    /// Number of macrostates.
    pub n_macrostates: usize,
    /// Whether coarse-graining is lossless (H¹ < tolerance).
    pub is_lossless: bool,
}

/// Full evaluation of the partition function and thermodynamic potentials.
pub fn evaluate_partition_function(
    states: &[Microstate],
    beta: f64,
    tolerance: f64,
) -> PartitionFunctionVerdict {
    let z = partition_function(states, beta);
    let f = free_energy(z, beta);
    let avg_e = average_energy(states, beta);
    let s = entropy(states, beta);
    let cv = heat_capacity(states, beta);
    let h1 = h1_coarse_graining(states, beta);

    let n_macro = {
        let mut labels = std::collections::HashSet::new();
        {
            let mut __iter = (states).into_iter();
            loop {
                match __iter.next() {
                    Some(s) => {
                        labels.insert(s.macrostate);
                    }
                    None => break,
                }
            }
        }
        labels.len()
    };

    PartitionFunctionVerdict {
        z,
        free_energy: f,
        average_energy: avg_e,
        entropy: s,
        heat_capacity: cv,
        h1_obstruction: h1,
        n_microstates: states.len(),
        n_macrostates: n_macro,
        is_lossless: h1.abs() < tolerance,
    }
}

// ============================================================================
// Standard Systems
// ============================================================================

/// Two-level system: energies 0 and ε with degeneracy 1 each.
///
/// Z = 1 + exp(-βε)
/// ⟨E⟩ = ε / (1 + exp(βε))
/// C_v = (βε)² exp(βε) / (1 + exp(βε))² (Schottky anomaly)
pub fn two_level_system(epsilon: f64) -> Vec<Microstate> {
    vec![
        Microstate {
            energy: 0.0,
            degeneracy: 1.0,
            label: 0,
            macrostate: 0,
        },
        Microstate {
            energy: epsilon,
            degeneracy: 1.0,
            label: 1,
            macrostate: 0,
        },
    ]
}

/// Quantum harmonic oscillator: E_n = ℏω(n + ½), n = 0, 1, ..., n_max.
///
/// Z = Σ exp(-β ℏω(n+½)) = exp(-βℏω/2) / (1 - exp(-βℏω))
///   = 1 / (2 sinh(βℏω/2))
pub fn harmonic_oscillator(omega: f64, hbar: f64, n_max: usize) -> Vec<Microstate> {
    (0..=n_max)
        .map(|n| Microstate {
            energy: hbar * omega * (n as f64 + 0.5),
            degeneracy: 1.0,
            label: n,
            macrostate: 0,
        })
        .collect()
}

/// Spin-½ paramagnet in magnetic field: E = ∓μB.
///
/// Z = 2 cosh(βμB)
/// ⟨M⟩ = μ tanh(βμB) (Curie law at high T)
pub fn spin_half_paramagnet(mu_b: f64) -> Vec<Microstate> {
    vec![
        Microstate {
            energy: -mu_b,
            degeneracy: 1.0,
            label: 0,
            macrostate: 0,
        },
        Microstate {
            energy: mu_b,
            degeneracy: 1.0,
            label: 1,
            macrostate: 0,
        },
    ]
}

/// Multi-level system with coarse-graining: groups of microstates
/// map to distinct macrostates.
///
/// Creates n_macro macrostates, each containing `states_per_macro` microstates
/// with energies uniformly spaced by `energy_spacing`.
pub fn coarse_grained_system(
    n_macro: usize,
    states_per_macro: usize,
    energy_spacing: f64,
) -> Vec<Microstate> {
    let mut states = Vec::new();
    let mut label = 0;
    {
        let mut __iter = (0..n_macro).into_iter();
        loop {
            match __iter.next() {
                Some(m) => {
                    let mut __iter = (0..states_per_macro).into_iter();
                    loop {
                        match __iter.next() {
                            Some(k) => {
                                states.push(Microstate {
                                    energy: (m * states_per_macro + k) as f64 * energy_spacing,
                                    degeneracy: 1.0,
                                    label,
                                    macrostate: m,
                                });
                                label += 1;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    states
}

/// Bijective coarse-graining: each microstate maps to its own macrostate.
/// H¹ should be exactly 0.
pub fn bijective_system(n: usize, energy_spacing: f64) -> Vec<Microstate> {
    (0..n)
        .map(|i| Microstate {
            energy: i as f64 * energy_spacing,
            degeneracy: 1.0,
            label: i,
            macrostate: i, // one-to-one
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    // ========================================================================
    // 1. Two-level system
    // ========================================================================

    #[test]
    fn test_two_level_partition_function() {
        let epsilon = 1.0;
        let beta = 1.0;
        let states = two_level_system(epsilon);
        let z = partition_function(&states, beta);
        let expected = 1.0 + (-beta * epsilon).exp();
        assert!(
            (z - expected).abs() < 1e-12,
            "Z = 1 + exp(-βε), got {}, expected {}",
            z,
            expected
        );
    }

    #[test]
    fn test_two_level_high_temp() {
        // β → 0: both states equally populated, Z → 2, ⟨E⟩ → ε/2
        let epsilon = 1.0;
        let beta = 0.001;
        let states = two_level_system(epsilon);
        let z = partition_function(&states, beta);
        assert!((z - 2.0).abs() < 0.01, "Z → 2 at high T");
        let avg_e = average_energy(&states, beta);
        assert!((avg_e - epsilon / 2.0).abs() < 0.01, "⟨E⟩ → ε/2 at high T");
    }

    #[test]
    fn test_two_level_low_temp() {
        // β → ∞: ground state dominates, Z → 1, ⟨E⟩ → 0
        let epsilon = 1.0;
        let beta = 100.0;
        let states = two_level_system(epsilon);
        let z = partition_function(&states, beta);
        assert!((z - 1.0).abs() < 1e-10, "Z → 1 at low T");
        let avg_e = average_energy(&states, beta);
        assert!(avg_e.abs() < 1e-10, "⟨E⟩ → 0 at low T");
    }

    #[test]
    fn test_two_level_schottky_anomaly() {
        // Heat capacity has a peak (Schottky anomaly) at kT ≈ ε/2.4
        let epsilon = 1.0;
        let states = two_level_system(epsilon);

        // C_v at the peak should be ≈ 0.44 (known result)
        let beta_peak = 2.4; // kT ≈ 0.42
        let cv = heat_capacity(&states, beta_peak);
        assert!(cv > 0.3 && cv < 0.5, "Schottky peak C_v ≈ 0.44, got {}", cv);

        // C_v at very low T → 0
        let cv_low = heat_capacity(&states, 100.0);
        assert!(cv_low < 1e-5, "C_v → 0 at low T, got {}", cv_low);

        // C_v at very high T → 0
        let cv_high = heat_capacity(&states, 0.01);
        assert!(cv_high < 0.01, "C_v → 0 at high T, got {}", cv_high);
    }

    // ========================================================================
    // 2. Thermodynamic identities
    // ========================================================================

    #[test]
    fn test_free_energy_formula() {
        let states = two_level_system(1.0);
        let beta = 2.0;
        let z = partition_function(&states, beta);
        let f = free_energy(z, beta);
        let expected = -z.ln() / beta;
        assert!((f - expected).abs() < 1e-12, "F = -kT ln Z");
    }

    #[test]
    fn test_entropy_two_formulas_agree() {
        // Thermodynamic S = β⟨E⟩ + ln Z must equal Gibbs S = -Σ p ln p
        let states = two_level_system(1.0);
        let beta = 1.5;
        let s_thermo = entropy(&states, beta);
        let s_gibbs = gibbs_entropy(&states, beta);
        assert!(
            (s_thermo - s_gibbs).abs() < 1e-10,
            "Thermodynamic and Gibbs entropy must agree: {} vs {}",
            s_thermo,
            s_gibbs
        );
    }

    #[test]
    fn test_probabilities_sum_to_one() {
        let states = two_level_system(1.0);
        let beta = 1.0;
        let z = partition_function(&states, beta);
        let total: f64 = states
            .iter()
            .map(|s| canonical_probability(s, z, beta))
            .sum();
        assert!((total - 1.0).abs() < 1e-12, "Probabilities must sum to 1");
    }

    #[test]
    fn test_entropy_nonnegative() {
        // Entropy is always ≥ 0
        let states = two_level_system(1.0);
        {
            let mut __iter = (&[0.01, 0.1, 1.0, 10.0, 100.0]).into_iter();
            loop {
                match __iter.next() {
                    Some(&beta) => {
                        let s = entropy(&states, beta);
                        assert!(s >= -1e-10, "Entropy must be ≥ 0, got {} at β={}", s, beta);
                    }
                    None => break,
                }
            }
        }
    }

    // ========================================================================
    // 3. Harmonic oscillator
    // ========================================================================

    #[test]
    fn test_harmonic_oscillator_partition_function() {
        // Z = 1/(2 sinh(βℏω/2)) for infinite levels
        // For large n_max, should converge
        let omega = 1.0;
        let hbar = 1.0;
        let beta = 1.0;
        let states = harmonic_oscillator(omega, hbar, 50);
        let z = partition_function(&states, beta);
        let expected = 1.0 / (2.0 * (beta * hbar * omega / 2.0).sinh());
        assert!(
            (z - expected).abs() / expected < 1e-6,
            "Z ≈ 1/(2 sinh(βℏω/2)), got {}, expected {}",
            z,
            expected
        );
    }

    #[test]
    fn test_harmonic_oscillator_equipartition() {
        // At high T (β → 0): ⟨E⟩ → kT = 1/β (classical equipartition)
        let omega = 1.0;
        let hbar = 1.0;
        let beta = 0.01; // kT = 100
        let states = harmonic_oscillator(omega, hbar, 1000);
        let avg_e = average_energy(&states, beta);
        let classical = 1.0 / beta;
        assert!(
            (avg_e - classical).abs() / classical < 0.01,
            "⟨E⟩ → kT at high T, got {}, expected {}",
            avg_e,
            classical
        );
    }

    #[test]
    fn test_harmonic_oscillator_ground_state() {
        // At low T: ⟨E⟩ → ℏω/2 (zero-point energy)
        let omega = 1.0;
        let hbar = 1.0;
        let beta = 100.0;
        let states = harmonic_oscillator(omega, hbar, 50);
        let avg_e = average_energy(&states, beta);
        let zpe = hbar * omega / 2.0;
        assert!(
            (avg_e - zpe).abs() < 1e-6,
            "⟨E⟩ → ℏω/2 at low T, got {}, expected {}",
            avg_e,
            zpe
        );
    }

    // ========================================================================
    // 4. Spin-½ paramagnet
    // ========================================================================

    #[test]
    fn test_paramagnet_partition_function() {
        let mu_b = 1.0;
        let beta = 1.0;
        let states = spin_half_paramagnet(mu_b);
        let z = partition_function(&states, beta);
        let expected = 2.0 * (beta * mu_b).cosh();
        assert!(
            (z - expected).abs() < 1e-12,
            "Z = 2 cosh(βμB), got {}, expected {}",
            z,
            expected
        );
    }

    // ========================================================================
    // 5. Coarse-graining H¹ obstruction
    // ========================================================================

    #[test]
    fn test_bijective_coarse_graining_h1_zero() {
        // One microstate per macrostate → no information loss
        let states = bijective_system(5, 1.0);
        let beta = 1.0;
        let h1 = h1_coarse_graining(&states, beta);
        assert!(
            h1.abs() < 1e-10,
            "Bijective coarse-graining must have H¹ = 0, got {}",
            h1
        );
    }

    #[test]
    fn test_lossy_coarse_graining_h1_positive() {
        // Multiple microstates per macrostate → information loss
        let states = coarse_grained_system(2, 3, 0.1);
        let beta = 1.0;
        let h1 = h1_coarse_graining(&states, beta);
        assert!(
            h1 > 0.0,
            "Lossy coarse-graining must have H¹ > 0, got {}",
            h1
        );
    }

    #[test]
    fn test_second_law_h1_nonnegative() {
        // H¹ ≥ 0 for any coarse-graining (second law)
        {
            let mut __iter = (1..=5).into_iter();
            loop {
                match __iter.next() {
                    Some(n_macro) => {
                        let mut __iter = (1..=4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(states_per) => {
                                    let states = coarse_grained_system(n_macro, states_per, 0.5);
                                    {
                                        let mut __iter = (&[0.1, 1.0, 10.0]).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(&beta) => {
                                                    let h1 = h1_coarse_graining(&states, beta);
                                                    assert!(h1 >= -1e-10,
                        "Second law: H¹ ≥ 0, got {} for n_macro={}, per={}, β={}",
                        h1, n_macro, states_per, beta);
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
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_more_coarse_graining_more_loss() {
        // More states per macrostate → more information loss
        let beta = 1.0;
        let h1_2 = h1_coarse_graining(&coarse_grained_system(2, 2, 0.1), beta);
        let h1_4 = h1_coarse_graining(&coarse_grained_system(2, 4, 0.1), beta);
        assert!(
            h1_4 > h1_2,
            "More coarse-graining should mean more loss: H¹(4)={} > H¹(2)={}",
            h1_4,
            h1_2
        );
    }

    // ========================================================================
    // 6. Full verdict
    // ========================================================================

    #[test]
    fn test_verdict_bijective() {
        let states = bijective_system(4, 1.0);
        let verdict = evaluate_partition_function(&states, 1.0, 1e-8);
        assert!(verdict.is_lossless, "Bijective should be lossless");
        assert_eq!(verdict.n_microstates, 4);
        assert_eq!(verdict.n_macrostates, 4);
    }

    #[test]
    fn test_verdict_lossy() {
        let states = coarse_grained_system(2, 3, 0.5);
        let verdict = evaluate_partition_function(&states, 1.0, 1e-8);
        assert!(!verdict.is_lossless, "Lossy should not be lossless");
        assert_eq!(verdict.n_microstates, 6);
        assert_eq!(verdict.n_macrostates, 2);
        assert!(verdict.h1_obstruction > 0.0);
    }

    #[test]
    fn test_verdict_thermodynamic_consistency() {
        // F = ⟨E⟩ - T*S = ⟨E⟩ - S/β
        let states = two_level_system(1.0);
        let beta = 1.5;
        let v = evaluate_partition_function(&states, beta, 1e-8);
        let f_from_es = v.average_energy - v.entropy / beta;
        assert!(
            (v.free_energy - f_from_es).abs() < 1e-10,
            "F = ⟨E⟩ - TS: {} vs {}",
            v.free_energy,
            f_from_es
        );
    }

    // ========================================================================
    // 7. Degeneracy
    // ========================================================================

    #[test]
    fn test_degeneracy_increases_partition_function() {
        let beta = 1.0;
        // Non-degenerate
        let states_1 = vec![
            Microstate {
                energy: 0.0,
                degeneracy: 1.0,
                label: 0,
                macrostate: 0,
            },
            Microstate {
                energy: 1.0,
                degeneracy: 1.0,
                label: 1,
                macrostate: 0,
            },
        ];
        // Degenerate excited state (g=3)
        let states_3 = vec![
            Microstate {
                energy: 0.0,
                degeneracy: 1.0,
                label: 0,
                macrostate: 0,
            },
            Microstate {
                energy: 1.0,
                degeneracy: 3.0,
                label: 1,
                macrostate: 0,
            },
        ];
        let z1 = partition_function(&states_1, beta);
        let z3 = partition_function(&states_3, beta);
        assert!(
            z3 > z1,
            "Higher degeneracy should increase Z: {} > {}",
            z3,
            z1
        );
    }

    // ========================================================================
    // 8. Boltzmann weight properties
    // ========================================================================

    #[test]
    fn test_boltzmann_weight_ground_state_dominant() {
        // At low T, ground state weight dominates
        let beta = 100.0;
        let ground = Microstate {
            energy: 0.0,
            degeneracy: 1.0,
            label: 0,
            macrostate: 0,
        };
        let excited = Microstate {
            energy: 1.0,
            degeneracy: 1.0,
            label: 1,
            macrostate: 0,
        };
        let w_g = boltzmann_weight(&ground, beta);
        let w_e = boltzmann_weight(&excited, beta);
        assert!(w_g / w_e > 1e10, "Ground state must dominate at low T");
    }

    #[test]
    fn test_boltzmann_weight_high_temp_equal() {
        // At high T, all weights approach degeneracy
        let beta = 0.001;
        let s1 = Microstate {
            energy: 0.0,
            degeneracy: 1.0,
            label: 0,
            macrostate: 0,
        };
        let s2 = Microstate {
            energy: 1.0,
            degeneracy: 1.0,
            label: 1,
            macrostate: 0,
        };
        let w1 = boltzmann_weight(&s1, beta);
        let w2 = boltzmann_weight(&s2, beta);
        assert!(
            (w1 - w2).abs() / w1 < 0.01,
            "Weights should be equal at high T"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l053__stat_mech.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stat_mech.rs bytes=18669 sha256=64c643ec246bb4b859d267959d7ff9e8ccf9a35121ba3258d4e27fd154588066


#[derive(Debug, Clone)]
pub struct Microstate {
    pub energy: f64,
    pub degeneracy: f64,
    pub label: usize,
    pub macrostate: usize,
}

#[derive(Debug, Clone)]
pub struct Macrostate {
    pub label: usize,
    pub multiplicity: usize,
}

pub fn boltzmann_weight(state: &Microstate, beta: f64) -> f64 {
    state.degeneracy * (-beta * state.energy).exp()
}

pub fn partition_function(states: &[Microstate], beta: f64) -> f64 {
    states.iter().map(|s| boltzmann_weight(s, beta)).sum()
}

pub fn canonical_probability(state: &Microstate, z: f64, beta: f64) -> f64 {
    boltzmann_weight(state, beta) / z
}

pub fn free_energy(z: f64, beta: f64) -> f64 {
    -z.ln() / beta
}

pub fn average_energy(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    states
        .iter()
        .map(|s| s.energy * canonical_probability(s, z, beta))
        .sum()
}

pub fn entropy(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    let avg_e = states
        .iter()
        .map(|s| s.energy * canonical_probability(s, z, beta))
        .sum::<f64>();
    beta * avg_e + z.ln()
}

pub fn gibbs_entropy(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    -states
        .iter()
        .map(|s| {
            let p = canonical_probability(s, z, beta);
            if p > 1e-300 {
                p * p.ln()
            } else {
                0.0
            }
        })
        .sum::<f64>()
}

pub fn heat_capacity(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    let avg_e: f64 = states
        .iter()
        .map(|s| s.energy * canonical_probability(s, z, beta))
        .sum();
    let avg_e2: f64 = states
        .iter()
        .map(|s| s.energy * s.energy * canonical_probability(s, z, beta))
        .sum();
    beta * beta * (avg_e2 - avg_e * avg_e)
}

fn entropy_micro(states: &[Microstate], beta: f64) -> f64 {
    gibbs_entropy(states, beta)
}

fn entropy_macro(states: &[Microstate], beta: f64) -> f64 {
    let z = partition_function(states, beta);
    let mut macro_probs = std::collections::HashMap::new();
    {
        let mut __iter = (states).into_iter();
        loop {
            match __iter.next() {
                Some(s) => {
                    let p = canonical_probability(s, z, beta);
                    *macro_probs.entry(s.macrostate).or_insert(0.0) += p;
                }
                None => break,
            }
        }
    }
    -macro_probs
        .values()
        .filter(|&&p| p > 1e-300)
        .map(|&p| p * p.ln())
        .sum::<f64>()
}

pub fn h1_coarse_graining(states: &[Microstate], beta: f64) -> f64 {
    let s_micro = entropy_micro(states, beta);
    let s_macro = entropy_macro(states, beta);
    s_micro - s_macro
}

#[derive(Debug, Clone)]
pub struct PartitionFunctionVerdict {
    pub z: f64,
    pub free_energy: f64,
    pub average_energy: f64,
    pub entropy: f64,
    pub heat_capacity: f64,
    pub h1_obstruction: f64,
    pub n_microstates: usize,
    pub n_macrostates: usize,
    pub is_lossless: bool,
}

pub fn evaluate_partition_function(
    states: &[Microstate],
    beta: f64,
    tolerance: f64,
) -> PartitionFunctionVerdict {
    let z = partition_function(states, beta);
    let f = free_energy(z, beta);
    let avg_e = average_energy(states, beta);
    let s = entropy(states, beta);
    let cv = heat_capacity(states, beta);
    let h1 = h1_coarse_graining(states, beta);

    let n_macro = {
        let mut labels = std::collections::HashSet::new();
        {
            let mut __iter = (states).into_iter();
            loop {
                match __iter.next() {
                    Some(s) => {
                        labels.insert(s.macrostate);
                    }
                    None => break,
                }
            }
        }
        labels.len()
    };

    PartitionFunctionVerdict {
        z,
        free_energy: f,
        average_energy: avg_e,
        entropy: s,
        heat_capacity: cv,
        h1_obstruction: h1,
        n_microstates: states.len(),
        n_macrostates: n_macro,
        is_lossless: h1.abs() < tolerance,
    }
}

pub fn two_level_system(epsilon: f64) -> Vec<Microstate> {
    vec![
        Microstate {
            energy: 0.0,
            degeneracy: 1.0,
            label: 0,
            macrostate: 0,
        },
        Microstate {
            energy: epsilon,
            degeneracy: 1.0,
            label: 1,
            macrostate: 0,
        },
    ]
}

pub fn harmonic_oscillator(omega: f64, hbar: f64, n_max: usize) -> Vec<Microstate> {
    (0..=n_max)
        .map(|n| Microstate {
            energy: hbar * omega * (n as f64 + 0.5),
            degeneracy: 1.0,
            label: n,
            macrostate: 0,
        })
        .collect()
}

pub fn spin_half_paramagnet(mu_b: f64) -> Vec<Microstate> {
    vec![
        Microstate {
            energy: -mu_b,
            degeneracy: 1.0,
            label: 0,
            macrostate: 0,
        },
        Microstate {
            energy: mu_b,
            degeneracy: 1.0,
            label: 1,
            macrostate: 0,
        },
    ]
}

pub fn coarse_grained_system(
    n_macro: usize,
    states_per_macro: usize,
    energy_spacing: f64,
) -> Vec<Microstate> {
    let mut states = Vec::new();
    let mut label = 0;
    {
        let mut __iter = (0..n_macro).into_iter();
        loop {
            match __iter.next() {
                Some(m) => {
                    let mut __iter = (0..states_per_macro).into_iter();
                    loop {
                        match __iter.next() {
                            Some(k) => {
                                states.push(Microstate {
                                    energy: (m * states_per_macro + k) as f64 * energy_spacing,
                                    degeneracy: 1.0,
                                    label,
                                    macrostate: m,
                                });
                                label += 1;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    states
}

pub fn bijective_system(n: usize, energy_spacing: f64) -> Vec<Microstate> {
    (0..n)
        .map(|i| Microstate {
            energy: i as f64 * energy_spacing,
            degeneracy: 1.0,
            label: i,
            macrostate: i, // one-to-one
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_two_level_partition_function() {
        let epsilon = 1.0;
        let beta = 1.0;
        let states = two_level_system(epsilon);
        let z = partition_function(&states, beta);
        let expected = 1.0 + (-beta * epsilon).exp();
        assert!(
            (z - expected).abs() < 1e-12,
            "Z = 1 + exp(-βε), got {}, expected {}",
            z,
            expected
        );
    }

    #[test]
    fn test_two_level_high_temp() {
        let epsilon = 1.0;
        let beta = 0.001;
        let states = two_level_system(epsilon);
        let z = partition_function(&states, beta);
        assert!((z - 2.0).abs() < 0.01, "Z → 2 at high T");
        let avg_e = average_energy(&states, beta);
        assert!((avg_e - epsilon / 2.0).abs() < 0.01, "⟨E⟩ → ε/2 at high T");
    }

    #[test]
    fn test_two_level_low_temp() {
        let epsilon = 1.0;
        let beta = 100.0;
        let states = two_level_system(epsilon);
        let z = partition_function(&states, beta);
        assert!((z - 1.0).abs() < 1e-10, "Z → 1 at low T");
        let avg_e = average_energy(&states, beta);
        assert!(avg_e.abs() < 1e-10, "⟨E⟩ → 0 at low T");
    }

    #[test]
    fn test_two_level_schottky_anomaly() {
        let epsilon = 1.0;
        let states = two_level_system(epsilon);

        let beta_peak = 2.4; // kT ≈ 0.42
        let cv = heat_capacity(&states, beta_peak);
        assert!(cv > 0.3 && cv < 0.5, "Schottky peak C_v ≈ 0.44, got {}", cv);

        let cv_low = heat_capacity(&states, 100.0);
        assert!(cv_low < 1e-5, "C_v → 0 at low T, got {}", cv_low);

        let cv_high = heat_capacity(&states, 0.01);
        assert!(cv_high < 0.01, "C_v → 0 at high T, got {}", cv_high);
    }

    #[test]
    fn test_free_energy_formula() {
        let states = two_level_system(1.0);
        let beta = 2.0;
        let z = partition_function(&states, beta);
        let f = free_energy(z, beta);
        let expected = -z.ln() / beta;
        assert!((f - expected).abs() < 1e-12, "F = -kT ln Z");
    }

    #[test]
    fn test_entropy_two_formulas_agree() {
        let states = two_level_system(1.0);
        let beta = 1.5;
        let s_thermo = entropy(&states, beta);
        let s_gibbs = gibbs_entropy(&states, beta);
        assert!(
            (s_thermo - s_gibbs).abs() < 1e-10,
            "Thermodynamic and Gibbs entropy must agree: {} vs {}",
            s_thermo,
            s_gibbs
        );
    }

    #[test]
    fn test_probabilities_sum_to_one() {
        let states = two_level_system(1.0);
        let beta = 1.0;
        let z = partition_function(&states, beta);
        let total: f64 = states
            .iter()
            .map(|s| canonical_probability(s, z, beta))
            .sum();
        assert!((total - 1.0).abs() < 1e-12, "Probabilities must sum to 1");
    }

    #[test]
    fn test_entropy_nonnegative() {
        let states = two_level_system(1.0);
        {
            let mut __iter = (&[0.01, 0.1, 1.0, 10.0, 100.0]).into_iter();
            loop {
                match __iter.next() {
                    Some(&beta) => {
                        let s = entropy(&states, beta);
                        assert!(s >= -1e-10, "Entropy must be ≥ 0, got {} at β={}", s, beta);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_harmonic_oscillator_partition_function() {
        let omega = 1.0;
        let hbar = 1.0;
        let beta = 1.0;
        let states = harmonic_oscillator(omega, hbar, 50);
        let z = partition_function(&states, beta);
        let expected = 1.0 / (2.0 * (beta * hbar * omega / 2.0).sinh());
        assert!(
            (z - expected).abs() / expected < 1e-6,
            "Z ≈ 1/(2 sinh(βℏω/2)), got {}, expected {}",
            z,
            expected
        );
    }

    #[test]
    fn test_harmonic_oscillator_equipartition() {
        let omega = 1.0;
        let hbar = 1.0;
        let beta = 0.01; // kT = 100
        let states = harmonic_oscillator(omega, hbar, 1000);
        let avg_e = average_energy(&states, beta);
        let classical = 1.0 / beta;
        assert!(
            (avg_e - classical).abs() / classical < 0.01,
            "⟨E⟩ → kT at high T, got {}, expected {}",
            avg_e,
            classical
        );
    }

    #[test]
    fn test_harmonic_oscillator_ground_state() {
        let omega = 1.0;
        let hbar = 1.0;
        let beta = 100.0;
        let states = harmonic_oscillator(omega, hbar, 50);
        let avg_e = average_energy(&states, beta);
        let zpe = hbar * omega / 2.0;
        assert!(
            (avg_e - zpe).abs() < 1e-6,
            "⟨E⟩ → ℏω/2 at low T, got {}, expected {}",
            avg_e,
            zpe
        );
    }

    #[test]
    fn test_paramagnet_partition_function() {
        let mu_b = 1.0;
        let beta = 1.0;
        let states = spin_half_paramagnet(mu_b);
        let z = partition_function(&states, beta);
        let expected = 2.0 * (beta * mu_b).cosh();
        assert!(
            (z - expected).abs() < 1e-12,
            "Z = 2 cosh(βμB), got {}, expected {}",
            z,
            expected
        );
    }

    #[test]
    fn test_bijective_coarse_graining_h1_zero() {
        let states = bijective_system(5, 1.0);
        let beta = 1.0;
        let h1 = h1_coarse_graining(&states, beta);
        assert!(
            h1.abs() < 1e-10,
            "Bijective coarse-graining must have H¹ = 0, got {}",
            h1
        );
    }

    #[test]
    fn test_lossy_coarse_graining_h1_positive() {
        let states = coarse_grained_system(2, 3, 0.1);
        let beta = 1.0;
        let h1 = h1_coarse_graining(&states, beta);
        assert!(
            h1 > 0.0,
            "Lossy coarse-graining must have H¹ > 0, got {}",
            h1
        );
    }

    #[test]
    fn test_second_law_h1_nonnegative() {
        {
            let mut __iter = (1..=5).into_iter();
            loop {
                match __iter.next() {
                    Some(n_macro) => {
                        let mut __iter = (1..=4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(states_per) => {
                                    let states = coarse_grained_system(n_macro, states_per, 0.5);
                                    {
                                        let mut __iter = (&[0.1, 1.0, 10.0]).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(&beta) => {
                                                    let h1 = h1_coarse_graining(&states, beta);
                                                    assert!(h1 >= -1e-10,
                        "Second law: H¹ ≥ 0, got {} for n_macro={}, per={}, β={}",
                        h1, n_macro, states_per, beta);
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
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_more_coarse_graining_more_loss() {
        let beta = 1.0;
        let h1_2 = h1_coarse_graining(&coarse_grained_system(2, 2, 0.1), beta);
        let h1_4 = h1_coarse_graining(&coarse_grained_system(2, 4, 0.1), beta);
        assert!(
            h1_4 > h1_2,
            "More coarse-graining should mean more loss: H¹(4)={} > H¹(2)={}",
            h1_4,
            h1_2
        );
    }

    #[test]
    fn test_verdict_bijective() {
        let states = bijective_system(4, 1.0);
        let verdict = evaluate_partition_function(&states, 1.0, 1e-8);
        assert!(verdict.is_lossless, "Bijective should be lossless");
        assert_eq!(verdict.n_microstates, 4);
        assert_eq!(verdict.n_macrostates, 4);
    }

    #[test]
    fn test_verdict_lossy() {
        let states = coarse_grained_system(2, 3, 0.5);
        let verdict = evaluate_partition_function(&states, 1.0, 1e-8);
        assert!(!verdict.is_lossless, "Lossy should not be lossless");
        assert_eq!(verdict.n_microstates, 6);
        assert_eq!(verdict.n_macrostates, 2);
        assert!(verdict.h1_obstruction > 0.0);
    }

    #[test]
    fn test_verdict_thermodynamic_consistency() {
        let states = two_level_system(1.0);
        let beta = 1.5;
        let v = evaluate_partition_function(&states, beta, 1e-8);
        let f_from_es = v.average_energy - v.entropy / beta;
        assert!(
            (v.free_energy - f_from_es).abs() < 1e-10,
            "F = ⟨E⟩ - TS: {} vs {}",
            v.free_energy,
            f_from_es
        );
    }

    #[test]
    fn test_degeneracy_increases_partition_function() {
        let beta = 1.0;
        let states_1 = vec![
            Microstate {
                energy: 0.0,
                degeneracy: 1.0,
                label: 0,
                macrostate: 0,
            },
            Microstate {
                energy: 1.0,
                degeneracy: 1.0,
                label: 1,
                macrostate: 0,
            },
        ];
        let states_3 = vec![
            Microstate {
                energy: 0.0,
                degeneracy: 1.0,
                label: 0,
                macrostate: 0,
            },
            Microstate {
                energy: 1.0,
                degeneracy: 3.0,
                label: 1,
                macrostate: 0,
            },
        ];
        let z1 = partition_function(&states_1, beta);
        let z3 = partition_function(&states_3, beta);
        assert!(
            z3 > z1,
            "Higher degeneracy should increase Z: {} > {}",
            z3,
            z1
        );
    }

    #[test]
    fn test_boltzmann_weight_ground_state_dominant() {
        let beta = 100.0;
        let ground = Microstate {
            energy: 0.0,
            degeneracy: 1.0,
            label: 0,
            macrostate: 0,
        };
        let excited = Microstate {
            energy: 1.0,
            degeneracy: 1.0,
            label: 1,
            macrostate: 0,
        };
        let w_g = boltzmann_weight(&ground, beta);
        let w_e = boltzmann_weight(&excited, beta);
        assert!(w_g / w_e > 1e10, "Ground state must dominate at low T");
    }

    #[test]
    fn test_boltzmann_weight_high_temp_equal() {
        let beta = 0.001;
        let s1 = Microstate {
            energy: 0.0,
            degeneracy: 1.0,
            label: 0,
            macrostate: 0,
        };
        let s2 = Microstate {
            energy: 1.0,
            degeneracy: 1.0,
            label: 1,
            macrostate: 0,
        };
        let w1 = boltzmann_weight(&s1, beta);
        let w2 = boltzmann_weight(&s2, beta);
        assert!(
            (w1 - w2).abs() / w1 < 0.01,
            "Weights should be equal at high T"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__stat_mech.rs
