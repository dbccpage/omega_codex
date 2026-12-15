// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l450_metabolic_networks__pathway_analysis.rs bytes=37360 sha256=85d2770372d82e441550b1f779abe439c946585f848877ae9463cf869719c78f
//! --- yaml
//! title: pathway_analysis
//! lambda: L450
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Metabolic Network Sheaf Theory
//! substrate: Rust
//! ---
//!
//! # L450 — Metabolic Pathway Topology
//!
//! ## Theoretical Foundation
//!
//! Metabolic pathways are sequences of reactions converting substrates to products.
//! This module analyzes pathway structure: elementary flux modes, control
//! coefficients, thermodynamic feasibility, and yield calculations.
//!
//! ## Categorical Interpretation
//!
//! **Theorem (Pathway as Directed Colimit):**
//! A metabolic pathway P = (R1 -> R2 -> ... -> Rn) is a directed colimit
//! in the category of metabolic subsystems. The pathway yield Y is the
//! colimit cocone morphism: Y = flux_out / flux_in.
//!
//! **Theorem (Elementary Flux Mode as Minimal Cone):**
//! An elementary flux mode (EFM) is a minimal solution to S*v = 0 with v >= 0.
//! Categorically: EFMs are the irreducible cones in the flux cone.
//!
//! **Theorem (Control Coefficient as Elasticity of Natural Transformation):**
//! The flux control coefficient C^J_i measures how the flux J changes when
//! enzyme e_i is perturbed. This is the elasticity of the rate transformation.
//!
//! ## Key Theorems
//!
//! | Theorem | Statement | Categorical Meaning |
//! |---------|-----------|---------------------|
//! | Summation | sum(C^J_i) = 1 | Total control is conserved |
//! | Connectivity | sum(C^J_i * epsilon^i_S) = 0 | Control x Elasticity = 0 |
//! | Thermodynamic | Delta_G < 0 for each step | Arrow direction constraint |
//!
//! ## Tower bridges
//! ```text
//! down -> L028 (Homological Algebra: pathway as chain complex)
//! down -> L082 (Sheaf: local flux sections glue to global flow)
//! peer -> L053 (Spectral: eigenvalues of Jacobian = pathway stability)
//! peer -> flux_balance (this lambda: steady-state constraints)
//! ```

use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Core Types: Pathway Structure
// ============================================================================

/// A metabolic pathway: ordered sequence of reactions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pathway {
    /// Pathway identifier.
    pub id: String,
    /// Reaction indices in order (from flux_balance::Reaction).
    pub reaction_indices: Vec<usize>,
    /// Metabolites involved (in order of appearance).
    pub metabolite_indices: Vec<usize>,
    /// Is pathway cyclic?
    pub is_cyclic: bool,
}

/// Elementary flux mode: minimal steady-state flux pattern.
#[derive(Debug, Clone, PartialEq)]
pub struct ElementaryFluxMode {
    /// Unique identifier for this EFM.
    pub id: usize,
    /// Reaction indices participating in this mode.
    pub reaction_indices: BTreeSet<usize>,
    /// Flux ratios (normalized so smallest is 1).
    pub flux_ratios: Vec<f64>,
    /// Is this mode reversible?
    pub is_reversible: bool,
}

/// Control coefficient: sensitivity of flux to enzyme level.
#[derive(Debug, Clone, PartialEq)]
pub struct ControlCoefficient {
    /// Enzyme (reaction) index.
    pub enzyme_index: usize,
    /// Flux (reaction) index being controlled.
    pub flux_index: usize,
    /// Coefficient value: C^J_i = (d ln J) / (d ln e_i).
    pub coefficient: f64,
}

/// Elasticity coefficient: sensitivity of rate to metabolite.
#[derive(Debug, Clone, PartialEq)]
pub struct ElasticityCoefficient {
    /// Enzyme (reaction) index.
    pub enzyme_index: usize,
    /// Metabolite index.
    pub metabolite_index: usize,
    /// Elasticity value: epsilon = (d ln v) / (d ln S).
    pub elasticity: f64,
}

/// Summation theorem verification result.
#[derive(Debug, Clone)]
pub struct SummationCheck {
    /// Sum of all control coefficients for a given flux.
    pub sum: f64,
    /// Is sum approximately 1?
    pub is_valid: bool,
    /// Deviation from 1.
    pub deviation: f64,
}

/// Connectivity theorem verification result.
#[derive(Debug, Clone)]
pub struct ConnectivityCheck {
    /// Metabolite being tested.
    pub metabolite_index: usize,
    /// Sum of C^J_i * epsilon^i_S for all enzymes.
    pub sum: f64,
    /// Is sum approximately 0?
    pub is_valid: bool,
    /// Deviation from 0.
    pub deviation: f64,
}

/// Thermodynamic feasibility of a pathway.
#[derive(Debug, Clone)]
pub struct ThermodynamicFeasibility {
    /// Delta G values for each step (kJ/mol).
    pub delta_g_values: Vec<f64>,
    /// Are all Delta G values negative?
    pub all_negative: bool,
    /// Total Delta G of pathway.
    pub total_delta_g: f64,
    /// Most thermodynamically unfavorable step (highest Delta G).
    pub bottleneck_index: Option<usize>,
    /// Bottleneck Delta G value.
    pub bottleneck_delta_g: f64,
}

/// Pathway yield: product/substrate ratio.
#[derive(Debug, Clone)]
pub struct PathwayYield {
    /// Pathway being analyzed.
    pub pathway_id: String,
    /// Substrate consumed (metabolite index, amount).
    pub substrate_consumed: (usize, f64),
    /// Product formed (metabolite index, amount).
    pub product_formed: (usize, f64),
    /// Yield = product / substrate.
    pub yield_ratio: f64,
    /// Maximum theoretical yield (from stoichiometry).
    pub theoretical_max: f64,
    /// Efficiency = actual / theoretical.
    pub efficiency: f64,
}

/// Pathway analysis verdict.
#[derive(Debug, Clone)]
pub struct PathwayVerdict {
    pub pathway: Pathway,
    pub thermodynamically_feasible: bool,
    pub total_delta_g: f64,
    pub yield_ratio: f64,
    /// Categorical: pathway is a valid colimit.
    pub is_valid_colimit: bool,
    /// Number of control bottlenecks (reactions with high C^J > 0.5).
    pub control_bottlenecks: usize,
}

// ============================================================================
// Pathway Construction
// ============================================================================

impl Pathway {
    /// Create a linear pathway from reaction sequence.
    pub fn linear(id: &str, reaction_indices: Vec<usize>, metabolite_indices: Vec<usize>) -> Self {
        Self {
            id: id.to_string(),
            reaction_indices,
            metabolite_indices,
            is_cyclic: false,
        }
    }

    /// Create a cyclic pathway (like TCA cycle).
    pub fn cyclic(id: &str, reaction_indices: Vec<usize>, metabolite_indices: Vec<usize>) -> Self {
        Self {
            id: id.to_string(),
            reaction_indices,
            metabolite_indices,
            is_cyclic: true,
        }
    }

    /// Length of pathway (number of reactions).
    pub fn length(&self) -> usize {
        self.reaction_indices.len()
    }
}

// ============================================================================
// Elementary Flux Mode Analysis
// ============================================================================

/// **Theorem (EFM as Minimal Cone Element):**
///
/// Elementary flux modes span the flux cone: every steady-state flux is
/// a non-negative combination of EFMs. Each EFM is minimal (cannot be
/// decomposed into smaller EFMs).
///
/// **Categorical interpretation:**
/// The flux cone is the positive part of ker(S). EFMs are the extremal rays
/// (1-dimensional faces) of this cone. The cone is a colimit of its faces.
///
/// Algorithm: Double description method (simplified version here).
pub fn find_elementary_modes(
    stoichiometry: &[Vec<f64>], // m x n matrix
    reversible: &[bool],        // Which reactions are reversible
) -> Vec<ElementaryFluxMode> {
    let n_reactions = stoichiometry.first().map_or(0, |row| row.len());
    let n_metabolites = stoichiometry.len();

    // Simplified EFM finder: enumerate small modes.
    // Full algorithm requires null space computation + extremal ray extraction.

    // Start with single-reaction modes (valid if reaction is reversible or no net production).
    let single_modes: Vec<_> = (0..n_reactions)
        .filter_map(|j| {
            // Check if single reaction at steady state (possible only if produces/consumes nothing).
            let net_production: f64 = stoichiometry
                .iter()
                .map(|row| row.get(j).copied().unwrap_or(0.0).abs())
                .sum();

            match net_production < 1e-10 {
                true => Some(ElementaryFluxMode {
                    id: j,
                    reaction_indices: std::iter::once(j).collect(),
                    flux_ratios: vec![1.0],
                    is_reversible: reversible.get(j).copied().unwrap_or(false),
                }),
                false => None,
            }
        })
        .collect();

    // Look for two-reaction modes (pathway A -> B -> A or similar).
    let two_modes: Vec<_> = (0..n_reactions)
        .flat_map(|i| {
            (i + 1..n_reactions).filter_map(move |j| {
                // Check if reactions i and j form a balanced mode.
                let balanced = stoichiometry.iter().all(|row| {
                    let coef_i = row.get(i).copied().unwrap_or(0.0);
                    let coef_j = row.get(j).copied().unwrap_or(0.0);
                    // Need ratio s.t. coef_i * r_i + coef_j * r_j = 0
                    (coef_i + coef_j).abs() < 1e-10 || // Equal and opposite
                    (coef_i.abs() < 1e-10 && coef_j.abs() < 1e-10) // Both zero
                });

                match balanced {
                    true => Some(ElementaryFluxMode {
                        id: n_reactions + i * n_reactions + j,
                        reaction_indices: [i, j].into_iter().collect(),
                        flux_ratios: vec![1.0, 1.0], // Simplified
                        is_reversible: reversible.get(i).copied().unwrap_or(false)
                            && reversible.get(j).copied().unwrap_or(false),
                    }),
                    false => None,
                }
            })
        })
        .collect();

    single_modes.into_iter().chain(two_modes).collect()
}

/// Check if a flux vector is decomposable into EFMs.
pub fn decompose_into_efms(flux: &[f64], efms: &[ElementaryFluxMode]) -> Vec<(usize, f64)> {
    // Each EFM contributes a non-negative weight.
    // Simplified: match reactions with positive flux to EFMs containing them.

    let active_reactions: BTreeSet<usize> = flux
        .iter()
        .enumerate()
        .filter(|(_, &f)| f.abs() > 1e-10)
        .map(|(i, _)| i)
        .collect();

    efms.iter()
        .enumerate()
        .filter_map(|(idx, efm)| {
            // Check if EFM reactions are subset of active reactions.
            let is_subset = efm.reaction_indices.is_subset(&active_reactions);

            match is_subset {
                false => None,
                true => {
                    // Compute weight (simplified: minimum flux among EFM reactions).
                    let weight = efm
                        .reaction_indices
                        .iter()
                        .map(|&r| flux.get(r).copied().unwrap_or(0.0).abs())
                        .fold(f64::INFINITY, f64::min);

                    Some((idx, weight))
                }
            }
        })
        .collect()
}

// ============================================================================
// Metabolic Control Analysis
// ============================================================================

/// **Theorem (Summation Theorem):**
///
/// For any flux J in the metabolic network:
///   sum_i(C^J_i) = 1
///
/// where C^J_i is the flux control coefficient of enzyme i on flux J.
///
/// **Proof sketch:**
/// Total control is conserved. If all enzymes increase by factor k,
/// flux increases by factor k (assuming mass action kinetics).
/// The derivative d(ln J)/d(ln k) = 1 distributes over enzymes. []
pub fn verify_summation_theorem(
    control_coefficients: &[ControlCoefficient],
    flux_index: usize,
) -> SummationCheck {
    let sum: f64 = control_coefficients
        .iter()
        .filter(|c| c.flux_index == flux_index)
        .map(|c| c.coefficient)
        .sum();

    let deviation = (sum - 1.0).abs();

    SummationCheck {
        sum,
        is_valid: deviation < 0.01, // Within 1% of theoretical value
        deviation,
    }
}

/// **Theorem (Connectivity Theorem):**
///
/// For any metabolite S in the network:
///   sum_i(C^J_i * epsilon^i_S) = 0
///
/// where epsilon^i_S is the elasticity of enzyme i with respect to metabolite S.
///
/// **Proof sketch:**
/// At steady state, metabolite concentrations are constant.
/// Perturbations in enzyme levels cause flux changes, but the product
/// of control and elasticity must balance to maintain steady state. []
pub fn verify_connectivity_theorem(
    control_coefficients: &[ControlCoefficient],
    elasticities: &[ElasticityCoefficient],
    flux_index: usize,
    metabolite_index: usize,
) -> ConnectivityCheck {
    // Build map: enzyme_index -> control coefficient.
    let control_map: BTreeMap<usize, f64> = control_coefficients
        .iter()
        .filter(|c| c.flux_index == flux_index)
        .map(|c| (c.enzyme_index, c.coefficient))
        .collect();

    // Build map: enzyme_index -> elasticity for given metabolite.
    let elasticity_map: BTreeMap<usize, f64> = elasticities
        .iter()
        .filter(|e| e.metabolite_index == metabolite_index)
        .map(|e| (e.enzyme_index, e.elasticity))
        .collect();

    // Compute sum of C^J_i * epsilon^i_S.
    let sum: f64 = control_map
        .iter()
        .map(|(&enzyme, &control)| {
            let elasticity = elasticity_map.get(&enzyme).copied().unwrap_or(0.0);
            control * elasticity
        })
        .sum();

    ConnectivityCheck {
        metabolite_index,
        sum,
        is_valid: sum.abs() < 0.01, // Within 1% of zero
        deviation: sum.abs(),
    }
}

/// Compute control coefficients numerically from rate equations.
/// Uses finite difference: C^J_i = (Delta J / J) / (Delta e_i / e_i).
pub fn compute_control_coefficients<F>(
    base_fluxes: &[f64],
    n_enzymes: usize,
    perturbation: f64, // Fractional perturbation (e.g., 0.01 = 1%)
    compute_fluxes: F, // Function: enzyme_levels -> fluxes
) -> Vec<ControlCoefficient>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    // Base enzyme levels = 1.0 for all.
    let base_levels: Vec<f64> = vec![1.0; n_enzymes];

    (0..n_enzymes)
        .flat_map(|i| {
            // Perturb enzyme i.
            let perturbed_levels: Vec<f64> = base_levels
                .iter()
                .enumerate()
                .map(|(j, &level)| match j == i {
                    true => level * (1.0 + perturbation),
                    false => level,
                })
                .collect();

            let perturbed_fluxes = compute_fluxes(&perturbed_levels);

            // Compute control coefficient for each flux.
            base_fluxes
                .iter()
                .enumerate()
                .map(move |(j, &base_j)| {
                    let perturbed_j = perturbed_fluxes.get(j).copied().unwrap_or(0.0);
                    let delta_j = perturbed_j - base_j;
                    let relative_change = delta_j / base_j.max(1e-10);

                    ControlCoefficient {
                        enzyme_index: i,
                        flux_index: j,
                        coefficient: relative_change / perturbation,
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

/// Compute elasticity coefficients numerically.
/// epsilon^i_S = (d ln v_i) / (d ln [S]).
pub fn compute_elasticities<F>(
    base_metabolites: &[f64],
    n_enzymes: usize,
    perturbation: f64,
    compute_rates: F, // Function: metabolite_levels -> rates
) -> Vec<ElasticityCoefficient>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    let base_rates = compute_rates(base_metabolites);

    base_metabolites
        .iter()
        .enumerate()
        .flat_map(|(s, &base_s)| {
            // Perturb metabolite s.
            let perturbed: Vec<f64> = base_metabolites
                .iter()
                .enumerate()
                .map(|(j, &level)| match j == s {
                    true => level * (1.0 + perturbation),
                    false => level,
                })
                .collect();

            let perturbed_rates = compute_rates(&perturbed);

            // Compute elasticity for each enzyme.
            base_rates
                .iter()
                .enumerate()
                .map(move |(i, &base_v)| {
                    let perturbed_v = perturbed_rates.get(i).copied().unwrap_or(0.0);
                    let delta_v = perturbed_v - base_v;
                    let relative_change = delta_v / base_v.max(1e-10);

                    ElasticityCoefficient {
                        enzyme_index: i,
                        metabolite_index: s,
                        elasticity: relative_change / perturbation,
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

// ============================================================================
// Thermodynamic Analysis
// ============================================================================

/// **Theorem (Thermodynamic Feasibility as Arrow Constraint):**
///
/// For a reaction to proceed spontaneously: Delta G < 0.
/// Delta G = Delta G0' + R * T * ln(Q)
///
/// where Q = [products] / [substrates] is the reaction quotient.
///
/// **Categorical interpretation:**
/// Negative Delta G is a direction constraint on morphisms: arrows must
/// point "downhill" in the free energy landscape.
pub fn compute_reaction_delta_g(
    delta_g0: f64, // Standard free energy change (kJ/mol)
    substrate_concs: &[f64],
    product_concs: &[f64],
    stoich_substrate: &[f64], // Stoichiometric coefficients for substrates
    stoich_product: &[f64],   // Stoichiometric coefficients for products
    temperature: f64,         // Temperature in K
) -> f64 {
    let r = 8.314e-3; // Gas constant in kJ/(mol*K)

    // Compute reaction quotient Q = prod([P]^n_P) / prod([S]^n_S).
    let ln_q_products: f64 = product_concs
        .iter()
        .zip(stoich_product.iter())
        .map(|(&conc, &stoich)| stoich * (conc.max(1e-10)).ln())
        .sum();

    let ln_q_substrates: f64 = substrate_concs
        .iter()
        .zip(stoich_substrate.iter())
        .map(|(&conc, &stoich)| stoich * (conc.max(1e-10)).ln())
        .sum();

    let ln_q = ln_q_products - ln_q_substrates;

    delta_g0 + r * temperature * ln_q
}

/// Analyze thermodynamic feasibility of entire pathway.
pub fn analyze_pathway_thermodynamics(
    delta_g0_values: &[f64],           // Standard Delta G for each reaction
    metabolite_concentrations: &[f64], // Current concentrations
    pathway_stoichiometry: &[(Vec<usize>, Vec<usize>)], // (substrate indices, product indices) per reaction
    temperature: f64,
) -> ThermodynamicFeasibility {
    let delta_g_values: Vec<f64> = delta_g0_values
        .iter()
        .zip(pathway_stoichiometry.iter())
        .map(|(&dg0, (subs, prods))| {
            // Get substrate and product concentrations.
            let sub_concs: Vec<f64> = subs
                .iter()
                .map(|&i| metabolite_concentrations.get(i).copied().unwrap_or(1.0))
                .collect();

            let prod_concs: Vec<f64> = prods
                .iter()
                .map(|&i| metabolite_concentrations.get(i).copied().unwrap_or(1.0))
                .collect();

            // Assume stoichiometry = 1 for simplicity.
            let stoich_sub: Vec<f64> = vec![1.0; sub_concs.len()];
            let stoich_prod: Vec<f64> = vec![1.0; prod_concs.len()];

            compute_reaction_delta_g(
                dg0,
                &sub_concs,
                &prod_concs,
                &stoich_sub,
                &stoich_prod,
                temperature,
            )
        })
        .collect();

    let all_negative = delta_g_values.iter().all(|&dg| dg < 0.0);
    let total_delta_g: f64 = delta_g_values.iter().sum();

    // Find bottleneck (most positive Delta G).
    let (bottleneck_index, bottleneck_delta_g) = delta_g_values.iter().enumerate().fold(
        (None, f64::NEG_INFINITY),
        |(idx, max_dg), (i, &dg)| match dg > max_dg {
            true => (Some(i), dg),
            false => (idx, max_dg),
        },
    );

    ThermodynamicFeasibility {
        delta_g_values,
        all_negative,
        total_delta_g,
        bottleneck_index,
        bottleneck_delta_g,
    }
}

// ============================================================================
// Pathway Yield Analysis
// ============================================================================

/// **Theorem (Pathway Yield as Colimit Cocone):**
///
/// The pathway P: S -> ... -> P is a directed diagram in the metabolic category.
/// The yield Y = flux_P / flux_S is the ratio of the colimit cocone morphisms.
///
/// Maximum theoretical yield is determined by stoichiometry:
///   Y_max = (moles product per mole substrate) from balanced equation.
pub fn compute_pathway_yield(
    pathway: &Pathway,
    substrate_flux: f64,       // Input flux of substrate
    product_flux: f64,         // Output flux of product
    stoichiometric_yield: f64, // Theoretical moles product per mole substrate
) -> PathwayYield {
    let actual_yield = product_flux / substrate_flux.max(1e-10);
    let efficiency = actual_yield / stoichiometric_yield.max(1e-10);

    PathwayYield {
        pathway_id: pathway.id.clone(),
        substrate_consumed: (0, substrate_flux), // Placeholder indices
        product_formed: (0, product_flux),
        yield_ratio: actual_yield,
        theoretical_max: stoichiometric_yield,
        efficiency: efficiency.min(1.0), // Cap at 100% efficiency
    }
}

/// Compute theoretical maximum yield from pathway stoichiometry.
pub fn theoretical_yield(
    pathway_reactions: &[Vec<f64>], // Stoichiometry for each reaction
    substrate_index: usize,
    product_index: usize,
) -> f64 {
    // Walk through pathway, tracking conversion ratio.
    // Simplified: assume linear pathway where each reaction converts fully.

    pathway_reactions.iter().fold(1.0, |ratio, stoich| {
        // Find production coefficient of intermediate/product.
        let max_production = stoich
            .iter()
            .filter(|&&s| s > 0.0)
            .copied()
            .fold(0.0_f64, f64::max);

        let max_consumption = stoich
            .iter()
            .filter(|&&s| s < 0.0)
            .map(|s| s.abs())
            .fold(0.0_f64, f64::max);

        ratio * max_production / max_consumption.max(1e-10)
    })
}

// ============================================================================
// Full Pathway Analysis
// ============================================================================

/// Analyze a metabolic pathway comprehensively.
pub fn analyze_pathway(
    pathway: &Pathway,
    delta_g0_values: &[f64],
    concentrations: &[f64],
    stoichiometry: &[(Vec<usize>, Vec<usize>)],
    control_coefficients: &[ControlCoefficient],
    substrate_flux: f64,
    product_flux: f64,
    stoichiometric_yield: f64,
    temperature: f64,
) -> PathwayVerdict {
    // Thermodynamic analysis.
    let thermo =
        analyze_pathway_thermodynamics(delta_g0_values, concentrations, stoichiometry, temperature);

    // Yield analysis.
    let yield_result =
        compute_pathway_yield(pathway, substrate_flux, product_flux, stoichiometric_yield);

    // Count control bottlenecks (reactions with high flux control).
    let bottlenecks = control_coefficients
        .iter()
        .filter(|c| pathway.reaction_indices.contains(&c.flux_index))
        .filter(|c| c.coefficient > 0.5)
        .count();

    PathwayVerdict {
        pathway: pathway.clone(),
        thermodynamically_feasible: thermo.all_negative,
        total_delta_g: thermo.total_delta_g,
        yield_ratio: yield_result.yield_ratio,
        is_valid_colimit: thermo.all_negative && yield_result.efficiency > 0.0,
        control_bottlenecks: bottlenecks,
    }
}

// ============================================================================
// Flux Coupling Analysis
// ============================================================================

/// Flux coupling type between reactions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FluxCoupling {
    /// Fully coupled: v_i = 0 iff v_j = 0.
    FullyCoupled,
    /// Partially coupled: v_i = 0 implies v_j = 0, but not vice versa.
    PartiallyCoupled,
    /// Directionally coupled: v_i > 0 implies v_j > 0 (sign constraint).
    DirectionallyCoupled,
    /// Uncoupled: reactions can have independent fluxes.
    Uncoupled,
}

/// Flux coupling result between two reactions.
#[derive(Debug, Clone)]
pub struct FluxCouplingResult {
    pub reaction_i: usize,
    pub reaction_j: usize,
    pub coupling_type: FluxCoupling,
    /// Coupling ratio (for fully coupled): v_i / v_j.
    pub coupling_ratio: Option<f64>,
}

/// Analyze flux coupling between two reactions.
/// Uses flux variability analysis concept.
pub fn analyze_flux_coupling(
    efms: &[ElementaryFluxMode],
    reaction_i: usize,
    reaction_j: usize,
) -> FluxCouplingResult {
    // Check if reactions appear together in EFMs.
    let efms_with_i: Vec<_> = efms
        .iter()
        .filter(|e| e.reaction_indices.contains(&reaction_i))
        .collect();

    let efms_with_j: Vec<_> = efms
        .iter()
        .filter(|e| e.reaction_indices.contains(&reaction_j))
        .collect();

    let efms_with_both: Vec<_> = efms
        .iter()
        .filter(|e| {
            e.reaction_indices.contains(&reaction_i) && e.reaction_indices.contains(&reaction_j)
        })
        .collect();

    // Determine coupling type.
    let coupling_type = match (
        efms_with_i.len() == efms_with_both.len(),
        efms_with_j.len() == efms_with_both.len(),
    ) {
        (true, true) => FluxCoupling::FullyCoupled,
        (true, false) => FluxCoupling::PartiallyCoupled, // i implies j
        (false, true) => FluxCoupling::PartiallyCoupled, // j implies i
        (false, false) => match efms_with_both.is_empty() {
            true => FluxCoupling::Uncoupled,
            false => FluxCoupling::DirectionallyCoupled,
        },
    };

    // Compute coupling ratio for fully coupled.
    let coupling_ratio = match coupling_type {
        FluxCoupling::FullyCoupled => efms_with_both.first().map(|e| {
            let idx_i = e
                .reaction_indices
                .iter()
                .position(|&r| r == reaction_i)
                .unwrap_or(0);
            let idx_j = e
                .reaction_indices
                .iter()
                .position(|&r| r == reaction_j)
                .unwrap_or(0);
            e.flux_ratios.get(idx_i).copied().unwrap_or(1.0)
                / e.flux_ratios.get(idx_j).copied().unwrap_or(1.0).max(1e-10)
        }),
        _ => None,
    };

    FluxCouplingResult {
        reaction_i,
        reaction_j,
        coupling_type,
        coupling_ratio,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ═══ Pathway Construction ═══

    #[test]
    fn test_linear_pathway() {
        let pathway = Pathway::linear(
            "glycolysis",
            vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
            vec![0, 1, 2, 3, 4, 5, 6],
        );

        assert_eq!(pathway.length(), 10, "Glycolysis has 10 reactions");
        assert!(!pathway.is_cyclic, "Glycolysis is linear");
    }

    #[test]
    fn test_cyclic_pathway() {
        let pathway = Pathway::cyclic(
            "tca_cycle",
            vec![0, 1, 2, 3, 4, 5, 6, 7],
            vec![0, 1, 2, 3, 4, 5, 6, 7],
        );

        assert!(pathway.is_cyclic, "TCA cycle is cyclic");
    }

    // ═══ Summation Theorem ═══

    #[test]
    fn test_summation_theorem_valid() {
        // Three enzymes sharing control of one flux.
        let coefficients = vec![
            ControlCoefficient {
                enzyme_index: 0,
                flux_index: 0,
                coefficient: 0.5,
            },
            ControlCoefficient {
                enzyme_index: 1,
                flux_index: 0,
                coefficient: 0.3,
            },
            ControlCoefficient {
                enzyme_index: 2,
                flux_index: 0,
                coefficient: 0.2,
            },
        ];

        let check = verify_summation_theorem(&coefficients, 0);

        assert!(
            (check.sum - 1.0).abs() < 1e-10,
            "Control coefficients sum to 1"
        );
        assert!(check.is_valid, "Summation theorem satisfied");
    }

    #[test]
    fn test_summation_theorem_violation() {
        // Invalid coefficients (sum != 1).
        let coefficients = vec![
            ControlCoefficient {
                enzyme_index: 0,
                flux_index: 0,
                coefficient: 0.5,
            },
            ControlCoefficient {
                enzyme_index: 1,
                flux_index: 0,
                coefficient: 0.2,
            },
        ];

        let check = verify_summation_theorem(&coefficients, 0);

        assert!(!check.is_valid, "Summation theorem violated when sum != 1");
    }

    // ═══ Connectivity Theorem ═══

    #[test]
    fn test_connectivity_theorem() {
        // C^J_1 * eps^1_S + C^J_2 * eps^2_S = 0.
        // If C1 = 0.5, eps1 = 2.0, then need C2 * eps2 = -1.0.
        let controls = vec![
            ControlCoefficient {
                enzyme_index: 0,
                flux_index: 0,
                coefficient: 0.5,
            },
            ControlCoefficient {
                enzyme_index: 1,
                flux_index: 0,
                coefficient: 0.5,
            },
        ];

        let elasticities = vec![
            ElasticityCoefficient {
                enzyme_index: 0,
                metabolite_index: 0,
                elasticity: 2.0,
            },
            ElasticityCoefficient {
                enzyme_index: 1,
                metabolite_index: 0,
                elasticity: -2.0,
            },
        ];

        let check = verify_connectivity_theorem(&controls, &elasticities, 0, 0);

        assert!((check.sum).abs() < 1e-10, "C*epsilon sum to zero");
        assert!(check.is_valid, "Connectivity theorem satisfied");
    }

    // ═══ Thermodynamic Feasibility ═══

    #[test]
    fn test_thermodynamically_feasible() {
        // All reactions have negative Delta G.
        let delta_g0 = vec![-30.0, -15.0, -10.0]; // kJ/mol
        let concentrations = vec![1.0, 1.0, 1.0, 1.0]; // All at standard
        let stoichiometry = vec![(vec![0], vec![1]), (vec![1], vec![2]), (vec![2], vec![3])];

        let result = analyze_pathway_thermodynamics(
            &delta_g0,
            &concentrations,
            &stoichiometry,
            310.0, // 37 C
        );

        assert!(
            result.all_negative,
            "All negative Delta G values are feasible"
        );
        assert!(
            result.total_delta_g < 0.0,
            "Total pathway Delta G is negative"
        );
    }

    #[test]
    fn test_thermodynamic_bottleneck() {
        // One reaction has positive Delta G (unfavorable).
        let delta_g0 = vec![-30.0, 5.0, -10.0]; // Middle step unfavorable
        let concentrations = vec![1.0; 4];
        let stoichiometry = vec![(vec![0], vec![1]), (vec![1], vec![2]), (vec![2], vec![3])];

        let result =
            analyze_pathway_thermodynamics(&delta_g0, &concentrations, &stoichiometry, 310.0);

        assert!(
            !result.all_negative,
            "Not all negative when one is positive"
        );
        assert_eq!(
            result.bottleneck_index,
            Some(1),
            "Middle step is bottleneck"
        );
    }

    // ═══ Pathway Yield ═══

    #[test]
    fn test_yield_calculation() {
        let pathway = Pathway::linear("test", vec![0, 1], vec![0, 1, 2]);

        let yield_result = compute_pathway_yield(
            &pathway, 10.0, // Substrate consumed
            8.0,  // Product formed
            1.0,  // 1:1 stoichiometry
        );

        assert!(
            (yield_result.yield_ratio - 0.8).abs() < 1e-10,
            "Yield = 8/10 = 0.8"
        );
        assert!(
            (yield_result.efficiency - 0.8).abs() < 1e-10,
            "Efficiency = 80%"
        );
    }

    // ═══ Flux Coupling ═══

    #[test]
    fn test_fully_coupled_reactions() {
        // Two reactions always appear together in EFMs.
        let efms = vec![ElementaryFluxMode {
            id: 0,
            reaction_indices: [0, 1].into_iter().collect(),
            flux_ratios: vec![1.0, 1.0],
            is_reversible: false,
        }];

        let result = analyze_flux_coupling(&efms, 0, 1);

        assert_eq!(
            result.coupling_type,
            FluxCoupling::FullyCoupled,
            "Reactions always together are fully coupled"
        );
        assert!(
            result.coupling_ratio.is_some(),
            "Coupling ratio computed for fully coupled"
        );
    }

    #[test]
    fn test_uncoupled_reactions() {
        // Two reactions appear in separate EFMs.
        let efms = vec![
            ElementaryFluxMode {
                id: 0,
                reaction_indices: std::iter::once(0).collect(),
                flux_ratios: vec![1.0],
                is_reversible: false,
            },
            ElementaryFluxMode {
                id: 1,
                reaction_indices: std::iter::once(1).collect(),
                flux_ratios: vec![1.0],
                is_reversible: false,
            },
        ];

        let result = analyze_flux_coupling(&efms, 0, 1);

        assert_eq!(
            result.coupling_type,
            FluxCoupling::Uncoupled,
            "Reactions in separate EFMs are uncoupled"
        );
    }

    // ═══ Elementary Flux Modes ═══

    #[test]
    fn test_efm_decomposition() {
        let efms = vec![
            ElementaryFluxMode {
                id: 0,
                reaction_indices: [0, 1].into_iter().collect(),
                flux_ratios: vec![1.0, 1.0],
                is_reversible: false,
            },
            ElementaryFluxMode {
                id: 1,
                reaction_indices: [2, 3].into_iter().collect(),
                flux_ratios: vec![1.0, 1.0],
                is_reversible: false,
            },
        ];

        // Flux using reactions 0, 1 (matches first EFM).
        let flux = vec![1.0, 1.0, 0.0, 0.0];
        let decomposition = decompose_into_efms(&flux, &efms);

        assert!(
            !decomposition.is_empty(),
            "Flux can be decomposed into EFMs"
        );
        assert_eq!(decomposition[0].0, 0, "First EFM matches the flux");
    }

    // ═══ Delta G Calculation ═══

    #[test]
    fn test_delta_g_at_standard() {
        // At standard concentrations (1 M), Delta G = Delta G0.
        let dg0 = -30.0;
        let substrates = vec![1.0];
        let products = vec![1.0];
        let stoich_s = vec![1.0];
        let stoich_p = vec![1.0];

        let dg = compute_reaction_delta_g(dg0, &substrates, &products, &stoich_s, &stoich_p, 298.0);

        assert!(
            (dg - dg0).abs() < 1e-6,
            "At standard conditions, Delta G = Delta G0"
        );
    }

    #[test]
    fn test_delta_g_with_concentration() {
        // High product concentration makes reaction less favorable.
        let dg0 = -30.0;
        let substrates = vec![1.0];
        let products = vec![10.0]; // 10x higher product
        let stoich_s = vec![1.0];
        let stoich_p = vec![1.0];

        let dg = compute_reaction_delta_g(dg0, &substrates, &products, &stoich_s, &stoich_p, 298.0);

        assert!(dg > dg0, "High product concentration increases Delta G");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l450_metabolic_networks__pathway_analysis.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pathway_analysis.rs bytes=25508 sha256=5bdf05297d1faeac9270fb0f50f78a044f16cbcfad1da2cd33339bcdc0484cd5

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pathway {
    pub id: String,
    pub reaction_indices: Vec<usize>,
    pub metabolite_indices: Vec<usize>,
    pub is_cyclic: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ElementaryFluxMode {
    pub id: usize,
    pub reaction_indices: BTreeSet<usize>,
    pub flux_ratios: Vec<f64>,
    pub is_reversible: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ControlCoefficient {
    pub enzyme_index: usize,
    pub flux_index: usize,
    pub coefficient: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ElasticityCoefficient {
    pub enzyme_index: usize,
    pub metabolite_index: usize,
    pub elasticity: f64,
}

#[derive(Debug, Clone)]
pub struct SummationCheck {
    pub sum: f64,
    pub is_valid: bool,
    pub deviation: f64,
}

#[derive(Debug, Clone)]
pub struct ConnectivityCheck {
    pub metabolite_index: usize,
    pub sum: f64,
    pub is_valid: bool,
    pub deviation: f64,
}

#[derive(Debug, Clone)]
pub struct ThermodynamicFeasibility {
    pub delta_g_values: Vec<f64>,
    pub all_negative: bool,
    pub total_delta_g: f64,
    pub bottleneck_index: Option<usize>,
    pub bottleneck_delta_g: f64,
}

#[derive(Debug, Clone)]
pub struct PathwayYield {
    pub pathway_id: String,
    pub substrate_consumed: (usize, f64),
    pub product_formed: (usize, f64),
    pub yield_ratio: f64,
    pub theoretical_max: f64,
    pub efficiency: f64,
}

#[derive(Debug, Clone)]
pub struct PathwayVerdict {
    pub pathway: Pathway,
    pub thermodynamically_feasible: bool,
    pub total_delta_g: f64,
    pub yield_ratio: f64,
    pub is_valid_colimit: bool,
    pub control_bottlenecks: usize,
}

impl Pathway {
    pub fn linear(id: &str, reaction_indices: Vec<usize>, metabolite_indices: Vec<usize>) -> Self {
        Self {
            id: id.to_string(),
            reaction_indices,
            metabolite_indices,
            is_cyclic: false,
        }
    }

    pub fn cyclic(id: &str, reaction_indices: Vec<usize>, metabolite_indices: Vec<usize>) -> Self {
        Self {
            id: id.to_string(),
            reaction_indices,
            metabolite_indices,
            is_cyclic: true,
        }
    }

    pub fn length(&self) -> usize {
        self.reaction_indices.len()
    }
}

pub fn find_elementary_modes(
    stoichiometry: &[Vec<f64>], // m x n matrix
    reversible: &[bool],        // Which reactions are reversible
) -> Vec<ElementaryFluxMode> {
    let n_reactions = stoichiometry.first().map_or(0, |row| row.len());
    let n_metabolites = stoichiometry.len();

    let single_modes: Vec<_> = (0..n_reactions)
        .filter_map(|j| {
            let net_production: f64 = stoichiometry
                .iter()
                .map(|row| row.get(j).copied().unwrap_or(0.0).abs())
                .sum();

            match net_production < 1e-10 {
                true => Some(ElementaryFluxMode {
                    id: j,
                    reaction_indices: std::iter::once(j).collect(),
                    flux_ratios: vec![1.0],
                    is_reversible: reversible.get(j).copied().unwrap_or(false),
                }),
                false => None,
            }
        })
        .collect();

    let two_modes: Vec<_> = (0..n_reactions)
        .flat_map(|i| {
            (i + 1..n_reactions).filter_map(move |j| {
                let balanced = stoichiometry.iter().all(|row| {
                    let coef_i = row.get(i).copied().unwrap_or(0.0);
                    let coef_j = row.get(j).copied().unwrap_or(0.0);
                    (coef_i + coef_j).abs() < 1e-10 || // Equal and opposite
                    (coef_i.abs() < 1e-10 && coef_j.abs() < 1e-10) // Both zero
                });

                match balanced {
                    true => Some(ElementaryFluxMode {
                        id: n_reactions + i * n_reactions + j,
                        reaction_indices: [i, j].into_iter().collect(),
                        flux_ratios: vec![1.0, 1.0], // Simplified
                        is_reversible: reversible.get(i).copied().unwrap_or(false)
                            && reversible.get(j).copied().unwrap_or(false),
                    }),
                    false => None,
                }
            })
        })
        .collect();

    single_modes.into_iter().chain(two_modes).collect()
}

pub fn decompose_into_efms(flux: &[f64], efms: &[ElementaryFluxMode]) -> Vec<(usize, f64)> {

    let active_reactions: BTreeSet<usize> = flux
        .iter()
        .enumerate()
        .filter(|(_, &f)| f.abs() > 1e-10)
        .map(|(i, _)| i)
        .collect();

    efms.iter()
        .enumerate()
        .filter_map(|(idx, efm)| {
            let is_subset = efm.reaction_indices.is_subset(&active_reactions);

            match is_subset {
                false => None,
                true => {
                    let weight = efm
                        .reaction_indices
                        .iter()
                        .map(|&r| flux.get(r).copied().unwrap_or(0.0).abs())
                        .fold(f64::INFINITY, f64::min);

                    Some((idx, weight))
                }
            }
        })
        .collect()
}

pub fn verify_summation_theorem(
    control_coefficients: &[ControlCoefficient],
    flux_index: usize,
) -> SummationCheck {
    let sum: f64 = control_coefficients
        .iter()
        .filter(|c| c.flux_index == flux_index)
        .map(|c| c.coefficient)
        .sum();

    let deviation = (sum - 1.0).abs();

    SummationCheck {
        sum,
        is_valid: deviation < 0.01, // Within 1% of theoretical value
        deviation,
    }
}

pub fn verify_connectivity_theorem(
    control_coefficients: &[ControlCoefficient],
    elasticities: &[ElasticityCoefficient],
    flux_index: usize,
    metabolite_index: usize,
) -> ConnectivityCheck {
    let control_map: BTreeMap<usize, f64> = control_coefficients
        .iter()
        .filter(|c| c.flux_index == flux_index)
        .map(|c| (c.enzyme_index, c.coefficient))
        .collect();

    let elasticity_map: BTreeMap<usize, f64> = elasticities
        .iter()
        .filter(|e| e.metabolite_index == metabolite_index)
        .map(|e| (e.enzyme_index, e.elasticity))
        .collect();

    let sum: f64 = control_map
        .iter()
        .map(|(&enzyme, &control)| {
            let elasticity = elasticity_map.get(&enzyme).copied().unwrap_or(0.0);
            control * elasticity
        })
        .sum();

    ConnectivityCheck {
        metabolite_index,
        sum,
        is_valid: sum.abs() < 0.01, // Within 1% of zero
        deviation: sum.abs(),
    }
}

pub fn compute_control_coefficients<F>(
    base_fluxes: &[f64],
    n_enzymes: usize,
    perturbation: f64, // Fractional perturbation (e.g., 0.01 = 1%)
    compute_fluxes: F, // Function: enzyme_levels -> fluxes
) -> Vec<ControlCoefficient>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    let base_levels: Vec<f64> = vec![1.0; n_enzymes];

    (0..n_enzymes)
        .flat_map(|i| {
            let perturbed_levels: Vec<f64> = base_levels
                .iter()
                .enumerate()
                .map(|(j, &level)| match j == i {
                    true => level * (1.0 + perturbation),
                    false => level,
                })
                .collect();

            let perturbed_fluxes = compute_fluxes(&perturbed_levels);

            base_fluxes
                .iter()
                .enumerate()
                .map(move |(j, &base_j)| {
                    let perturbed_j = perturbed_fluxes.get(j).copied().unwrap_or(0.0);
                    let delta_j = perturbed_j - base_j;
                    let relative_change = delta_j / base_j.max(1e-10);

                    ControlCoefficient {
                        enzyme_index: i,
                        flux_index: j,
                        coefficient: relative_change / perturbation,
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

pub fn compute_elasticities<F>(
    base_metabolites: &[f64],
    n_enzymes: usize,
    perturbation: f64,
    compute_rates: F, // Function: metabolite_levels -> rates
) -> Vec<ElasticityCoefficient>
where
    F: Fn(&[f64]) -> Vec<f64>,
{
    let base_rates = compute_rates(base_metabolites);

    base_metabolites
        .iter()
        .enumerate()
        .flat_map(|(s, &base_s)| {
            let perturbed: Vec<f64> = base_metabolites
                .iter()
                .enumerate()
                .map(|(j, &level)| match j == s {
                    true => level * (1.0 + perturbation),
                    false => level,
                })
                .collect();

            let perturbed_rates = compute_rates(&perturbed);

            base_rates
                .iter()
                .enumerate()
                .map(move |(i, &base_v)| {
                    let perturbed_v = perturbed_rates.get(i).copied().unwrap_or(0.0);
                    let delta_v = perturbed_v - base_v;
                    let relative_change = delta_v / base_v.max(1e-10);

                    ElasticityCoefficient {
                        enzyme_index: i,
                        metabolite_index: s,
                        elasticity: relative_change / perturbation,
                    }
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

pub fn compute_reaction_delta_g(
    delta_g0: f64, // Standard free energy change (kJ/mol)
    substrate_concs: &[f64],
    product_concs: &[f64],
    stoich_substrate: &[f64], // Stoichiometric coefficients for substrates
    stoich_product: &[f64],   // Stoichiometric coefficients for products
    temperature: f64,         // Temperature in K
) -> f64 {
    let r = 8.314e-3; // Gas constant in kJ/(mol*K)

    let ln_q_products: f64 = product_concs
        .iter()
        .zip(stoich_product.iter())
        .map(|(&conc, &stoich)| stoich * (conc.max(1e-10)).ln())
        .sum();

    let ln_q_substrates: f64 = substrate_concs
        .iter()
        .zip(stoich_substrate.iter())
        .map(|(&conc, &stoich)| stoich * (conc.max(1e-10)).ln())
        .sum();

    let ln_q = ln_q_products - ln_q_substrates;

    delta_g0 + r * temperature * ln_q
}

pub fn analyze_pathway_thermodynamics(
    delta_g0_values: &[f64],           // Standard Delta G for each reaction
    metabolite_concentrations: &[f64], // Current concentrations
    pathway_stoichiometry: &[(Vec<usize>, Vec<usize>)], // (substrate indices, product indices) per reaction
    temperature: f64,
) -> ThermodynamicFeasibility {
    let delta_g_values: Vec<f64> = delta_g0_values
        .iter()
        .zip(pathway_stoichiometry.iter())
        .map(|(&dg0, (subs, prods))| {
            let sub_concs: Vec<f64> = subs
                .iter()
                .map(|&i| metabolite_concentrations.get(i).copied().unwrap_or(1.0))
                .collect();

            let prod_concs: Vec<f64> = prods
                .iter()
                .map(|&i| metabolite_concentrations.get(i).copied().unwrap_or(1.0))
                .collect();

            let stoich_sub: Vec<f64> = vec![1.0; sub_concs.len()];
            let stoich_prod: Vec<f64> = vec![1.0; prod_concs.len()];

            compute_reaction_delta_g(
                dg0,
                &sub_concs,
                &prod_concs,
                &stoich_sub,
                &stoich_prod,
                temperature,
            )
        })
        .collect();

    let all_negative = delta_g_values.iter().all(|&dg| dg < 0.0);
    let total_delta_g: f64 = delta_g_values.iter().sum();

    let (bottleneck_index, bottleneck_delta_g) = delta_g_values.iter().enumerate().fold(
        (None, f64::NEG_INFINITY),
        |(idx, max_dg), (i, &dg)| match dg > max_dg {
            true => (Some(i), dg),
            false => (idx, max_dg),
        },
    );

    ThermodynamicFeasibility {
        delta_g_values,
        all_negative,
        total_delta_g,
        bottleneck_index,
        bottleneck_delta_g,
    }
}

pub fn compute_pathway_yield(
    pathway: &Pathway,
    substrate_flux: f64,       // Input flux of substrate
    product_flux: f64,         // Output flux of product
    stoichiometric_yield: f64, // Theoretical moles product per mole substrate
) -> PathwayYield {
    let actual_yield = product_flux / substrate_flux.max(1e-10);
    let efficiency = actual_yield / stoichiometric_yield.max(1e-10);

    PathwayYield {
        pathway_id: pathway.id.clone(),
        substrate_consumed: (0, substrate_flux), // Placeholder indices
        product_formed: (0, product_flux),
        yield_ratio: actual_yield,
        theoretical_max: stoichiometric_yield,
        efficiency: efficiency.min(1.0), // Cap at 100% efficiency
    }
}

pub fn theoretical_yield(
    pathway_reactions: &[Vec<f64>], // Stoichiometry for each reaction
    substrate_index: usize,
    product_index: usize,
) -> f64 {

    pathway_reactions.iter().fold(1.0, |ratio, stoich| {
        let max_production = stoich
            .iter()
            .filter(|&&s| s > 0.0)
            .copied()
            .fold(0.0_f64, f64::max);

        let max_consumption = stoich
            .iter()
            .filter(|&&s| s < 0.0)
            .map(|s| s.abs())
            .fold(0.0_f64, f64::max);

        ratio * max_production / max_consumption.max(1e-10)
    })
}

pub fn analyze_pathway(
    pathway: &Pathway,
    delta_g0_values: &[f64],
    concentrations: &[f64],
    stoichiometry: &[(Vec<usize>, Vec<usize>)],
    control_coefficients: &[ControlCoefficient],
    substrate_flux: f64,
    product_flux: f64,
    stoichiometric_yield: f64,
    temperature: f64,
) -> PathwayVerdict {
    let thermo =
        analyze_pathway_thermodynamics(delta_g0_values, concentrations, stoichiometry, temperature);

    let yield_result =
        compute_pathway_yield(pathway, substrate_flux, product_flux, stoichiometric_yield);

    let bottlenecks = control_coefficients
        .iter()
        .filter(|c| pathway.reaction_indices.contains(&c.flux_index))
        .filter(|c| c.coefficient > 0.5)
        .count();

    PathwayVerdict {
        pathway: pathway.clone(),
        thermodynamically_feasible: thermo.all_negative,
        total_delta_g: thermo.total_delta_g,
        yield_ratio: yield_result.yield_ratio,
        is_valid_colimit: thermo.all_negative && yield_result.efficiency > 0.0,
        control_bottlenecks: bottlenecks,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FluxCoupling {
    FullyCoupled,
    PartiallyCoupled,
    DirectionallyCoupled,
    Uncoupled,
}

#[derive(Debug, Clone)]
pub struct FluxCouplingResult {
    pub reaction_i: usize,
    pub reaction_j: usize,
    pub coupling_type: FluxCoupling,
    pub coupling_ratio: Option<f64>,
}

pub fn analyze_flux_coupling(
    efms: &[ElementaryFluxMode],
    reaction_i: usize,
    reaction_j: usize,
) -> FluxCouplingResult {
    let efms_with_i: Vec<_> = efms
        .iter()
        .filter(|e| e.reaction_indices.contains(&reaction_i))
        .collect();

    let efms_with_j: Vec<_> = efms
        .iter()
        .filter(|e| e.reaction_indices.contains(&reaction_j))
        .collect();

    let efms_with_both: Vec<_> = efms
        .iter()
        .filter(|e| {
            e.reaction_indices.contains(&reaction_i) && e.reaction_indices.contains(&reaction_j)
        })
        .collect();

    let coupling_type = match (
        efms_with_i.len() == efms_with_both.len(),
        efms_with_j.len() == efms_with_both.len(),
    ) {
        (true, true) => FluxCoupling::FullyCoupled,
        (true, false) => FluxCoupling::PartiallyCoupled, // i implies j
        (false, true) => FluxCoupling::PartiallyCoupled, // j implies i
        (false, false) => match efms_with_both.is_empty() {
            true => FluxCoupling::Uncoupled,
            false => FluxCoupling::DirectionallyCoupled,
        },
    };

    let coupling_ratio = match coupling_type {
        FluxCoupling::FullyCoupled => efms_with_both.first().map(|e| {
            let idx_i = e
                .reaction_indices
                .iter()
                .position(|&r| r == reaction_i)
                .unwrap_or(0);
            let idx_j = e
                .reaction_indices
                .iter()
                .position(|&r| r == reaction_j)
                .unwrap_or(0);
            e.flux_ratios.get(idx_i).copied().unwrap_or(1.0)
                / e.flux_ratios.get(idx_j).copied().unwrap_or(1.0).max(1e-10)
        }),
        _ => None,
    };

    FluxCouplingResult {
        reaction_i,
        reaction_j,
        coupling_type,
        coupling_ratio,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_linear_pathway() {
        let pathway = Pathway::linear(
            "glycolysis",
            vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
            vec![0, 1, 2, 3, 4, 5, 6],
        );

        assert_eq!(pathway.length(), 10, "Glycolysis has 10 reactions");
        assert!(!pathway.is_cyclic, "Glycolysis is linear");
    }

    #[test]
    fn test_cyclic_pathway() {
        let pathway = Pathway::cyclic(
            "tca_cycle",
            vec![0, 1, 2, 3, 4, 5, 6, 7],
            vec![0, 1, 2, 3, 4, 5, 6, 7],
        );

        assert!(pathway.is_cyclic, "TCA cycle is cyclic");
    }

    #[test]
    fn test_summation_theorem_valid() {
        let coefficients = vec![
            ControlCoefficient {
                enzyme_index: 0,
                flux_index: 0,
                coefficient: 0.5,
            },
            ControlCoefficient {
                enzyme_index: 1,
                flux_index: 0,
                coefficient: 0.3,
            },
            ControlCoefficient {
                enzyme_index: 2,
                flux_index: 0,
                coefficient: 0.2,
            },
        ];

        let check = verify_summation_theorem(&coefficients, 0);

        assert!(
            (check.sum - 1.0).abs() < 1e-10,
            "Control coefficients sum to 1"
        );
        assert!(check.is_valid, "Summation theorem satisfied");
    }

    #[test]
    fn test_summation_theorem_violation() {
        let coefficients = vec![
            ControlCoefficient {
                enzyme_index: 0,
                flux_index: 0,
                coefficient: 0.5,
            },
            ControlCoefficient {
                enzyme_index: 1,
                flux_index: 0,
                coefficient: 0.2,
            },
        ];

        let check = verify_summation_theorem(&coefficients, 0);

        assert!(!check.is_valid, "Summation theorem violated when sum != 1");
    }

    #[test]
    fn test_connectivity_theorem() {
        let controls = vec![
            ControlCoefficient {
                enzyme_index: 0,
                flux_index: 0,
                coefficient: 0.5,
            },
            ControlCoefficient {
                enzyme_index: 1,
                flux_index: 0,
                coefficient: 0.5,
            },
        ];

        let elasticities = vec![
            ElasticityCoefficient {
                enzyme_index: 0,
                metabolite_index: 0,
                elasticity: 2.0,
            },
            ElasticityCoefficient {
                enzyme_index: 1,
                metabolite_index: 0,
                elasticity: -2.0,
            },
        ];

        let check = verify_connectivity_theorem(&controls, &elasticities, 0, 0);

        assert!((check.sum).abs() < 1e-10, "C*epsilon sum to zero");
        assert!(check.is_valid, "Connectivity theorem satisfied");
    }

    #[test]
    fn test_thermodynamically_feasible() {
        let delta_g0 = vec![-30.0, -15.0, -10.0]; // kJ/mol
        let concentrations = vec![1.0, 1.0, 1.0, 1.0]; // All at standard
        let stoichiometry = vec![(vec![0], vec![1]), (vec![1], vec![2]), (vec![2], vec![3])];

        let result = analyze_pathway_thermodynamics(
            &delta_g0,
            &concentrations,
            &stoichiometry,
            310.0, // 37 C
        );

        assert!(
            result.all_negative,
            "All negative Delta G values are feasible"
        );
        assert!(
            result.total_delta_g < 0.0,
            "Total pathway Delta G is negative"
        );
    }

    #[test]
    fn test_thermodynamic_bottleneck() {
        let delta_g0 = vec![-30.0, 5.0, -10.0]; // Middle step unfavorable
        let concentrations = vec![1.0; 4];
        let stoichiometry = vec![(vec![0], vec![1]), (vec![1], vec![2]), (vec![2], vec![3])];

        let result =
            analyze_pathway_thermodynamics(&delta_g0, &concentrations, &stoichiometry, 310.0);

        assert!(
            !result.all_negative,
            "Not all negative when one is positive"
        );
        assert_eq!(
            result.bottleneck_index,
            Some(1),
            "Middle step is bottleneck"
        );
    }

    #[test]
    fn test_yield_calculation() {
        let pathway = Pathway::linear("test", vec![0, 1], vec![0, 1, 2]);

        let yield_result = compute_pathway_yield(
            &pathway, 10.0, // Substrate consumed
            8.0,  // Product formed
            1.0,  // 1:1 stoichiometry
        );

        assert!(
            (yield_result.yield_ratio - 0.8).abs() < 1e-10,
            "Yield = 8/10 = 0.8"
        );
        assert!(
            (yield_result.efficiency - 0.8).abs() < 1e-10,
            "Efficiency = 80%"
        );
    }

    #[test]
    fn test_fully_coupled_reactions() {
        let efms = vec![ElementaryFluxMode {
            id: 0,
            reaction_indices: [0, 1].into_iter().collect(),
            flux_ratios: vec![1.0, 1.0],
            is_reversible: false,
        }];

        let result = analyze_flux_coupling(&efms, 0, 1);

        assert_eq!(
            result.coupling_type,
            FluxCoupling::FullyCoupled,
            "Reactions always together are fully coupled"
        );
        assert!(
            result.coupling_ratio.is_some(),
            "Coupling ratio computed for fully coupled"
        );
    }

    #[test]
    fn test_uncoupled_reactions() {
        let efms = vec![
            ElementaryFluxMode {
                id: 0,
                reaction_indices: std::iter::once(0).collect(),
                flux_ratios: vec![1.0],
                is_reversible: false,
            },
            ElementaryFluxMode {
                id: 1,
                reaction_indices: std::iter::once(1).collect(),
                flux_ratios: vec![1.0],
                is_reversible: false,
            },
        ];

        let result = analyze_flux_coupling(&efms, 0, 1);

        assert_eq!(
            result.coupling_type,
            FluxCoupling::Uncoupled,
            "Reactions in separate EFMs are uncoupled"
        );
    }

    #[test]
    fn test_efm_decomposition() {
        let efms = vec![
            ElementaryFluxMode {
                id: 0,
                reaction_indices: [0, 1].into_iter().collect(),
                flux_ratios: vec![1.0, 1.0],
                is_reversible: false,
            },
            ElementaryFluxMode {
                id: 1,
                reaction_indices: [2, 3].into_iter().collect(),
                flux_ratios: vec![1.0, 1.0],
                is_reversible: false,
            },
        ];

        let flux = vec![1.0, 1.0, 0.0, 0.0];
        let decomposition = decompose_into_efms(&flux, &efms);

        assert!(
            !decomposition.is_empty(),
            "Flux can be decomposed into EFMs"
        );
        assert_eq!(decomposition[0].0, 0, "First EFM matches the flux");
    }

    #[test]
    fn test_delta_g_at_standard() {
        let dg0 = -30.0;
        let substrates = vec![1.0];
        let products = vec![1.0];
        let stoich_s = vec![1.0];
        let stoich_p = vec![1.0];

        let dg = compute_reaction_delta_g(dg0, &substrates, &products, &stoich_s, &stoich_p, 298.0);

        assert!(
            (dg - dg0).abs() < 1e-6,
            "At standard conditions, Delta G = Delta G0"
        );
    }

    #[test]
    fn test_delta_g_with_concentration() {
        let dg0 = -30.0;
        let substrates = vec![1.0];
        let products = vec![10.0]; // 10x higher product
        let stoich_s = vec![1.0];
        let stoich_p = vec![1.0];

        let dg = compute_reaction_delta_g(dg0, &substrates, &products, &stoich_s, &stoich_p, 298.0);

        assert!(dg > dg0, "High product concentration increases Delta G");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pathway_analysis.rs
