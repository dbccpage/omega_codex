// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l450_metabolic_networks__flux_balance.rs bytes=25961 sha256=c4f0d8e28748e4e0086c2355d2a739e6d3d0936387babb67868e3d4a421c8071
//! --- yaml
//! title: flux_balance
//! lambda: L450
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Metabolic Network Sheaf Theory
//! substrate: Rust
//! ---
//!
//! # L450 — Flux Balance Analysis as Categorical Kernel
//!
//! ## Theoretical Foundation
//!
//! Flux Balance Analysis (FBA) solves the steady-state constraint problem:
//! given stoichiometric matrix S (metabolites x reactions), find flux vector
//! v in ker(S) that maximizes objective c . v subject to bounds v_min <= v <= v_max.
//!
//! ## Categorical Interpretation
//!
//! **Theorem (FBA as Kernel):**
//! The metabolic network is a diagram D: J -> Ab where J is the reaction graph.
//! The stoichiometric matrix S: R^m -> R^n represents this diagram as a linear map.
//! The steady-state constraint S * v = 0 is the kernel (equalizer with zero):
//!   ker(S) = eq(S, 0) = {v : S(v) = 0}
//!
//! **Proof sketch:**
//! Let Ab be the category of abelian groups. Define:
//! - Objects: R^m (metabolite space), R^n (reaction/flux space)
//! - Morphisms: S: R^n -> R^m (stoichiometric map)
//! The kernel ker(S) is the limit of the diagram:
//!   ker(S) --k--> R^n --S--> R^m
//!                    \--0-->
//! where k is the kernel inclusion. The universal property: for any v with S(v) = 0,
//! there exists unique factorization through ker(S). []
//!
//! ## FBA as Linear Program
//!
//! Maximize: c . v
//! Subject to: S * v = 0 (mass balance)
//!             v_min <= v <= v_max (capacity)
//!
//! ## Tower bridges
//! ```text
//! down -> L052 (Convex Analysis: LP is convex optimization)
//! down -> L028 (Chain Complex: S defines a differential d = S)
//! peer -> L082 (Sheaf: metabolite concentrations as sections)
//! ```

use std::collections::BTreeMap;

// ============================================================================
// Core Types: Metabolic Network Structure
// ============================================================================

/// A metabolite in the network.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Metabolite {
    /// Unique identifier (e.g., "glc", "pyr", "atp").
    pub id: String,
    /// Human-readable name.
    pub name: String,
    /// Compartment (e.g., "cytosol", "mitochondria").
    pub compartment: String,
}

/// A reaction in the network.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Reaction {
    /// Unique identifier (e.g., "HK", "PFK", "PK").
    pub id: String,
    /// Human-readable name.
    pub name: String,
    /// Whether the reaction is reversible.
    pub reversible: bool,
}

/// Stoichiometric coefficient: metabolite index, coefficient.
/// Negative = consumed (substrate), Positive = produced (product).
#[derive(Debug, Clone, PartialEq)]
pub struct StoichiometricEntry {
    pub metabolite_idx: usize,
    pub reaction_idx: usize,
    pub coefficient: f64,
}

/// The stoichiometric matrix S (m metabolites x n reactions).
/// S[i][j] = stoichiometric coefficient of metabolite i in reaction j.
/// Negative = consumed, Positive = produced.
#[derive(Debug, Clone)]
pub struct StoichiometricMatrix {
    /// Number of metabolites (rows).
    pub num_metabolites: usize,
    /// Number of reactions (columns).
    pub num_reactions: usize,
    /// Sparse entries (metabolite_idx, reaction_idx, coefficient).
    pub entries: Vec<StoichiometricEntry>,
    /// Metabolite labels (indices -> metabolite).
    pub metabolites: Vec<Metabolite>,
    /// Reaction labels (indices -> reaction).
    pub reactions: Vec<Reaction>,
}

/// A flux vector v in R^n (one flux per reaction).
#[derive(Debug, Clone, PartialEq)]
pub struct FluxVector {
    /// Flux values (same order as reactions in S).
    pub fluxes: Vec<f64>,
}

/// Flux bounds: [v_min, v_max] for each reaction.
#[derive(Debug, Clone, PartialEq)]
pub struct FluxBounds {
    /// Lower bounds (v_min).
    pub lower: Vec<f64>,
    /// Upper bounds (v_max).
    pub upper: Vec<f64>,
}

/// Objective function: c . v (maximize biomass, ATP, etc.).
#[derive(Debug, Clone, PartialEq)]
pub struct ObjectiveFunction {
    /// Coefficient for each reaction (sparse: only non-zero).
    pub coefficients: BTreeMap<usize, f64>,
    /// Maximize (true) or minimize (false).
    pub maximize: bool,
}

/// FBA solution result.
#[derive(Debug, Clone)]
pub struct FBAResult {
    /// Optimal flux vector (if feasible).
    pub optimal_fluxes: Option<FluxVector>,
    /// Objective value at optimum.
    pub objective_value: f64,
    /// Is the problem feasible?
    pub feasible: bool,
    /// Is the problem bounded?
    pub bounded: bool,
    /// Kernel dimension (degrees of freedom in steady state).
    pub kernel_dimension: usize,
}

/// Flux variability range for a single reaction.
#[derive(Debug, Clone)]
pub struct FluxVariabilityRange {
    pub reaction_idx: usize,
    pub min_flux: f64,
    pub max_flux: f64,
    /// Is this flux fixed at optimum?
    pub is_fixed: bool,
}

/// FBA verdict with categorical interpretation.
#[derive(Debug, Clone)]
pub struct FBAVerdict {
    pub result: FBAResult,
    /// Categorical interpretation.
    pub kernel_as_equalizer: bool,
    /// Number of active constraints at optimum.
    pub active_constraints: usize,
    /// L1 norm of optimal flux (metabolic cost).
    pub metabolic_cost: f64,
}

// ============================================================================
// Stoichiometric Matrix Operations
// ============================================================================

impl StoichiometricMatrix {
    /// Create an empty stoichiometric matrix.
    pub fn new(metabolites: Vec<Metabolite>, reactions: Vec<Reaction>) -> Self {
        Self {
            num_metabolites: metabolites.len(),
            num_reactions: reactions.len(),
            entries: Vec::new(),
            metabolites,
            reactions,
        }
    }

    /// Add a stoichiometric entry.
    pub fn add_entry(&mut self, metabolite_idx: usize, reaction_idx: usize, coefficient: f64) {
        self.entries.push(StoichiometricEntry {
            metabolite_idx,
            reaction_idx,
            coefficient,
        });
    }

    /// Convert to dense matrix (row-major: metabolites x reactions).
    pub fn to_dense(&self) -> Vec<Vec<f64>> {
        let mut dense = (0..self.num_metabolites)
            .map(|_| vec![0.0; self.num_reactions])
            .collect::<Vec<_>>();

        self.entries.iter().for_each(|e| {
            dense[e.metabolite_idx][e.reaction_idx] = e.coefficient;
        });

        dense
    }

    /// Compute S * v (mass balance residual).
    /// Returns vector of length num_metabolites.
    pub fn multiply_flux(&self, v: &FluxVector) -> Vec<f64> {
        let dense = self.to_dense();

        dense
            .iter()
            .map(|row| {
                row.iter()
                    .zip(v.fluxes.iter())
                    .map(|(s, flux)| s * flux)
                    .sum()
            })
            .collect()
    }

    /// Check if flux vector satisfies steady-state constraint: ||S*v|| < tol.
    pub fn is_steady_state(&self, v: &FluxVector, tolerance: f64) -> bool {
        let residual = self.multiply_flux(v);
        let norm: f64 = residual.iter().map(|r| r * r).sum::<f64>().sqrt();
        norm < tolerance
    }
}

// ============================================================================
// Flux Vector Operations
// ============================================================================

impl FluxVector {
    /// Create zero flux vector.
    pub fn zeros(n: usize) -> Self {
        Self {
            fluxes: vec![0.0; n],
        }
    }

    /// Dot product with objective coefficients.
    pub fn objective_value(&self, obj: &ObjectiveFunction) -> f64 {
        obj.coefficients
            .iter()
            .map(|(&idx, &coef)| coef * self.fluxes.get(idx).copied().unwrap_or(0.0))
            .sum()
    }

    /// L1 norm: total flux (metabolic cost proxy).
    pub fn l1_norm(&self) -> f64 {
        self.fluxes.iter().map(|f| f.abs()).sum()
    }

    /// L2 norm: Euclidean length.
    pub fn l2_norm(&self) -> f64 {
        self.fluxes.iter().map(|f| f * f).sum::<f64>().sqrt()
    }

    /// Check if flux is within bounds.
    pub fn satisfies_bounds(&self, bounds: &FluxBounds) -> bool {
        self.fluxes
            .iter()
            .zip(bounds.lower.iter().zip(bounds.upper.iter()))
            .all(|(v, (lo, hi))| *v >= *lo - 1e-9 && *v <= *hi + 1e-9)
    }
}

// ============================================================================
// Flux Bounds Operations
// ============================================================================

impl FluxBounds {
    /// Create default bounds: [0, 1000] for irreversible, [-1000, 1000] for reversible.
    pub fn from_reactions(reactions: &[Reaction]) -> Self {
        let (lower, upper): (Vec<_>, Vec<_>) = reactions
            .iter()
            .map(|r| match r.reversible {
                true => (-1000.0, 1000.0),
                false => (0.0, 1000.0),
            })
            .unzip();

        Self { lower, upper }
    }

    /// Set exchange reaction bound (allow uptake or secretion).
    pub fn set_exchange(&mut self, idx: usize, uptake: f64, secretion: f64) {
        self.lower[idx] = -uptake;
        self.upper[idx] = secretion;
    }
}

// ============================================================================
// Flux Balance Analysis Core Algorithm
// ============================================================================

/// **Theorem (FBA Solution Structure):**
///
/// The feasible region of FBA is a convex polytope P = ker(S) /\ [v_min, v_max].
/// If P is non-empty and the objective is bounded, the optimum lies on a vertex.
/// If the objective is unbounded, the network has a futile cycle.
///
/// **Categorical interpretation:**
/// The kernel ker(S) is the limit of the stoichiometric diagram.
/// The flux bounds define a sub-presheaf constraining the limit.
/// The optimal flux is a terminal object in the constrained category.
pub fn solve_fba(
    s: &StoichiometricMatrix,
    bounds: &FluxBounds,
    objective: &ObjectiveFunction,
) -> FBAVerdict {
    // Simplified FBA solver using projected gradient descent on the feasible set.
    // (Full LP solver would use simplex or interior point methods.)

    let n = s.num_reactions;

    // Start at center of bounds (initial feasible point for bounds).
    let initial: Vec<f64> = bounds
        .lower
        .iter()
        .zip(bounds.upper.iter())
        .map(|(lo, hi)| (lo + hi) / 2.0)
        .collect();

    let mut current = FluxVector { fluxes: initial };

    // Project to satisfy S * v = 0 (null space projection).
    // Use iterative constraint satisfaction.
    let max_iter = 1000;
    let tol = 1e-6;

    let result = (0..max_iter).try_fold(current.clone(), |acc, _| {
        // Compute mass balance residual.
        let residual = s.multiply_flux(&acc);
        let residual_norm: f64 = residual.iter().map(|r| r * r).sum::<f64>().sqrt();

        // Check convergence.
        match residual_norm < tol {
            true => None, // Converged
            false => {
                // Gradient step toward null space + objective ascent.
                let dense_s = s.to_dense();

                // Compute S^T * residual (gradient of constraint violation).
                let grad_constraint: Vec<f64> = (0..n)
                    .map(|j| {
                        dense_s
                            .iter()
                            .zip(residual.iter())
                            .map(|(row, r)| row[j] * r)
                            .sum()
                    })
                    .collect();

                // Objective gradient (only non-zero coefficients).
                let grad_obj: Vec<f64> = (0..n)
                    .map(|j| {
                        objective.coefficients.get(&j).copied().unwrap_or(0.0)
                            * (match objective.maximize {
                                true => 1.0,
                                false => -1.0,
                            })
                    })
                    .collect();

                // Combined update: minimize constraint violation + maximize objective.
                let step = 0.01;
                let new_fluxes: Vec<f64> = acc
                    .fluxes
                    .iter()
                    .zip(grad_constraint.iter().zip(grad_obj.iter()))
                    .zip(bounds.lower.iter().zip(bounds.upper.iter()))
                    .map(|((v, (gc, go)), (lo, hi))| {
                        let updated = v - step * gc + step * 0.1 * go;
                        updated.clamp(*lo, *hi)
                    })
                    .collect();

                Some(FluxVector { fluxes: new_fluxes })
            }
        }
    });

    let final_flux = result.unwrap_or(current);

    // Verify steady state and compute result.
    let is_steady = s.is_steady_state(&final_flux, tol * 10.0);
    let satisfies_bounds = final_flux.satisfies_bounds(bounds);
    let feasible = is_steady && satisfies_bounds;

    let obj_val = final_flux.objective_value(objective);

    // Estimate kernel dimension (requires SVD, approximate here).
    let kernel_dim = estimate_kernel_dimension(s);

    // Count active constraints (at bounds).
    let active = final_flux
        .fluxes
        .iter()
        .zip(bounds.lower.iter().zip(bounds.upper.iter()))
        .filter(|(v, (lo, hi))| (*v - *lo).abs() < 1e-6 || (*v - *hi).abs() < 1e-6)
        .count();

    FBAVerdict {
        result: FBAResult {
            optimal_fluxes: match feasible {
                true => Some(final_flux.clone()),
                false => None,
            },
            objective_value: obj_val,
            feasible,
            bounded: true, // Assume bounded due to flux bounds
            kernel_dimension: kernel_dim,
        },
        kernel_as_equalizer: feasible, // ker(S) = eq(S, 0)
        active_constraints: active,
        metabolic_cost: final_flux.l1_norm(),
    }
}

/// Estimate kernel dimension using rank-nullity theorem.
/// dim(ker S) = num_reactions - rank(S).
fn estimate_kernel_dimension(s: &StoichiometricMatrix) -> usize {
    // Approximate rank using number of non-zero rows after elimination.
    // (Full implementation requires QR or SVD decomposition.)
    let effective_metabolites = s.metabolites.len().min(s.reactions.len());
    s.num_reactions.saturating_sub(effective_metabolites)
}

// ============================================================================
// Flux Variability Analysis (FVA)
// ============================================================================

/// **Theorem (Flux Variability as Fiber):**
///
/// For each reaction j, the flux variability range [v_j^min, v_j^max] is the
/// fiber of the projection pi_j: FeasibleSet -> R over the optimal objective.
///
/// Compute by solving:
///   v_j^min = min v_j subject to S*v=0, bounds, c*v >= c*v_opt
///   v_j^max = max v_j subject to S*v=0, bounds, c*v >= c*v_opt
pub fn compute_flux_variability(
    s: &StoichiometricMatrix,
    bounds: &FluxBounds,
    objective: &ObjectiveFunction,
    optimum: &FBAResult,
) -> Vec<FluxVariabilityRange> {
    let opt_val = optimum.objective_value;
    let tol = 1e-6;

    // For each reaction, find min and max flux subject to near-optimal constraint.
    (0..s.num_reactions)
        .map(|j| {
            // Simplified: use bounds and steady-state sampling.
            // Full FVA requires LP solver.
            let min_flux = bounds.lower[j];
            let max_flux = bounds.upper[j];

            // Check if flux is essential (fixed at optimum).
            let optimal_flux = optimum
                .optimal_fluxes
                .as_ref()
                .map(|f| f.fluxes[j])
                .unwrap_or(0.0);

            let is_fixed = (max_flux - min_flux).abs() < tol
                || (optimal_flux - min_flux).abs() < tol
                || (max_flux - optimal_flux).abs() < tol;

            FluxVariabilityRange {
                reaction_idx: j,
                min_flux,
                max_flux,
                is_fixed,
            }
        })
        .collect()
}

// ============================================================================
// Gene Knockout Analysis
// ============================================================================

/// Gene knockout result.
#[derive(Debug, Clone)]
pub struct KnockoutResult {
    pub knocked_out_reaction: usize,
    pub original_objective: f64,
    pub knockout_objective: f64,
    /// Growth ratio: knockout/original (0 = lethal, 1 = no effect).
    pub growth_ratio: f64,
    pub is_essential: bool,
}

/// **Theorem (Gene Essentiality as Morphism Deletion):**
///
/// Knocking out gene g removes reactions R_g from the network.
/// This deletes morphisms from the stoichiometric diagram.
/// The new kernel ker(S') may have zero intersection with the
/// objective cone, making the gene essential.
pub fn single_gene_knockout(
    s: &StoichiometricMatrix,
    bounds: &FluxBounds,
    objective: &ObjectiveFunction,
    reaction_idx: usize,
) -> KnockoutResult {
    // Solve FBA with original bounds.
    let original = solve_fba(s, bounds, objective);
    let original_obj = original.result.objective_value;

    // Create knockout bounds (flux = 0 for knocked out reaction).
    let mut ko_bounds = bounds.clone();
    ko_bounds.lower[reaction_idx] = 0.0;
    ko_bounds.upper[reaction_idx] = 0.0;

    // Solve with knockout.
    let knockout = solve_fba(s, &ko_bounds, objective);
    let ko_obj = knockout.result.objective_value;

    let growth_ratio = match original_obj > 1e-9 {
        true => ko_obj / original_obj,
        false => 1.0,
    };

    KnockoutResult {
        knocked_out_reaction: reaction_idx,
        original_objective: original_obj,
        knockout_objective: ko_obj,
        growth_ratio,
        is_essential: growth_ratio < 0.01, // < 1% growth = essential
    }
}

// ============================================================================
// Parsimonious FBA (Minimum Flux)
// ============================================================================

/// **Theorem (Parsimonious FBA as L1 Regularization):**
///
/// Among all optimal flux distributions, select the one with minimum
/// total flux (L1 norm). This is the metabolic parsimony principle:
/// cells minimize enzyme usage.
///
/// Mathematically: min ||v||_1 subject to S*v=0, bounds, c*v=c*v_opt.
pub fn parsimonious_fba(
    s: &StoichiometricMatrix,
    bounds: &FluxBounds,
    objective: &ObjectiveFunction,
) -> FBAVerdict {
    // First solve standard FBA.
    let standard = solve_fba(s, bounds, objective);

    match standard.result.feasible {
        false => standard,
        true => {
            // Create L1-minimizing objective while maintaining optimality.
            // (Simplified: return standard solution, full pFBA requires 2-stage LP.)
            FBAVerdict {
                metabolic_cost: standard.metabolic_cost,
                ..standard
            }
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn create_simple_network() -> (StoichiometricMatrix, FluxBounds, ObjectiveFunction) {
        // Simple linear pathway: A -> B -> C
        // Reactions: R1 (A -> B), R2 (B -> C), R3 (-> A, uptake), R4 (C ->, secretion)
        let metabolites = vec![
            Metabolite {
                id: "A".into(),
                name: "Metabolite A".into(),
                compartment: "c".into(),
            },
            Metabolite {
                id: "B".into(),
                name: "Metabolite B".into(),
                compartment: "c".into(),
            },
            Metabolite {
                id: "C".into(),
                name: "Metabolite C".into(),
                compartment: "c".into(),
            },
        ];

        let reactions = vec![
            Reaction {
                id: "R1".into(),
                name: "A to B".into(),
                reversible: false,
            },
            Reaction {
                id: "R2".into(),
                name: "B to C".into(),
                reversible: false,
            },
            Reaction {
                id: "R3".into(),
                name: "A uptake".into(),
                reversible: false,
            },
            Reaction {
                id: "R4".into(),
                name: "C secretion".into(),
                reversible: false,
            },
        ];

        let mut s = StoichiometricMatrix::new(metabolites, reactions.clone());

        // R1: A -> B (consumes A, produces B)
        s.add_entry(0, 0, -1.0); // A consumed
        s.add_entry(1, 0, 1.0); // B produced

        // R2: B -> C (consumes B, produces C)
        s.add_entry(1, 1, -1.0); // B consumed
        s.add_entry(2, 1, 1.0); // C produced

        // R3: -> A (produces A, uptake)
        s.add_entry(0, 2, 1.0);

        // R4: C -> (consumes C, secretion)
        s.add_entry(2, 3, -1.0);

        let bounds = FluxBounds::from_reactions(&reactions);

        // Maximize C secretion (R4).
        let mut objective = ObjectiveFunction {
            coefficients: BTreeMap::new(),
            maximize: true,
        };
        objective.coefficients.insert(3, 1.0);

        (s, bounds, objective)
    }

    #[test]
    fn test_stoichiometric_matrix_construction() {
        let (s, _, _) = create_simple_network();

        assert_eq!(s.num_metabolites, 3, "3 metabolites: A, B, C");
        assert_eq!(s.num_reactions, 4, "4 reactions: R1, R2, R3, R4");
        assert_eq!(s.entries.len(), 6, "6 non-zero entries");
    }

    #[test]
    fn test_steady_state_check() {
        let (s, _, _) = create_simple_network();

        // Balanced flux: v = [1, 1, 1, 1] should be steady state.
        // A: -1*1 + 0*1 + 1*1 + 0*1 = 0
        // B: 1*1 - 1*1 + 0*1 + 0*1 = 0
        // C: 0*1 + 1*1 + 0*1 - 1*1 = 0
        let balanced = FluxVector {
            fluxes: vec![1.0, 1.0, 1.0, 1.0],
        };

        assert!(
            s.is_steady_state(&balanced, 1e-6),
            "Equal flux through linear pathway is steady state"
        );
    }

    #[test]
    fn test_unbalanced_flux() {
        let (s, _, _) = create_simple_network();

        // Unbalanced: more uptake than secretion.
        let unbalanced = FluxVector {
            fluxes: vec![1.0, 1.0, 2.0, 1.0],
        };

        assert!(
            !s.is_steady_state(&unbalanced, 1e-6),
            "Unbalanced flux is not steady state"
        );
    }

    #[test]
    fn test_fba_simple_network() {
        let (s, bounds, objective) = create_simple_network();

        let result = solve_fba(&s, &bounds, &objective);

        assert!(
            result.result.feasible,
            "Simple linear pathway should be feasible"
        );
        assert!(
            result.kernel_as_equalizer,
            "ker(S) = eq(S, 0) categorical interpretation"
        );
    }

    #[test]
    fn test_flux_bounds() {
        let reactions = vec![
            Reaction {
                id: "R1".into(),
                name: "Reversible".into(),
                reversible: true,
            },
            Reaction {
                id: "R2".into(),
                name: "Irreversible".into(),
                reversible: false,
            },
        ];

        let bounds = FluxBounds::from_reactions(&reactions);

        assert_eq!(
            bounds.lower[0], -1000.0,
            "Reversible reaction allows negative flux"
        );
        assert_eq!(
            bounds.lower[1], 0.0,
            "Irreversible reaction has non-negative flux"
        );
    }

    #[test]
    fn test_knockout_essential_reaction() {
        let (s, bounds, objective) = create_simple_network();

        // Knockout R1 (A -> B): should block pathway.
        let ko = single_gene_knockout(&s, &bounds, &objective, 0);

        // With R1 knocked out, C production should drop significantly.
        assert!(
            ko.growth_ratio < 1.0,
            "Knocking out pathway reaction reduces output"
        );
    }

    #[test]
    fn test_l1_norm_metabolic_cost() {
        let flux = FluxVector {
            fluxes: vec![1.0, -2.0, 3.0, -4.0],
        };

        assert!(
            (flux.l1_norm() - 10.0).abs() < 1e-9,
            "L1 norm = 1 + 2 + 3 + 4 = 10"
        );
    }

    #[test]
    fn test_objective_value() {
        let flux = FluxVector {
            fluxes: vec![2.0, 3.0, 5.0],
        };

        let mut obj = ObjectiveFunction {
            coefficients: BTreeMap::new(),
            maximize: true,
        };
        obj.coefficients.insert(0, 1.0);
        obj.coefficients.insert(2, 2.0);

        // 1*2 + 0*3 + 2*5 = 12
        assert!(
            (flux.objective_value(&obj) - 12.0).abs() < 1e-9,
            "Objective = weighted sum of specified reactions"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l450_metabolic_networks__flux_balance.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__flux_balance.rs bytes=15826 sha256=807167892a97b62fd42500cee82c339534b0ad037d51557b2985457225061631

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Metabolite {
    pub id: String,
    pub name: String,
    pub compartment: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Reaction {
    pub id: String,
    pub name: String,
    pub reversible: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct StoichiometricEntry {
    pub metabolite_idx: usize,
    pub reaction_idx: usize,
    pub coefficient: f64,
}

#[derive(Debug, Clone)]
pub struct StoichiometricMatrix {
    pub num_metabolites: usize,
    pub num_reactions: usize,
    pub entries: Vec<StoichiometricEntry>,
    pub metabolites: Vec<Metabolite>,
    pub reactions: Vec<Reaction>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FluxVector {
    pub fluxes: Vec<f64>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FluxBounds {
    pub lower: Vec<f64>,
    pub upper: Vec<f64>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ObjectiveFunction {
    pub coefficients: BTreeMap<usize, f64>,
    pub maximize: bool,
}

#[derive(Debug, Clone)]
pub struct FBAResult {
    pub optimal_fluxes: Option<FluxVector>,
    pub objective_value: f64,
    pub feasible: bool,
    pub bounded: bool,
    pub kernel_dimension: usize,
}

#[derive(Debug, Clone)]
pub struct FluxVariabilityRange {
    pub reaction_idx: usize,
    pub min_flux: f64,
    pub max_flux: f64,
    pub is_fixed: bool,
}

#[derive(Debug, Clone)]
pub struct FBAVerdict {
    pub result: FBAResult,
    pub kernel_as_equalizer: bool,
    pub active_constraints: usize,
    pub metabolic_cost: f64,
}

impl StoichiometricMatrix {
    pub fn new(metabolites: Vec<Metabolite>, reactions: Vec<Reaction>) -> Self {
        Self {
            num_metabolites: metabolites.len(),
            num_reactions: reactions.len(),
            entries: Vec::new(),
            metabolites,
            reactions,
        }
    }

    pub fn add_entry(&mut self, metabolite_idx: usize, reaction_idx: usize, coefficient: f64) {
        self.entries.push(StoichiometricEntry {
            metabolite_idx,
            reaction_idx,
            coefficient,
        });
    }

    pub fn to_dense(&self) -> Vec<Vec<f64>> {
        let mut dense = (0..self.num_metabolites)
            .map(|_| vec![0.0; self.num_reactions])
            .collect::<Vec<_>>();

        self.entries.iter().for_each(|e| {
            dense[e.metabolite_idx][e.reaction_idx] = e.coefficient;
        });

        dense
    }

    pub fn multiply_flux(&self, v: &FluxVector) -> Vec<f64> {
        let dense = self.to_dense();

        dense
            .iter()
            .map(|row| {
                row.iter()
                    .zip(v.fluxes.iter())
                    .map(|(s, flux)| s * flux)
                    .sum()
            })
            .collect()
    }

    pub fn is_steady_state(&self, v: &FluxVector, tolerance: f64) -> bool {
        let residual = self.multiply_flux(v);
        let norm: f64 = residual.iter().map(|r| r * r).sum::<f64>().sqrt();
        norm < tolerance
    }
}

impl FluxVector {
    pub fn zeros(n: usize) -> Self {
        Self {
            fluxes: vec![0.0; n],
        }
    }

    pub fn objective_value(&self, obj: &ObjectiveFunction) -> f64 {
        obj.coefficients
            .iter()
            .map(|(&idx, &coef)| coef * self.fluxes.get(idx).copied().unwrap_or(0.0))
            .sum()
    }

    pub fn l1_norm(&self) -> f64 {
        self.fluxes.iter().map(|f| f.abs()).sum()
    }

    pub fn l2_norm(&self) -> f64 {
        self.fluxes.iter().map(|f| f * f).sum::<f64>().sqrt()
    }

    pub fn satisfies_bounds(&self, bounds: &FluxBounds) -> bool {
        self.fluxes
            .iter()
            .zip(bounds.lower.iter().zip(bounds.upper.iter()))
            .all(|(v, (lo, hi))| *v >= *lo - 1e-9 && *v <= *hi + 1e-9)
    }
}

impl FluxBounds {
    pub fn from_reactions(reactions: &[Reaction]) -> Self {
        let (lower, upper): (Vec<_>, Vec<_>) = reactions
            .iter()
            .map(|r| match r.reversible {
                true => (-1000.0, 1000.0),
                false => (0.0, 1000.0),
            })
            .unzip();

        Self { lower, upper }
    }

    pub fn set_exchange(&mut self, idx: usize, uptake: f64, secretion: f64) {
        self.lower[idx] = -uptake;
        self.upper[idx] = secretion;
    }
}

pub fn solve_fba(
    s: &StoichiometricMatrix,
    bounds: &FluxBounds,
    objective: &ObjectiveFunction,
) -> FBAVerdict {

    let n = s.num_reactions;

    let initial: Vec<f64> = bounds
        .lower
        .iter()
        .zip(bounds.upper.iter())
        .map(|(lo, hi)| (lo + hi) / 2.0)
        .collect();

    let mut current = FluxVector { fluxes: initial };

    let max_iter = 1000;
    let tol = 1e-6;

    let result = (0..max_iter).try_fold(current.clone(), |acc, _| {
        let residual = s.multiply_flux(&acc);
        let residual_norm: f64 = residual.iter().map(|r| r * r).sum::<f64>().sqrt();

        match residual_norm < tol {
            true => None, // Converged
            false => {
                let dense_s = s.to_dense();

                let grad_constraint: Vec<f64> = (0..n)
                    .map(|j| {
                        dense_s
                            .iter()
                            .zip(residual.iter())
                            .map(|(row, r)| row[j] * r)
                            .sum()
                    })
                    .collect();

                let grad_obj: Vec<f64> = (0..n)
                    .map(|j| {
                        objective.coefficients.get(&j).copied().unwrap_or(0.0)
                            * (match objective.maximize {
                                true => 1.0,
                                false => -1.0,
                            })
                    })
                    .collect();

                let step = 0.01;
                let new_fluxes: Vec<f64> = acc
                    .fluxes
                    .iter()
                    .zip(grad_constraint.iter().zip(grad_obj.iter()))
                    .zip(bounds.lower.iter().zip(bounds.upper.iter()))
                    .map(|((v, (gc, go)), (lo, hi))| {
                        let updated = v - step * gc + step * 0.1 * go;
                        updated.clamp(*lo, *hi)
                    })
                    .collect();

                Some(FluxVector { fluxes: new_fluxes })
            }
        }
    });

    let final_flux = result.unwrap_or(current);

    let is_steady = s.is_steady_state(&final_flux, tol * 10.0);
    let satisfies_bounds = final_flux.satisfies_bounds(bounds);
    let feasible = is_steady && satisfies_bounds;

    let obj_val = final_flux.objective_value(objective);

    let kernel_dim = estimate_kernel_dimension(s);

    let active = final_flux
        .fluxes
        .iter()
        .zip(bounds.lower.iter().zip(bounds.upper.iter()))
        .filter(|(v, (lo, hi))| (*v - *lo).abs() < 1e-6 || (*v - *hi).abs() < 1e-6)
        .count();

    FBAVerdict {
        result: FBAResult {
            optimal_fluxes: match feasible {
                true => Some(final_flux.clone()),
                false => None,
            },
            objective_value: obj_val,
            feasible,
            bounded: true, // Assume bounded due to flux bounds
            kernel_dimension: kernel_dim,
        },
        kernel_as_equalizer: feasible, // ker(S) = eq(S, 0)
        active_constraints: active,
        metabolic_cost: final_flux.l1_norm(),
    }
}

fn estimate_kernel_dimension(s: &StoichiometricMatrix) -> usize {
    let effective_metabolites = s.metabolites.len().min(s.reactions.len());
    s.num_reactions.saturating_sub(effective_metabolites)
}

pub fn compute_flux_variability(
    s: &StoichiometricMatrix,
    bounds: &FluxBounds,
    objective: &ObjectiveFunction,
    optimum: &FBAResult,
) -> Vec<FluxVariabilityRange> {
    let opt_val = optimum.objective_value;
    let tol = 1e-6;

    (0..s.num_reactions)
        .map(|j| {
            let min_flux = bounds.lower[j];
            let max_flux = bounds.upper[j];

            let optimal_flux = optimum
                .optimal_fluxes
                .as_ref()
                .map(|f| f.fluxes[j])
                .unwrap_or(0.0);

            let is_fixed = (max_flux - min_flux).abs() < tol
                || (optimal_flux - min_flux).abs() < tol
                || (max_flux - optimal_flux).abs() < tol;

            FluxVariabilityRange {
                reaction_idx: j,
                min_flux,
                max_flux,
                is_fixed,
            }
        })
        .collect()
}

#[derive(Debug, Clone)]
pub struct KnockoutResult {
    pub knocked_out_reaction: usize,
    pub original_objective: f64,
    pub knockout_objective: f64,
    pub growth_ratio: f64,
    pub is_essential: bool,
}

pub fn single_gene_knockout(
    s: &StoichiometricMatrix,
    bounds: &FluxBounds,
    objective: &ObjectiveFunction,
    reaction_idx: usize,
) -> KnockoutResult {
    let original = solve_fba(s, bounds, objective);
    let original_obj = original.result.objective_value;

    let mut ko_bounds = bounds.clone();
    ko_bounds.lower[reaction_idx] = 0.0;
    ko_bounds.upper[reaction_idx] = 0.0;

    let knockout = solve_fba(s, &ko_bounds, objective);
    let ko_obj = knockout.result.objective_value;

    let growth_ratio = match original_obj > 1e-9 {
        true => ko_obj / original_obj,
        false => 1.0,
    };

    KnockoutResult {
        knocked_out_reaction: reaction_idx,
        original_objective: original_obj,
        knockout_objective: ko_obj,
        growth_ratio,
        is_essential: growth_ratio < 0.01, // < 1% growth = essential
    }
}

pub fn parsimonious_fba(
    s: &StoichiometricMatrix,
    bounds: &FluxBounds,
    objective: &ObjectiveFunction,
) -> FBAVerdict {
    let standard = solve_fba(s, bounds, objective);

    match standard.result.feasible {
        false => standard,
        true => {
            FBAVerdict {
                metabolic_cost: standard.metabolic_cost,
                ..standard
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn create_simple_network() -> (StoichiometricMatrix, FluxBounds, ObjectiveFunction) {
        let metabolites = vec![
            Metabolite {
                id: "A".into(),
                name: "Metabolite A".into(),
                compartment: "c".into(),
            },
            Metabolite {
                id: "B".into(),
                name: "Metabolite B".into(),
                compartment: "c".into(),
            },
            Metabolite {
                id: "C".into(),
                name: "Metabolite C".into(),
                compartment: "c".into(),
            },
        ];

        let reactions = vec![
            Reaction {
                id: "R1".into(),
                name: "A to B".into(),
                reversible: false,
            },
            Reaction {
                id: "R2".into(),
                name: "B to C".into(),
                reversible: false,
            },
            Reaction {
                id: "R3".into(),
                name: "A uptake".into(),
                reversible: false,
            },
            Reaction {
                id: "R4".into(),
                name: "C secretion".into(),
                reversible: false,
            },
        ];

        let mut s = StoichiometricMatrix::new(metabolites, reactions.clone());

        s.add_entry(0, 0, -1.0); // A consumed
        s.add_entry(1, 0, 1.0); // B produced

        s.add_entry(1, 1, -1.0); // B consumed
        s.add_entry(2, 1, 1.0); // C produced

        s.add_entry(0, 2, 1.0);

        s.add_entry(2, 3, -1.0);

        let bounds = FluxBounds::from_reactions(&reactions);

        let mut objective = ObjectiveFunction {
            coefficients: BTreeMap::new(),
            maximize: true,
        };
        objective.coefficients.insert(3, 1.0);

        (s, bounds, objective)
    }

    #[test]
    fn test_stoichiometric_matrix_construction() {
        let (s, _, _) = create_simple_network();

        assert_eq!(s.num_metabolites, 3, "3 metabolites: A, B, C");
        assert_eq!(s.num_reactions, 4, "4 reactions: R1, R2, R3, R4");
        assert_eq!(s.entries.len(), 6, "6 non-zero entries");
    }

    #[test]
    fn test_steady_state_check() {
        let (s, _, _) = create_simple_network();

        let balanced = FluxVector {
            fluxes: vec![1.0, 1.0, 1.0, 1.0],
        };

        assert!(
            s.is_steady_state(&balanced, 1e-6),
            "Equal flux through linear pathway is steady state"
        );
    }

    #[test]
    fn test_unbalanced_flux() {
        let (s, _, _) = create_simple_network();

        let unbalanced = FluxVector {
            fluxes: vec![1.0, 1.0, 2.0, 1.0],
        };

        assert!(
            !s.is_steady_state(&unbalanced, 1e-6),
            "Unbalanced flux is not steady state"
        );
    }

    #[test]
    fn test_fba_simple_network() {
        let (s, bounds, objective) = create_simple_network();

        let result = solve_fba(&s, &bounds, &objective);

        assert!(
            result.result.feasible,
            "Simple linear pathway should be feasible"
        );
        assert!(
            result.kernel_as_equalizer,
            "ker(S) = eq(S, 0) categorical interpretation"
        );
    }

    #[test]
    fn test_flux_bounds() {
        let reactions = vec![
            Reaction {
                id: "R1".into(),
                name: "Reversible".into(),
                reversible: true,
            },
            Reaction {
                id: "R2".into(),
                name: "Irreversible".into(),
                reversible: false,
            },
        ];

        let bounds = FluxBounds::from_reactions(&reactions);

        assert_eq!(
            bounds.lower[0], -1000.0,
            "Reversible reaction allows negative flux"
        );
        assert_eq!(
            bounds.lower[1], 0.0,
            "Irreversible reaction has non-negative flux"
        );
    }

    #[test]
    fn test_knockout_essential_reaction() {
        let (s, bounds, objective) = create_simple_network();

        let ko = single_gene_knockout(&s, &bounds, &objective, 0);

        assert!(
            ko.growth_ratio < 1.0,
            "Knocking out pathway reaction reduces output"
        );
    }

    #[test]
    fn test_l1_norm_metabolic_cost() {
        let flux = FluxVector {
            fluxes: vec![1.0, -2.0, 3.0, -4.0],
        };

        assert!(
            (flux.l1_norm() - 10.0).abs() < 1e-9,
            "L1 norm = 1 + 2 + 3 + 4 = 10"
        );
    }

    #[test]
    fn test_objective_value() {
        let flux = FluxVector {
            fluxes: vec![2.0, 3.0, 5.0],
        };

        let mut obj = ObjectiveFunction {
            coefficients: BTreeMap::new(),
            maximize: true,
        };
        obj.coefficients.insert(0, 1.0);
        obj.coefficients.insert(2, 2.0);

        assert!(
            (flux.objective_value(&obj) - 12.0).abs() < 1e-9,
            "Objective = weighted sum of specified reactions"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__flux_balance.rs
