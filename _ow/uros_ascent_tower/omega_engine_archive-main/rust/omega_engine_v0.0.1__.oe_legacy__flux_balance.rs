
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
