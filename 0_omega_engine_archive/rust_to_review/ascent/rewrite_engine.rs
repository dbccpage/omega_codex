//! --- yaml
//! title: rewrite_engine
//! file_name: rewrite_engine.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/rewrite_engine.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Meta-17: The Ouroboros (Demiurge) — Classification-Preserving Rewrite Engine
//!
//! Category: Endofunctors on Cat (the category of all previous levels).
//! Objects are functors F: Cat -> Cat. Morphisms are natural transformations.
//!
//! FSP at this altitude: "Rewrite the sieve so it doesn't decohere."
//! The Demiurge doesn't solve the FSP — it modifies the solver.
//!
//! Free functor (UP): Lifts a cobordism functor to an endofunctor.
//! Forgetful functor (DOWN): Unfolds one step of the recursion (anamorphism).
//! Monad T = R.L: The free monad on an endofunctor.
//!
//! Note: This module was formerly named "autopoietic" but was renamed to
//! "rewrite_engine" to avoid LLM confusion with fantasy/oracle associations.
//! The system implements classification-preserving self-modification, not
//! true autopoiesis (self-observation + self-production + operational closure).

use super::conformal::ConformalStructure;
use super::{AscentLevel, FspClassification, FspView};

// ============================================================================
// Hamiltonian sector map
// ============================================================================

/// Per-sector Hamiltonian properties.
///
/// For each of the 2^{beta_1} sign sectors, records whether the effective
/// Hamiltonian restricted to that sector has all non-positive off-diagonal
/// elements (stoquastic in that sector).
#[derive(Clone, Debug)]
pub struct SectorHamiltonian {
    /// Index of this sector (0-based).
    pub sector_index: u64,
    /// Whether the Hamiltonian is stoquastic (sign-free) in this sector.
    pub is_stoquastic_in_sector: bool,
    /// Sign parity of this sector: +1 or -1.
    pub sign_parity: i8,
}

/// Maps the classified topology back to the physical Hamiltonian space.
///
/// For a system with beta_1 independent Z_2 cocycles, there are 2^{beta_1}
/// sign sectors. This map records the stoquasticity status of each sector.
#[derive(Clone, Debug)]
pub struct HamiltonianMap {
    /// Per-sector Hamiltonian data.
    pub sector_hamiltonians: Vec<SectorHamiltonian>,
    /// Total number of sign sectors (= 2^{beta_1}).
    pub total_sectors: u64,
}

impl HamiltonianMap {
    /// Compute from cobordism data.
    ///
    /// For sign-free systems (beta_1 = 0): one sector, stoquastic.
    /// For frustrated systems: 2^{beta_1} sectors. Sector 0 (all +1 parities)
    /// is always stoquastic; odd-parity sectors are not.
    pub fn from_cobordism(classification: &FspClassification) -> Self {
        match classification {
            FspClassification::SignFree => Self {
                sector_hamiltonians: vec![SectorHamiltonian {
                    sector_index: 0,
                    is_stoquastic_in_sector: true,
                    sign_parity: 1,
                }],
                total_sectors: 1,
            },
            FspClassification::Classified { betti_1, sign_sectors, stoquastic_sectors } => {
                let total = *sign_sectors;
                let stoq_count = *stoquastic_sectors;
                let sectors = (0..total)
                    .map(|i| SectorHamiltonian {
                        sector_index: i,
                        // Sector is stoquastic if it's within the stoquastic count,
                        // or if beta_1 = 0 (trivially sign-free).
                        is_stoquastic_in_sector: if *betti_1 == 0 {
                            true
                        } else {
                            i < stoq_count
                        },
                        sign_parity: if i % 2 == 0 { 1 } else { -1 },
                    })
                    .collect();
                Self {
                    sector_hamiltonians: sectors,
                    total_sectors: total,
                }
            }
            FspClassification::SectorStoquastic { sign_sectors, free_sectors, .. } => {
                let total = *sign_sectors;
                let free = *free_sectors;
                let sectors = (0..total)
                    .map(|i| SectorHamiltonian {
                        sector_index: i,
                        is_stoquastic_in_sector: i < free,
                        sign_parity: if i % 2 == 0 { 1 } else { -1 },
                    })
                    .collect();
                Self {
                    sector_hamiltonians: sectors,
                    total_sectors: total,
                }
            }
        }
    }

    /// Number of stoquastic sectors.
    pub fn stoquastic_count(&self) -> u64 {
        self.sector_hamiltonians
            .iter()
            .filter(|s| s.is_stoquastic_in_sector)
            .count() as u64
    }
}

// ============================================================================
// Endofunctor on the tower
// ============================================================================

/// A rewrite rule: transforms one level of the tower.
///
/// The Demiurge takes failure traces from the ascent and produces
/// rewrite rules that modify the morphisms that generated them.
#[derive(Clone, Debug)]
pub struct RewriteRule {
    /// Name of the rule.
    pub name: String,
    /// Which level this rule targets.
    pub target_level: u8,
    /// Description of the rewrite.
    pub description: String,
    /// Whether the rewrite preserves the FSP classification.
    pub preserves_classification: bool,
}

/// An endofunctor on the tower: a collection of rewrite rules that
/// transform the ascent pipeline.
#[derive(Clone, Debug)]
pub struct TowerEndofunctor {
    /// The rewrite rules.
    pub rules: Vec<RewriteRule>,
    /// Generation counter: how many times the Demiurge has rewritten.
    pub generation: u32,
    /// The classification carried through.
    pub classification: FspClassification,
    /// Conformal data from below.
    pub conformal: ConformalStructure,
    /// Hamiltonian sector map: sign-consistent assignment of stoquasticity
    /// per sector derived from the cobordism topology.
    pub hamiltonian_map: HamiltonianMap,
}

impl TowerEndofunctor {
    /// Create from a conformal structure, computing the Hamiltonian map
    /// from the classification.
    pub fn from_conformal(conf: &ConformalStructure, classification: FspClassification) -> Self {
        let hamiltonian_map = HamiltonianMap::from_cobordism(&classification);
        Self {
            rules: Vec::new(),
            generation: 0,
            classification,
            conformal: conf.clone(),
            hamiltonian_map,
        }
    }

    /// Apply a rewrite rule (one step of self-modification).
    ///
    /// Only classification-preserving rewrites are accepted. The immune system
    /// rejects any rewrite that would change betti_1 (and hence the sign
    /// sector structure).
    pub fn apply_rewrite(&mut self, rule: RewriteRule) {
        if rule.preserves_classification {
            self.rules.push(rule);
            self.generation += 1;
        }
        // Non-preserving rewrites are rejected (the immune system).
    }

    /// Apply all classification-preserving rewrites from a set.
    /// Returns the number of rewrites actually applied.
    pub fn apply_preserving_rewrites(&mut self, rewrites: Vec<RewriteRule>) -> usize {
        let mut applied = 0;
        for rule in rewrites {
            if rule.preserves_classification {
                self.rules.push(rule);
                self.generation += 1;
                applied += 1;
            }
        }
        applied
    }

    /// Unfold one step: extract the current state without rewrites.
    pub fn unfold(&self) -> &ConformalStructure {
        &self.conformal
    }

    /// Number of applied rewrites.
    pub fn rewrite_count(&self) -> usize {
        self.rules.len()
    }

    /// Autopoietic closure $\Omega(\Omega) \to \Delta\Omega$
    /// Parameterizes the new possible rewrite space based on the engine's 
    /// own internal observation of its FSP topology.
    pub fn compute_autopoietic_perturbation(&self) -> Vec<RewriteRule> {
        let mut perturbations = Vec::new();
        match &self.classification {
            FspClassification::SignFree => {
                perturbations.push(RewriteRule {
                    name: "autopoietic_collapse".into(),
                    target_level: 16,
                    description: "System strictly stoquastic. Collapse overhead routines.".into(),
                    preserves_classification: true,
                });
            }
            FspClassification::Classified { betti_1, sign_sectors, stoquastic_sectors } => {
                if *betti_1 > 0 && stoquastic_sectors < sign_sectors {
                    perturbations.push(RewriteRule {
                        name: format!("autopoietic_betti_{}_sieve", betti_1),
                        target_level: 14,
                        description: format!("Targeted Lefschetz deformation for Betti number {} to increase stoquastic sector count.", betti_1),
                        preserves_classification: true,
                    });
                }
            }
            FspClassification::SectorStoquastic { free_sectors, sign_sectors, .. } => {
                 perturbations.push(RewriteRule {
                    name: "autopoietic_gauge_fixing".into(),
                    target_level: 15,
                    description: format!("Gauge fixing constraints restricted purely to the {} locally free sectors out of {}.", free_sectors, sign_sectors),
                    preserves_classification: true,
                });
            }
        }
        perturbations
    }

    /// Recursively execute the contraction mapping by calculating the autopoietic constraints
    /// and immediately mutating the underlying rewrite space.
    pub fn autopoietic_step(&mut self) -> usize {
        let delta_omega = self.compute_autopoietic_perturbation();
        self.apply_preserving_rewrites(delta_omega)
    }
}

/// Standard rewrite rules for the FSP sieve.
pub fn standard_rewrites() -> Vec<RewriteRule> {
    vec![
        RewriteRule {
            name: "marshall_sign_transform".into(),
            target_level: 12,
            description: "Apply Marshall sign transform to bipartite subgraphs".into(),
            preserves_classification: true,
        },
        RewriteRule {
            name: "sector_decomposition".into(),
            target_level: 14,
            description: "Decompose into parity sectors for sector-stoquastic analysis".into(),
            preserves_classification: true,
        },
        RewriteRule {
            name: "frustrated_plaquette_removal".into(),
            target_level: 12,
            description: "Remove frustrated plaquettes that cannot be sign-cured".into(),
            preserves_classification: false, // This changes the topology!
        },
    ]
}

// ============================================================================
// AscentLevel implementation
// ============================================================================

/// Meta-17: Autopoietic Endofunctors — the Demiurge.
pub struct Meta17;

impl AscentLevel for Meta17 {
    type Object = TowerEndofunctor;

    fn character() -> &'static str {
        "Demiurge"
    }

    fn level() -> u8 {
        17
    }

    fn fsp_description() -> &'static str {
        "Rewrite the sieve to not decohere"
    }
}

impl Meta17 {
    /// Lift from Meta-16 to Meta-17: wrap in an endofunctor and apply
    /// all classification-preserving standard rewrites. Then apply autopoietic closure.
    pub fn lift(conf: &ConformalStructure, classification: FspClassification) -> TowerEndofunctor {
        let mut endo = TowerEndofunctor::from_conformal(conf, classification);
        endo.apply_preserving_rewrites(standard_rewrites());
        // Execute autopoietic contraction mapping \Omega(\Omega) \to \Delta\Omega
        endo.autopoietic_step();
        endo
    }

    /// Forget: unfold one step, extracting the conformal structure.
    pub fn forget(endo: &TowerEndofunctor) -> &ConformalStructure {
        endo.unfold()
    }

    /// FSP reduction.
    pub fn fsp_reduction(endo: &TowerEndofunctor) -> FspView {
        FspView {
            level: 17,
            character: "Demiurge",
            description: format!(
                "Generation {}. {} rewrites applied. Classification preserved: {}. \
                 Hamiltonian map: {}/{} sectors stoquastic.",
                endo.generation,
                endo.rewrite_count(),
                endo.rules.iter().all(|r| r.preserves_classification),
                endo.hamiltonian_map.stoquastic_count(),
                endo.hamiltonian_map.total_sectors,
            ),
            classification: Some(endo.classification.clone()),
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::hott::{HomSpace, LatticeComplex};
    use crate::ascent::conformal::Meta16;

    fn make_endofunctor(betti_1: usize) -> TowerEndofunctor {
        let complex = LatticeComplex::new(4, vec![], betti_1);
        let hom = HomSpace::compute(&complex);
        let conf = Meta16::lift(&hom);
        Meta17::lift(&conf, hom.classification)
    }

    #[test]
    fn test_initial_endofunctor_applies_standard_rewrites() {
        let endo = make_endofunctor(0);
        // lift() now applies standard_rewrites(); 2 of 3 are preserving.
        // It ALSO applies autopoietic closure: 1 extra rule added. Total: 3
        assert_eq!(endo.generation, 3);
        assert_eq!(endo.rewrite_count(), 3);
        // Hamiltonian map should have 1 sector for sign-free.
        assert_eq!(endo.hamiltonian_map.total_sectors, 1);
        assert_eq!(endo.hamiltonian_map.stoquastic_count(), 1);
    }

    #[test]
    fn test_apply_preserving_rewrite() {
        let mut endo = make_endofunctor(1);
        let initial_gen = endo.generation;
        let initial_count = endo.rewrite_count();
        let rule = RewriteRule {
            name: "test".into(),
            target_level: 12,
            description: "test rewrite".into(),
            preserves_classification: true,
        };
        endo.apply_rewrite(rule);
        assert_eq!(endo.generation, initial_gen + 1);
        assert_eq!(endo.rewrite_count(), initial_count + 1);
    }

    #[test]
    fn test_reject_non_preserving_rewrite() {
        let mut endo = make_endofunctor(1);
        let initial_gen = endo.generation;
        let initial_count = endo.rewrite_count();
        let rule = RewriteRule {
            name: "bad_rewrite".into(),
            target_level: 12,
            description: "changes topology".into(),
            preserves_classification: false,
        };
        endo.apply_rewrite(rule);
        assert_eq!(endo.generation, initial_gen); // Not applied
        assert_eq!(endo.rewrite_count(), initial_count);
    }

    #[test]
    fn test_standard_rewrites() {
        let rewrites = standard_rewrites();
        assert_eq!(rewrites.len(), 3);
        // At least one should be non-preserving
        assert!(rewrites.iter().any(|r| !r.preserves_classification));
    }

    #[test]
    fn test_unfold_returns_conformal() {
        let endo = make_endofunctor(2);
        let conf = Meta17::forget(&endo);
        assert!(conf.is_sign_positive());
    }

    #[test]
    fn test_hamiltonian_map_frustrated() {
        let endo = make_endofunctor(2);
        // beta_1 = 2 => 4 sectors
        assert_eq!(endo.hamiltonian_map.total_sectors, 4);
        // All sectors should have sign parity assigned
        for s in &endo.hamiltonian_map.sector_hamiltonians {
            assert!(s.sign_parity == 1 || s.sign_parity == -1);
        }
    }

    #[test]
    fn test_hamiltonian_map_sign_free() {
        let endo = make_endofunctor(0);
        assert_eq!(endo.hamiltonian_map.total_sectors, 1);
        assert!(endo.hamiltonian_map.sector_hamiltonians[0].is_stoquastic_in_sector);
    }
}
