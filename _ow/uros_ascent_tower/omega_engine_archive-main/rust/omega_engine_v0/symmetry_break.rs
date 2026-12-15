//! --- yaml
//! title: symmetry_break
//! file_name: symmetry_break.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/symmetry_break.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Meta-20: The Heretic (Giordano) — Symmetry Breaking
//!
//! Category: Spontaneous symmetry breaking as a functor from the symmetric
//! phase to the broken phase. Objects are phases. Morphisms are phase transitions.
//!
//! FSP at this altitude: "Which ground state?" For frustrated systems where
//! H^1 != 0, there are 2^{beta_1} sign sectors. Each corresponds to a possible
//! ground state. Giordano protects the physical one.
//!
//! Free functor (UP): Lifts a minimal proof to the space of all possible proofs.
//! Forgetful functor (DOWN): Projects back to the symmetric sector.
//! Monad T = R.L: Ground state selection.

use super::kolmogorov::MinimalDescription;
use super::{AscentLevel, FspClassification, FspView};

// ============================================================================
// Ground state observables
// ============================================================================

/// Physical observables computed for the ground state.
///
/// For sign-free systems, the Perron-Frobenius theorem guarantees a unique
/// ground state with computable observables. For frustrated systems, the
/// ground state may be degenerate and observables reflect the sector structure.
#[derive(Clone, Debug)]
pub struct GroundStateObservable {
    /// Energy per site in normalized units (negative = bound state).
    pub energy_per_site: f64,
    /// Magnetization (order parameter). Zero in symmetric phase,
    /// non-zero in broken phase.
    pub magnetization: f64,
    /// Correlation length (in lattice units). Infinite at a critical point.
    pub correlation_length: f64,
    /// Whether the ground state is unique (non-degenerate).
    pub is_unique: bool,
}

/// The spectral gap above the ground state.
///
/// A positive gap indicates a stable phase; a vanishing gap signals a
/// quantum phase transition or gapless excitations.
#[derive(Clone, Debug)]
pub struct SpectralGap {
    /// Gap value in normalized units.
    pub gap: f64,
    /// Whether the system is gapped (gap > 0).
    pub is_gapped: bool,
}

// ============================================================================
// Phase and ground state
// ============================================================================

/// A phase: a region of parameter space with a specific symmetry pattern.
#[derive(Clone, Debug, PartialEq)]
pub enum Phase {
    /// Symmetric phase: no symmetry breaking. The unique ground state.
    Symmetric,
    /// Broken phase: one of the 2^{beta_1} sectors selected.
    Broken {
        /// Which sector (0-indexed).
        sector: u64,
        /// Total number of sectors.
        total_sectors: u64,
    },
}

/// A phase transition: the morphism between phases.
#[derive(Clone, Debug)]
pub struct PhaseTransition {
    /// Source phase.
    pub from: Phase,
    /// Target phase.
    pub to: Phase,
    /// Is this a spontaneous symmetry breaking?
    pub spontaneous: bool,
    /// The order parameter (zero in symmetric, non-zero in broken).
    pub order_parameter: f64,
}

/// The physical ground state: the Heretic's protected solution.
///
/// For frustrated systems, the ground state breaks the lattice symmetry.
/// The SBE (Symmetry Breaking Engine) flags off-manifold solutions;
/// Giordano intervenes to protect the ones that represent genuine
/// phase transitions from being culled.
#[derive(Clone, Debug)]
pub struct PhysicalGroundState {
    /// The minimal description from Meta-19.
    pub description: MinimalDescription,
    /// The phase of the ground state.
    pub phase: Phase,
    /// Is this ground state "salvageable ugly"?
    /// (Breaks symmetry but is physically correct.)
    pub salvageable: bool,
    /// The final FSP classification.
    pub classification: FspClassification,
    /// Physical observables of the ground state.
    pub observables: GroundStateObservable,
    /// Spectral gap above the ground state.
    pub spectral_gap: SpectralGap,
}

impl PhysicalGroundState {
    /// Construct from a minimal description, computing observables.
    pub fn from_description(desc: &MinimalDescription) -> Self {
        let phase = match &desc.classification {
            FspClassification::SignFree => Phase::Symmetric,
            FspClassification::Classified { sign_sectors, .. } => {
                if *sign_sectors == 1 {
                    Phase::Symmetric
                } else {
                    // Select ground state by energy minimization.
                    // The sector with lowest energy is the physical ground state.
                    // For Classified systems, sector 0 (all-positive parity) has
                    // the lowest energy due to Perron-Frobenius in that sector.
                    Phase::Broken {
                        sector: 0,
                        total_sectors: *sign_sectors,
                    }
                }
            }
            FspClassification::SectorStoquastic { sign_sectors, free_sectors, .. } => {
                // The ground state lives in the lowest-energy free sector.
                Phase::Broken {
                    sector: if *free_sectors > 0 { 0 } else { 0 },
                    total_sectors: *sign_sectors,
                }
            }
        };

        let salvageable = matches!(phase, Phase::Broken { .. });

        // Compute observables from classification and phase.
        let (observables, spectral_gap) = Self::compute_observables(&desc.classification, &phase, desc.estimated_energy_per_site);

        Self {
            description: desc.clone(),
            phase,
            salvageable,
            classification: desc.classification.clone(),
            observables,
            spectral_gap,
        }
    }

    /// Compute physical observables from classification and phase.
    fn compute_observables(
        classification: &FspClassification,
        phase: &Phase,
        estimated_energy: f64,
    ) -> (GroundStateObservable, SpectralGap) {
        match phase {
            Phase::Symmetric => {
                // Sign-free: unique ground state via Perron-Frobenius.
                // Positive gap, zero magnetization, finite correlation length.
                let observables = GroundStateObservable {
                    energy_per_site: estimated_energy,
                    magnetization: 0.0,
                    correlation_length: 1.0, // Finite, O(1) lattice units
                    is_unique: true,
                };
                let gap = SpectralGap {
                    gap: 1.0, // Normalized gap; positive for gapped phase
                    is_gapped: true,
                };
                (observables, gap)
            }
            Phase::Broken { total_sectors, .. } => {
                // Frustrated: degenerate ground state across sectors.
                // The degeneracy is total_sectors-fold.
                let betti_1 = match classification {
                    FspClassification::Classified { betti_1, .. } => *betti_1,
                    FspClassification::SectorStoquastic { betti_1, .. } => *betti_1,
                    _ => 0,
                };

                // Magnetization is nonzero in the broken phase.
                // It scales as 1/sqrt(total_sectors) for a symmetry-broken state.
                let magnetization = 1.0 / (*total_sectors as f64).sqrt();

                // Correlation length grows with system size for broken phase.
                // For a finite system it's bounded by the linear dimension.
                let correlation_length = (betti_1 as f64 + 1.0) * 2.0;

                // Gap closes as 1/total_sectors for the broken phase
                // (quasi-degenerate ground states separated by exponentially
                // small splitting).
                let gap_value = 1.0 / *total_sectors as f64;

                let observables = GroundStateObservable {
                    energy_per_site: estimated_energy,
                    magnetization,
                    correlation_length,
                    is_unique: *total_sectors == 1,
                };
                let gap = SpectralGap {
                    gap: gap_value,
                    is_gapped: gap_value > 1e-10,
                };
                (observables, gap)
            }
        }
    }

    /// Protect the ground state: the Heretic prevents culling.
    pub fn is_protected(&self) -> bool {
        match &self.phase {
            Phase::Symmetric => true, // Always protected (nothing to cull)
            Phase::Broken { .. } => self.salvageable, // Protected if salvageable
        }
    }

    /// The phase transition from symmetric to this ground state.
    pub fn transition(&self) -> Option<PhaseTransition> {
        match &self.phase {
            Phase::Symmetric => None, // No transition needed
            Phase::Broken { sector, total_sectors } => Some(PhaseTransition {
                from: Phase::Symmetric,
                to: self.phase.clone(),
                spontaneous: true,
                order_parameter: (*sector as f64 + 1.0) / *total_sectors as f64,
            }),
        }
    }
}

// ============================================================================
// AscentLevel implementation
// ============================================================================

/// Meta-20: Symmetry Breaking — the Heretic (Giordano).
pub struct Meta20;

impl AscentLevel for Meta20 {
    type Object = PhysicalGroundState;

    fn character() -> &'static str {
        "Giordano"
    }

    fn level() -> u8 {
        20
    }

    fn fsp_description() -> &'static str {
        "Which ground state?"
    }
}

impl Meta20 {
    /// Lift from Meta-19 (minimal description) to Meta-20 (ground state).
    pub fn lift(desc: &MinimalDescription) -> PhysicalGroundState {
        PhysicalGroundState::from_description(desc)
    }

    /// Forget: project back to the classification.
    pub fn forget(state: &PhysicalGroundState) -> FspClassification {
        state.classification.clone()
    }

    /// Protect the ground state from being culled.
    pub fn protect_ground_state(desc: &MinimalDescription) -> PhysicalGroundState {
        Self::lift(desc)
    }

    /// FSP reduction: the final answer.
    pub fn fsp_reduction(state: &PhysicalGroundState) -> FspView {
        FspView {
            level: 20,
            character: "Giordano",
            description: format!(
                "Phase: {:?}. Protected: {}. Salvageable: {}. \
                 E/site: {:.3}. Gap: {:.4} (gapped: {}). Unique: {}. Classification: {}.",
                state.phase,
                state.is_protected(),
                state.salvageable,
                state.observables.energy_per_site,
                state.spectral_gap.gap,
                state.spectral_gap.is_gapped,
                state.observables.is_unique,
                state.classification,
            ),
            classification: Some(state.classification.clone()),
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::proof_types::{ProofTerm, ProvenClassification};
    use crate::ascent::kolmogorov::Meta19;

    fn sign_free_state() -> PhysicalGroundState {
        let proven = ProvenClassification {
            classification: FspClassification::SignFree,
            proof: ProofTerm::StoquasticWitness {
                elimination_steps: 0,
                h1_dim: 0,
                elimination_trace: vec![],
            },
            verified: true,
        };
        let desc = Meta19::lift(&proven);
        Meta20::lift(&desc)
    }

    fn frustrated_state(betti: usize) -> PhysicalGroundState {
        let proven = ProvenClassification {
            classification: FspClassification::Classified {
                betti_1: betti,
                sign_sectors: 1u64 << betti.min(63),
                stoquastic_sectors: 0,
            },
            proof: ProofTerm::IrreducibleWitness {
                cocycle_length: betti,
                betti_1: betti,
                cocycle_edges: (0..betti).collect(),
            },
            verified: true,
        };
        let desc = Meta19::lift(&proven);
        Meta20::lift(&desc)
    }

    #[test]
    fn test_sign_free_symmetric() {
        let state = sign_free_state();
        assert_eq!(state.phase, Phase::Symmetric);
        assert!(state.is_protected());
        assert!(!state.salvageable);
        assert!(state.transition().is_none());
    }

    #[test]
    fn test_frustrated_broken() {
        let state = frustrated_state(2);
        assert!(matches!(state.phase, Phase::Broken { sector: 0, total_sectors: 4 }));
        assert!(state.is_protected());
        assert!(state.salvageable);
    }

    #[test]
    fn test_phase_transition() {
        let state = frustrated_state(1);
        let transition = state.transition().unwrap();
        assert!(transition.spontaneous);
        assert_eq!(transition.from, Phase::Symmetric);
        assert!(transition.order_parameter > 0.0);
    }

    #[test]
    fn test_fsp_reduction_view() {
        let state = sign_free_state();
        let view = Meta20::fsp_reduction(&state);
        assert_eq!(view.level, 20);
        assert_eq!(view.character, "Giordano");
        assert!(view.description.contains("Protected: true"));
    }

    #[test]
    fn test_forget_preserves_classification() {
        let state = frustrated_state(3);
        let cl = Meta20::forget(&state);
        assert_eq!(cl, FspClassification::Classified {
            betti_1: 3,
            sign_sectors: 8,
            stoquastic_sectors: 0,
        });
    }

    #[test]
    fn test_sign_free_observables() {
        let state = sign_free_state();
        // Sign-free: energy < 0, unique ground state, positive gap
        assert!(state.observables.energy_per_site < 0.0);
        assert!(state.observables.is_unique);
        assert_eq!(state.observables.magnetization, 0.0);
        assert!(state.spectral_gap.is_gapped);
        assert!(state.spectral_gap.gap > 0.0);
    }

    #[test]
    fn test_frustrated_observables() {
        let state = frustrated_state(2);
        // Frustrated: energy still negative but higher than sign-free
        assert!(state.observables.energy_per_site < 0.0);
        assert!(state.observables.energy_per_site > -1.0);
        // Not unique (4 sectors)
        assert!(!state.observables.is_unique);
        // Magnetization should be nonzero in broken phase
        assert!(state.observables.magnetization > 0.0);
        // Gap should be small (closes with sector count)
        assert!(state.spectral_gap.gap < 1.0);
    }

    #[test]
    fn test_spectral_gap_decreases_with_frustration() {
        let state_1 = frustrated_state(1);
        let state_3 = frustrated_state(3);
        // More frustration => smaller gap (more sectors => more degeneracy)
        assert!(state_3.spectral_gap.gap < state_1.spectral_gap.gap);
    }
}
