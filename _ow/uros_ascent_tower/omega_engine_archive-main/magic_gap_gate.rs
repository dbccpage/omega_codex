//! --- yaml
//! title: magic_gap_gate
//! file_name: magic_gap_gate.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/magic_gap_gate.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Meta-14: The Ferryman (Charon) — C*-Algebras & Magic Gap
//!
//! Category: C*-algebras. Objects are operator algebras. Morphisms are
//! *-homomorphisms (preserve addition, multiplication, involution, norm).
//!
//! FSP at this altitude: "M_gap(rho) = 0 => Gaussian => QMC efficient.
//! M_gap > 0 => genuine fermionic correlations."
//!
//! Free functor (UP): Lifts a sheaf to the C*-algebra of observables on stalks.
//! Forgetful functor (DOWN): Takes the spectrum (Gelfand duality).
//! Monad T = R.L: The "quantization" monad. Classical -> operators -> classical shadow.

use super::topos_boundary::SignSheaf;
use super::{AscentLevel, FspView, FspClassification};
use crate::catkit::anomalon::OmegaVerdict;

// ============================================================================
// C*-algebra observables
// ============================================================================

/// Lefschetz thimble structure for the path integral.
///
/// Each nontrivial cohomology class in H^1 forces a non-removable phase
/// in the determinant, which manifests as interference between multiple
/// contributing thimbles in auxiliary field space.
#[derive(Clone, Debug)]
pub struct LefschetzThimbleStructure {
    /// Metric of phase interference between contributing thimbles.
    /// Derived from the Z2 flux class.
    pub phase_interference: f64,
    /// Dominant holonomy induced by the sign sectors.
    pub holonomy_marker: f64,
}

impl LefschetzThimbleStructure {
    /// Zero-flux, beta_1=0 => single thimble or trivial interference.
    pub fn trivial() -> Self {
        Self {
            phase_interference: 0.0,
            holonomy_marker: 0.0,
        }
    }

    /// Construct based on the cohomological classification.
    pub fn from_cohomology(betti_1: usize, fluxes: &[u8]) -> Self {
        if betti_1 == 0 {
            return Self::trivial();
        }

        // Nontrivial Z2 flux forces thimbles to pick up relative phases.
        // Even if beta_1 > 0 with zero flux, fluctuations can introduce 
        // interference as we complexify.
        let has_flux = fluxes.iter().any(|&f| f != 0);
        let interference = if has_flux {
            1.0 // Topological obstruction forces maximal interference
        } else {
            // Potential for interference remains due to the manifold holes
            (0.1 * betti_1 as f64).min(0.5)
        };

        Self {
            phase_interference: interference,
            holonomy_marker: if has_flux { std::f64::consts::PI } else { 0.0 },
        }
    }
}

/// Measurement of the "magic gap" — the distance from Gaussianity.
///
/// M_gap = 0 implies the state is Gaussian (efficiently simulable by QMC).
/// M_gap > 0 implies genuine non-Gaussian fermionic correlations.
#[derive(Clone, Debug)]
pub struct MagicGapMeasure {
    /// The magic gap value. Zero means Gaussian/tractable.
    pub m_gap: f64,
    /// Whether the state is Gaussian (sign-free, QMC-efficient).
    pub is_gaussian: bool,
    /// Entropy associated with the non-Gaussian component.
    pub entropy: f64,
}

impl MagicGapMeasure {
    /// A Gaussian state: zero magic gap, zero entropy.
    pub fn gaussian() -> Self {
        Self { m_gap: 0.0, is_gaussian: true, entropy: 0.0 }
    }

    /// A non-Gaussian state with measured gap and entropy.
    pub fn non_gaussian(gap: f64, entropy: f64) -> Self {
        Self { m_gap: gap, is_gaussian: false, entropy }
    }
}

/// The operator algebra state: combines sheaf data with magic gap measurement.
#[derive(Clone, Debug)]
pub struct OperatorState {
    /// The sign sheaf from Meta-13.
    pub sheaf: SignSheaf,
    /// The magic gap measurement.
    pub magic_gap: MagicGapMeasure,
    /// The Lefschetz thimble structure.
    pub thimbles: LefschetzThimbleStructure,
    /// The Omega verdict for this state.
    pub verdict: OmegaVerdict,
}

impl OperatorState {
    /// Classify the operator state.
    pub fn classify(&self) -> OmegaVerdict {
        if self.magic_gap.is_gaussian && self.sheaf.is_trivializable() && self.thimbles.phase_interference < 0.01 {
            OmegaVerdict::Diamond // Gaussian + trivial sign + no interference => tractable
        } else if self.sheaf.is_trivializable() {
            OmegaVerdict::Goo // Trivial sign but potentially non-Gaussian or background noise
        } else {
            OmegaVerdict::Coal // Non-trivial flux forces destructive thimble interference
        }
    }
}

// ============================================================================
// Gelfand spectrum (forgetful functor)
// ============================================================================

/// The Gelfand spectrum: for commutative C*-algebras, the spectrum is a
/// topological space. This is the "classical shadow" of the quantum state.
#[derive(Clone, Debug)]
pub struct GelfandSpectrum {
    /// Number of pure states (points in the spectrum).
    pub n_pure_states: usize,
    /// Is the algebra commutative? (Gelfand duality only applies if yes.)
    pub is_commutative: bool,
    /// The classical entropy (from the spectrum).
    pub classical_entropy: f64,
}

// ============================================================================
// AscentLevel implementation
// ============================================================================

/// Meta-14: C*-algebras & Magic Gap — the Ferryman (Charon).
pub struct Meta14;

impl AscentLevel for Meta14 {
    type Object = OperatorState;

    fn character() -> &'static str {
        "Charon"
    }

    fn level() -> u8 {
        14
    }

    fn fsp_description() -> &'static str {
        "M_gap(rho) = 0?"
    }
}

impl Meta14 {
    /// Lift from Meta-13 (sign sheaf) to Meta-14 (operator state).
    ///
    /// The lift assigns a magic gap measurement based on the topological
    /// structure of the sign sheaf. A trivializable sheaf gets M_gap ~ 0
    /// (the sign problem doesn't generate non-Gaussian correlations).
    /// A non-trivial sheaf gets M_gap > 0.
    pub fn lift(sheaf: &SignSheaf) -> OperatorState {
        let magic_gap = if sheaf.is_trivializable() {
            MagicGapMeasure::gaussian()
        } else {
            // Non-trivial sign structure => non-zero magic gap.
            // The gap scales with the Betti number (more cycles = more frustration).
            let gap = 0.1 * sheaf.betti_1 as f64;
            let entropy = (sheaf.betti_1 as f64).ln_1p();
            MagicGapMeasure::non_gaussian(gap, entropy)
        };

        // Classify sign sectors based on cohomology (β₁ used for classification, not thimble counting).
        // For simplicity at this layer, we assume a representative 'fluxes' vector.
        let thimbles = LefschetzThimbleStructure::from_cohomology(sheaf.betti_1, &vec![0; sheaf.betti_1]);

        let mut state = OperatorState {
            sheaf: sheaf.clone(),
            magic_gap,
            thimbles,
            verdict: OmegaVerdict::Goo, // Will be classified
        };
        state.verdict = state.classify();
        state
    }

    /// Forget: extract the Gelfand spectrum (classical shadow).
    pub fn forget(state: &OperatorState) -> GelfandSpectrum {
        GelfandSpectrum {
            n_pure_states: state.sheaf.local_sections.len(),
            is_commutative: state.magic_gap.is_gaussian,
            classical_entropy: state.magic_gap.entropy,
        }
    }

    /// FSP reduction: M_gap = 0?
    pub fn fsp_reduction(state: &OperatorState) -> FspView {
        let classification = if state.magic_gap.is_gaussian && state.sheaf.is_trivializable() {
            Some(FspClassification::SignFree)
        } else if state.sheaf.betti_1 > 0 {
            Some(FspClassification::Classified {
                betti_1: state.sheaf.betti_1,
                sign_sectors: 1u64 << state.sheaf.betti_1.min(63),
                stoquastic_sectors: 0,
            })
        } else {
            None
        };

        FspView {
            level: 14,
            character: "Charon",
            description: format!(
                "M_gap = {:.6}. interference = {:.4}. Holonomy = {:.4}. Verdict: {:?}.",
                state.magic_gap.m_gap,
                state.thimbles.phase_interference,
                state.thimbles.holonomy_marker,
                state.verdict,
            ),
            classification,
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::FspProblem;
    use crate::ascent::affine::AffineResource;
    use crate::ascent::cohomological::Meta12;
    use crate::ascent::topos_boundary::Meta13;

    fn make_operator_state(n_sites: usize, edges: Vec<(usize, usize)>) -> OperatorState {
        let problem = FspProblem {
            n_sites,
            adjacency: edges,
            edge_signs: None,
            lattice_name: "test".into(),
            symmetry: None,
        };
        let resource = AffineResource::new(problem);
        let complex = Meta12::lift(&resource);
        let sheaf = Meta13::lift(&complex, n_sites);
        Meta14::lift(&sheaf)
    }

    #[test]
    fn test_chain_gaussian() {
        let state = make_operator_state(4, vec![(0, 1), (1, 2), (2, 3)]);
        assert!(state.magic_gap.is_gaussian);
        assert_eq!(state.verdict, OmegaVerdict::Diamond);
    }

    #[test]
    fn test_ring_non_gaussian() {
        let state = make_operator_state(4, vec![(0, 1), (1, 2), (2, 3), (3, 0)]);
        // The 4-site ring correctly evaluates to beta_1 = 1 over GF(2)
        assert!(!state.magic_gap.is_gaussian);
        assert!(state.magic_gap.m_gap > 0.0);
        assert_eq!(state.verdict, OmegaVerdict::Coal);
    }

    #[test]
    fn test_gelfand_spectrum() {
        let state = make_operator_state(4, vec![(0, 1), (1, 2), (2, 3)]);
        let spectrum = Meta14::forget(&state);
        assert!(spectrum.is_commutative);
        assert_eq!(spectrum.n_pure_states, 4);
    }

    #[test]
    fn test_fsp_reduction_gaussian() {
        let state = make_operator_state(4, vec![(0, 1), (1, 2), (2, 3)]);
        let view = Meta14::fsp_reduction(&state);
        assert_eq!(view.classification, Some(FspClassification::SignFree));
    }

    #[test]
    fn test_magic_gap_scales_with_betti() {
        let s1 = make_operator_state(4, vec![(0, 1), (1, 2), (2, 3), (3, 0)]);
        // Two 4-rings
        let s2 = make_operator_state(8, vec![
            (0, 1), (1, 2), (2, 3), (3, 0),
            (4, 5), (5, 6), (6, 7), (7, 4),
        ]);
        assert!(s2.magic_gap.m_gap > s1.magic_gap.m_gap);
    }

    #[test]
    fn test_lefschetz_thimble_projection() {
        // Square lattice: beta_1 = 1
        let state = make_operator_state(4, vec![(0, 1), (1, 2), (2, 3), (3, 0)]);
        
        // beta_1 = 1 induces a baseline interference probability
        assert!(state.thimbles.phase_interference > 0.0);
        
        // Multi-ring case
        let state_complex = make_operator_state(8, vec![
            (0, 1), (1, 2), (2, 3), (3, 0),
            (4, 5), (5, 6), (6, 7), (7, 4),
            (0, 4), (1, 5) 
        ]);
        // Interference spread grows with topology even if average flux is 0
        assert!(state_complex.thimbles.phase_interference > state.thimbles.phase_interference);
    }
}
