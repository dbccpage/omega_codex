
pub mod fock_config;
pub mod pairing;

pub use fock_config::{FockConfig, FockConfig128, OccupiedModeIter};
pub use pairing::{PairingClass, PairingOracle, PairingStatus, ResidueConfig, SignedWeight};

use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

#[derive(Clone, Debug)]
pub struct QuotientChainGroup {
    residues: Vec<ResidueConfig>,
    degree: usize,
}

impl QuotientChainGroup {
    #[inline]
    pub fn dim(&self) -> usize {
        self.residues.len()
    }

    #[inline]
    pub fn degree(&self) -> usize {
        self.degree
    }

    #[inline]
    pub fn residues(&self) -> &[ResidueConfig] {
        &self.residues
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.residues.is_empty()
    }

    pub fn total_weight(&self) -> f64 {
        self.residues.iter().map(|r| r.weight.to_f64()).sum()
    }
}

pub struct QuotientChainComplex {
    groups: Vec<QuotientChainGroup>,
    n_modes: usize,
    oracles: Vec<PairingOracle>,
}

impl QuotientChainComplex {
    #[inline]
    pub fn n_modes(&self) -> usize {
        self.n_modes
    }

    #[inline]
    pub fn group(&self, k: usize) -> &QuotientChainGroup {
        &self.groups[k]
    }

    #[inline]
    pub fn oracle(&self, k: usize) -> &PairingOracle {
        &self.oracles[k]
    }

    pub fn total_residues(&self) -> usize {
        self.groups.iter().map(|g| g.dim()).sum()
    }

    pub fn total_paired(&self) -> usize {
        self.oracles.iter().map(|o| o.paired_count()).sum()
    }

    pub fn compression_ratio(&self) -> f64 {
        let total = 1u128 << self.n_modes; // 2^N (safe for N <= 127)
        1.0 - (self.total_residues() as f64 / total as f64)
    }

    pub fn graded_dimensions(&self) -> Vec<(usize, usize, usize)> {
        self.groups
            .iter()
            .zip(self.oracles.iter())
            .enumerate()
            .map(|(k, (g, o))| (k, g.dim(), o.paired_count()))
            .collect()
    }
}

#[derive(Clone, Copy, Debug)]
pub struct HoppingAmplitude {
    pub weight: SignedWeight,
    pub source_mode: u32,
    pub target: FockConfig,
}

#[derive(Clone, Copy, Debug)]
pub struct DifferentialTerm {
    pub target: FockConfig,
    pub coefficient: SignedWeight,
}

pub struct DifferentialImage {
    pub source: FockConfig,
    pub source_degree: usize,
    pub terms: Vec<DifferentialTerm>,
}

impl DifferentialImage {
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    #[inline]
    pub fn n_terms(&self) -> usize {
        self.terms.len()
    }
}

pub trait CancellationDifferential {
    fn apply_single(
        &self,
        source: &ResidueConfig,
        source_degree: usize,
        target_oracle: &PairingOracle,
    ) -> DifferentialImage;

    fn apply_group(
        &self,
        source_group: &QuotientChainGroup,
        target_oracle: &PairingOracle,
    ) -> QuotientChainGroup;

    fn verify_d_squared_zero(&self, complex: &QuotientChainComplex, k: usize) -> bool;
}

#[derive(Clone, Debug)]
pub struct CompressionReport {
    pub n_modes: usize,
    pub full_dimension: u128,
    pub per_degree: Vec<DegreeStats>,
    pub total_residues: usize,
    pub total_paired: usize,
    pub overall_compression: f64,
}

#[derive(Clone, Debug)]
pub struct DegreeStats {
    pub degree: usize,
    pub binomial: u128,
    pub n_residues: usize,
    pub n_paired: usize,
    pub compression: f64,
}

impl fmt::Display for CompressionReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "CancellationDifferential Compression Report")?;
        writeln!(
            f,
            "  N = {} modes, full Fock space = 2^{} = {}",
            self.n_modes, self.n_modes, self.full_dimension
        )?;
        writeln!(
            f,
            "  Total residues: {} / {} ({:.2}% compression)",
            self.total_residues,
            self.full_dimension,
            self.overall_compression * 100.0
        )?;
        writeln!(f)?;
        writeln!(
            f,
            "  {:>4} {:>12} {:>10} {:>10} {:>10}",
            "k", "C(N,k)", "residues", "paired", "compress"
        )?;
        writeln!(f, "  {}", "-".repeat(50))?;
        for d in &self.per_degree {
            writeln!(
                f,
                "  {:>4} {:>12} {:>10} {:>10} {:>9.2}%",
                d.degree,
                d.binomial,
                d.n_residues,
                d.n_paired,
                d.compression * 100.0
            )?;
        }
        Ok(())
    }
}

pub trait QuotientComplexBuilder {
    fn build(
        &self,
        n_modes: usize,
        beta: f64,
    ) -> Result<(QuotientChainComplex, CompressionReport), BuildError>;
}

#[derive(Clone, Debug)]
pub enum BuildError {
    TooManyModes {
        n_modes: usize,
        max_supported: usize,
    },
    InvalidWeight { config_bits: u64, weight: f64 },
    ChainComplexAxiomViolation { degree: usize, witness: FockConfig },
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BuildError::TooManyModes {
                n_modes,
                max_supported,
            } => {
                write!(
                    f,
                    "too many modes: N={} exceeds max={}",
                    n_modes, max_supported
                )
            }
            BuildError::InvalidWeight {
                config_bits,
                weight,
            } => {
                write!(
                    f,
                    "invalid Boltzmann weight {} for config {:#x}",
                    weight, config_bits
                )
            }
            BuildError::ChainComplexAxiomViolation { degree, witness } => {
                write!(f, "d^2 != 0 at degree {} for config {:?}", degree, witness)
            }
        }
    }
}

impl std::error::Error for BuildError {}

pub trait SectorProjectedDifferential: CancellationDifferential {
    fn apply_sector(
        &self,
        source_group: &QuotientChainGroup,
        target_oracle: &PairingOracle,
        sector: Parity,
    ) -> QuotientChainGroup;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::linear::SignAccumulator;

    #[test]
    fn fock_config_basic() {
        let c = FockConfig::new(0b101, 2);
        assert_eq!(c.popcount(), 2);
        assert!(c.is_occupied(0));
        assert!(!c.is_occupied(1));
        assert!(c.is_occupied(2));
    }

    #[test]
    fn fock_config_remove_mode() {
        let c = FockConfig::new(0b1011, 3);
        let (c2, sign) = c.remove_mode(1);
        assert_eq!(c2.bits(), 0b1001);
        assert_eq!(c2.popcount(), 2);
        assert_eq!(sign, Parity::Odd);
    }

    #[test]
    fn fock_config_remove_mode_zero_below() {
        let c = FockConfig::new(0b110, 2);
        let (c2, sign) = c.remove_mode(1);
        assert_eq!(c2.bits(), 0b100);
        assert_eq!(sign, Parity::Even);
    }

    #[test]
    fn fock_config_occupied_modes_iter() {
        let c = FockConfig::new(0b10110, 3);
        let modes: Vec<u32> = c.occupied_modes().collect();
        assert_eq!(modes, vec![1, 2, 4]);
    }

    #[test]
    #[should_panic(expected = "popcount")]
    fn fock_config_degree_mismatch_panics() {
        let _c = FockConfig::new(0b111, 2); // popcount=3 != 2
    }

    #[test]
    #[should_panic(expected = "not occupied")]
    fn fock_config_remove_unoccupied_panics() {
        let c = FockConfig::new(0b101, 2);
        let _ = c.remove_mode(1); // mode 1 is not occupied
    }

    #[test]
    fn signed_weight_decomposition() {
        let w = SignedWeight::new(Parity::Odd, 3.14);
        assert!((w.to_f64() - (-3.14)).abs() < 1e-15);
        assert!(!w.is_zero());

        let z = SignedWeight::ZERO;
        assert!(z.is_zero());
        assert!((z.to_f64()).abs() < 1e-15);
    }

    #[test]
    fn pairing_class_residue_has_weight() {
        let c = FockConfig::new(0b11, 2);
        let w = SignedWeight::new(Parity::Even, 1.0);
        let pc = PairingClass::residue(c, w, Parity::Even);
        assert!(pc.is_residue());
        assert!(!pc.is_paired());
        assert!(!pc.net_weight().is_zero());
    }

    #[test]
    fn pairing_class_paired_has_zero_weight() {
        let c = FockConfig::new(0b11, 2);
        let pc = PairingClass::paired(c, Parity::Even);
        assert!(pc.is_paired());
        assert!(!pc.is_residue());
        assert!(pc.net_weight().is_zero());
    }

    #[test]
    fn quotient_chain_group_empty_is_zero() {
        let g = QuotientChainGroup {
            residues: vec![],
            degree: 3,
        };
        assert!(g.is_zero());
        assert_eq!(g.dim(), 0);
    }
}
