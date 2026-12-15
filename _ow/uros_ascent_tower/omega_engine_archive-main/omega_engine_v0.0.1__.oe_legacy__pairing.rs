
use std::collections::HashMap;
use std::fmt;

use super::fock_config::FockConfig;
use crate::ascent::lambdas::l097::linear::{Parity, SignAccumulator};

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SignedWeight {
    pub sign: Parity,
    pub magnitude: f64,
}

impl SignedWeight {
    #[inline]
    pub fn new(sign: Parity, magnitude: f64) -> Self {
        debug_assert!(
            magnitude >= 0.0,
            "SignedWeight: magnitude must be non-negative, got {}",
            magnitude
        );
        Self { sign, magnitude }
    }

    pub const ZERO: Self = Self {
        sign: Parity::Even,
        magnitude: 0.0,
    };

    #[inline]
    pub fn to_f64(self) -> f64 {
        self.sign.sign() as f64 * self.magnitude
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.magnitude.abs() < 1e-15
    }
}

impl fmt::Display for SignedWeight {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sign_char = match self.sign {
            Parity::Even => '+',
            Parity::Odd => '-',
        };
        write!(f, "{}{:.6e}", sign_char, self.magnitude)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairingStatus {
    Residue,
    Paired,
}

#[derive(Clone, Copy, Debug)]
pub struct PairingClass {
    representative: FockConfig,
    class_size: u8,
    net_weight: SignedWeight,
    sector: Parity,
    status: PairingStatus,
}

impl PairingClass {
    pub fn residue(representative: FockConfig, weight: SignedWeight, sector: Parity) -> Self {
        Self {
            representative,
            class_size: 1,
            net_weight: weight,
            sector,
            status: PairingStatus::Residue,
        }
    }

    pub fn paired(representative: FockConfig, sector: Parity) -> Self {
        Self {
            representative,
            class_size: 2,
            net_weight: SignedWeight::ZERO,
            sector,
            status: PairingStatus::Paired,
        }
    }

    #[inline]
    pub fn is_residue(&self) -> bool {
        self.status == PairingStatus::Residue
    }

    #[inline]
    pub fn is_paired(&self) -> bool {
        self.status == PairingStatus::Paired
    }

    pub fn representative(&self) -> FockConfig {
        self.representative
    }

    pub fn class_size(&self) -> u8 {
        self.class_size
    }

    pub fn net_weight(&self) -> SignedWeight {
        self.net_weight
    }

    pub fn sector(&self) -> Parity {
        self.sector
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ResidueConfig {
    pub config: FockConfig,
    pub weight: SignedWeight,
    pub cocycle_sign: SignAccumulator,
}

impl ResidueConfig {
    pub fn new(config: FockConfig, weight: SignedWeight, cocycle_sign: SignAccumulator) -> Self {
        debug_assert!(
            !weight.is_zero(),
            "ResidueConfig: weight must be non-zero for a residue"
        );
        Self {
            config,
            weight,
            cocycle_sign,
        }
    }
}

pub struct PairingOracle {
    degree: usize,
    status: HashMap<u64, PairingStatus>,
    n_residues: usize,
    n_paired: usize,
}

impl PairingOracle {
    #[inline]
    pub fn query(&self, config: FockConfig) -> Option<PairingStatus> {
        self.status.get(&config.bits()).copied()
    }

    #[inline]
    pub fn is_residue(&self, config: FockConfig) -> bool {
        matches!(self.query(config), Some(PairingStatus::Residue))
    }

    #[inline]
    pub fn residue_count(&self) -> usize {
        self.n_residues
    }

    #[inline]
    pub fn paired_count(&self) -> usize {
        self.n_paired
    }

    #[inline]
    pub fn degree(&self) -> usize {
        self.degree
    }

    pub fn compression_ratio(&self) -> f64 {
        let total = self.n_residues + self.n_paired;
        if total == 0 {
            return 0.0;
        }
        1.0 - (self.n_residues as f64 / total as f64)
    }
}
