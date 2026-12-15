// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__cancellation_differential__pairing.rs bytes=10330 sha256=d55445bf34f5f9cfe1c50f8287296a18e449ac2310d902773073d7339a3f43de
//! Pairing Classes for Z2 Cancellation
//!
//! This module provides types for tracking the Z2 cancellation pairing
//! that compresses the fermionic Fock space. Configurations are grouped
//! into equivalence classes based on their Boltzmann weights and signs.

use std::collections::HashMap;
use std::fmt;

use super::fock_config::FockConfig;
use crate::ascent::lambdas::l097::linear::{Parity, SignAccumulator};

/// Boltzmann weight decomposed into sign (Z2-exact) and magnitude (f64).
///
/// For a configuration c with weight w(c) = (-1)^{sigma(c)} |w(c)|:
///   - `sign` tracks sigma(c) as a Z2 element (no floating-point sign loss)
///   - `magnitude` tracks |w(c)| >= 0
///
/// # Why not f64?
///
/// Storing the full weight as a single f64 conflates the sign (which is
/// algebraically exact under Z2) with the magnitude (which is subject to
/// floating-point error). When computing the partition function
/// Z = Sum (-1)^{sigma(c)} |w(c)|, near-cancellations between terms of
/// opposite sign amplify any error in the sign bit. By separating them,
/// the sign is never corrupted by arithmetic on the magnitude.
///
/// The net weight of a pairing class is:
///   - `magnitude` if both configurations have the same sign (residue),
///   - `0.0` if they have opposite signs (paired, cancelled).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SignedWeight {
    /// Z2 sign factor: Even = +1, Odd = -1.
    pub sign: Parity,
    /// Non-negative magnitude |w(c)|.
    pub magnitude: f64,
}

impl SignedWeight {
    /// Construct a signed weight.
    ///
    /// # Panics
    ///
    /// Panics if `magnitude < 0.0`.
    #[inline]
    pub fn new(sign: Parity, magnitude: f64) -> Self {
        debug_assert!(
            magnitude >= 0.0,
            "SignedWeight: magnitude must be non-negative, got {}",
            magnitude
        );
        Self { sign, magnitude }
    }

    /// The zero weight (sign is conventionally Even, magnitude is 0).
    pub const ZERO: Self = Self {
        sign: Parity::Even,
        magnitude: 0.0,
    };

    /// Recover the signed f64 value: (-1)^sign * magnitude.
    #[inline]
    pub fn to_f64(self) -> f64 {
        self.sign.sign() as f64 * self.magnitude
    }

    /// Is this weight effectively zero?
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

/// The possible states of a configuration under Z2 cancellation pairing.
///
/// Configurations are grouped into equivalence classes. Two configurations
/// c, c' are paired iff:
///   1. They have equal absolute Boltzmann weight: |w(c)| = |w(c')|
///   2. They have opposite Z2 cocycle signs: sigma(c) != sigma(c')
///
/// A paired class contributes zero to the partition function (exact
/// cancellation). A residue class has no partner and contributes its
/// full weight.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairingStatus {
    /// Unpaired: this configuration is a residue (survives cancellation).
    /// Contributes w(c) to the partition function.
    Residue,
    /// Paired with another configuration: net contribution is zero.
    /// The partner's bitmask is stored for audit/trace purposes.
    Paired,
}

/// An equivalence class under the Z2 cancellation pairing.
///
/// # Type-Level Guarantee
///
/// The `net_weight` field is `SignedWeight` (sign-separated), never raw f64.
/// For `Paired` classes, `net_weight` is `SignedWeight::ZERO` by construction.
/// This is enforced by the constructor, not by caller discipline.
///
/// # Memory
///
/// Each `PairingClass` is 24 bytes (representative: 8, class_size: 1,
/// net_weight: 12, sector: 1, status: 1, padding: 1). A full degree-k
/// quotient group stores at most C(N,k) of these, but the `QuotientChainGroup`
/// filters to only `Residue` entries.
#[derive(Clone, Copy, Debug)]
pub struct PairingClass {
    /// Representative configuration (smallest bitmask in the class).
    representative: FockConfig,
    /// Number of configurations in this class (1 = residue, 2 = paired).
    class_size: u8,
    /// Total weight of the class.
    ///
    /// - `Residue`: w(representative) with exact Z2 sign.
    /// - `Paired`: `SignedWeight::ZERO` (enforced by constructor).
    net_weight: SignedWeight,
    /// Parity sector (even/odd fermion number) of the representative.
    sector: Parity,
    /// Pairing status.
    status: PairingStatus,
}

impl PairingClass {
    /// Construct a residue class (unpaired configuration).
    pub fn residue(representative: FockConfig, weight: SignedWeight, sector: Parity) -> Self {
        Self {
            representative,
            class_size: 1,
            net_weight: weight,
            sector,
            status: PairingStatus::Residue,
        }
    }

    /// Construct a paired class (two configurations that cancel).
    ///
    /// The net weight is forced to zero regardless of the input weight.
    /// This is the key type-level enforcement: paired classes cannot
    /// accidentally carry non-zero weight.
    pub fn paired(representative: FockConfig, sector: Parity) -> Self {
        Self {
            representative,
            class_size: 2,
            net_weight: SignedWeight::ZERO,
            sector,
            status: PairingStatus::Paired,
        }
    }

    /// Is this class a residue (non-zero contribution)?
    #[inline]
    pub fn is_residue(&self) -> bool {
        self.status == PairingStatus::Residue
    }

    /// Is this class paired (zero contribution)?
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

/// A single residue configuration: an element of the quotient group C_k/P.
///
/// This is the fundamental datum that the compressed differential operates on.
/// Only residue configurations are stored; paired configurations are provably
/// absent from any `QuotientChainGroup`.
///
/// # Invariants
///
/// - `config.popcount() == degree` (the degree of the containing chain group).
/// - `weight.is_zero() == false` (residues have non-zero weight by definition).
/// - `config` is the canonical (smallest bitmask) representative of its class.
#[derive(Clone, Copy, Debug)]
pub struct ResidueConfig {
    /// The Fock-space configuration (bitmask with popcount = degree).
    pub config: FockConfig,
    /// Non-zero signed weight of this residue.
    pub weight: SignedWeight,
    /// Accumulated sign from the Z2 cocycle along the morphism chain
    /// that produced this configuration.
    pub cocycle_sign: SignAccumulator,
}

impl ResidueConfig {
    /// Construct a residue configuration.
    ///
    /// # Panics
    ///
    /// Debug-asserts that `weight` is non-zero.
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

/// Oracle for O(1) pairing status queries at a given degree k.
///
/// Built once from the Hamiltonian and Boltzmann weights, then shared
/// immutably across all differential computations at this degree.
///
/// # Memory
///
/// Stores a `HashMap<u64, PairingStatus>` with at most C(N,k) entries.
/// This is the lookup table, NOT the dense vector. Configurations not
/// present in the map were never generated (degree mismatch).
///
/// # Contract
///
/// - `query(c)` returns `Residue` or `Paired` in O(1) amortized time.
/// - The oracle is immutable after construction: no configuration can
///   change status after the pairing phase completes.
pub struct PairingOracle {
    /// Degree k that this oracle covers.
    degree: usize,
    /// Pairing status by configuration bitmask.
    status: HashMap<u64, PairingStatus>,
    /// Count of residue configurations (cached for allocation hints).
    n_residues: usize,
    /// Count of paired configurations.
    n_paired: usize,
}

impl PairingOracle {
    /// Query the pairing status of a configuration.
    ///
    /// Returns `None` if the configuration is not in this degree
    /// (popcount mismatch or never generated).
    #[inline]
    pub fn query(&self, config: FockConfig) -> Option<PairingStatus> {
        self.status.get(&config.bits()).copied()
    }

    /// Is this configuration a residue?
    ///
    /// Returns `false` for paired configurations AND for configurations
    /// not present in this oracle (unknown = not a residue = safe default).
    #[inline]
    pub fn is_residue(&self, config: FockConfig) -> bool {
        matches!(self.query(config), Some(PairingStatus::Residue))
    }

    /// Number of residue configurations at this degree.
    #[inline]
    pub fn residue_count(&self) -> usize {
        self.n_residues
    }

    /// Number of paired (cancelled) configurations at this degree.
    #[inline]
    pub fn paired_count(&self) -> usize {
        self.n_paired
    }

    /// Degree k that this oracle covers.
    #[inline]
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Compression ratio: 1.0 - (n_residues / total).
    /// 1.0 = perfect cancellation (all paired), 0.0 = no cancellation.
    pub fn compression_ratio(&self) -> f64 {
        let total = self.n_residues + self.n_paired;
        if total == 0 {
            return 0.0;
        }
        1.0 - (self.n_residues as f64 / total as f64)
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__cancellation_differential__pairing.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pairing.rs bytes=4078 sha256=a9c952f98af6b1051071c7b81e5d4599a6e4965fb30aeb3b115a8668a5a39b02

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__pairing.rs
