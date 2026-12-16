// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__cancellation_differential__fock_config.rs bytes=6090 sha256=693e049b8b4b99f73d10fd6e770b65c0b74f6a04dd5f0312ef1e6aa712593f47
//! Fock Configuration Representation
//!
//! This module provides bitset-based configuration representations for
//! fermionic Fock spaces. Each configuration is encoded as a bitmask
//! where bit i is set iff mode i is occupied.
//!
//! Two variants are provided:
//! - `FockConfig` (u64): up to 64 fermionic modes
//! - `FockConfig128` (u128): up to 128 fermionic modes

use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

/// A fermionic configuration (Slater determinant) encoded as a bitmask.
///
/// Bit `i` is set iff mode `i` is occupied. For a k-fermion configuration,
/// exactly k bits are set (popcount = k).
///
/// # Invariant
///
/// `popcount(self.0)` equals the degree of the chain group containing this
/// configuration. This is enforced at construction by [`FockConfig::new`]
/// and preserved by [`FockConfig::remove_mode`].
///
/// # Capacity
///
/// Supports up to 64 fermionic modes. For N in 65..=128, use [`FockConfig128`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FockConfig(u64);

impl FockConfig {
    /// Create a configuration from a raw bitmask.
    ///
    /// # Panics
    ///
    /// Panics if `popcount(bits) != expected_k` (degree mismatch).
    #[inline]
    pub fn new(bits: u64, expected_k: u32) -> Self {
        let actual = bits.count_ones();
        assert_eq!(
            actual, expected_k,
            "FockConfig: popcount({:#x}) = {} != expected degree {}",
            bits, actual, expected_k
        );
        Self(bits)
    }

    /// Raw bitmask (for hashing, comparison, serialization).
    #[inline]
    pub fn bits(self) -> u64 {
        self.0
    }

    /// Number of occupied modes (= degree k).
    #[inline]
    pub fn popcount(self) -> u32 {
        self.0.count_ones()
    }

    /// Test whether mode `i` is occupied.
    #[inline]
    pub fn is_occupied(self, i: u32) -> bool {
        (self.0 >> i) & 1 == 1
    }

    /// Remove mode `j` from the configuration, producing a (k-1)-fermion state.
    ///
    /// Returns `(new_config, fermionic_sign)` where `fermionic_sign` is the
    /// parity of the number of occupied modes below `j` (the Koszul sign from
    /// anticommuting c_j past the modes to its left).
    ///
    /// # Panics
    ///
    /// Panics if mode `j` is not occupied.
    #[inline]
    pub fn remove_mode(self, j: u32) -> (FockConfig, Parity) {
        assert!(
            self.is_occupied(j),
            "FockConfig::remove_mode: mode {} not occupied in {:#x}",
            j,
            self.0
        );
        let new_bits = self.0 & !(1u64 << j);
        // Count occupied modes below j (bits 0..j-1 that are set).
        let mask_below = (1u64 << j).wrapping_sub(1);
        let modes_below = (self.0 & mask_below).count_ones();
        let sign = Parity::from_count(modes_below as usize);
        (FockConfig(new_bits), sign)
    }

    /// Iterate over occupied mode indices in ascending order.
    #[inline]
    pub fn occupied_modes(self) -> OccupiedModeIter {
        OccupiedModeIter { remaining: self.0 }
    }
}

impl fmt::Debug for FockConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FockConfig({:#x}, k={})", self.0, self.popcount())
    }
}

impl fmt::Display for FockConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "|")?;
        // Collect occupied indices and format with commas between them
        let formatted = self
            .occupied_modes()
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",");
        write!(f, "{}>", formatted)
    }
}

/// Iterator over the occupied mode indices of a [`FockConfig`], in ascending order.
pub struct OccupiedModeIter {
    remaining: u64,
}

impl Iterator for OccupiedModeIter {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        if self.remaining == 0 {
            None
        } else {
            let lowest = self.remaining.trailing_zeros();
            self.remaining &= self.remaining - 1; // Clear lowest set bit
            Some(lowest)
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.count_ones() as usize;
        (n, Some(n))
    }
}

impl ExactSizeIterator for OccupiedModeIter {}

/// Extended configuration for N in 65..=128 modes.
///
/// Same invariants as [`FockConfig`] but with u128 backing store.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FockConfig128(u128);

impl FockConfig128 {
    /// Create from raw 128-bit bitmask with degree check.
    #[inline]
    pub fn new(bits: u128, expected_k: u32) -> Self {
        let actual = bits.count_ones();
        assert_eq!(
            actual, expected_k,
            "FockConfig128: popcount = {} != expected degree {}",
            actual, expected_k
        );
        Self(bits)
    }

    #[inline]
    pub fn bits(self) -> u128 {
        self.0
    }

    #[inline]
    pub fn popcount(self) -> u32 {
        self.0.count_ones()
    }

    #[inline]
    pub fn is_occupied(self, i: u32) -> bool {
        (self.0 >> i) & 1 == 1
    }

    /// Remove mode `j`, returning (new_config, Koszul sign).
    #[inline]
    pub fn remove_mode(self, j: u32) -> (FockConfig128, Parity) {
        assert!(
            self.is_occupied(j),
            "FockConfig128::remove_mode: mode {} not occupied",
            j
        );
        let new_bits = self.0 & !(1u128 << j);
        let mask_below = (1u128 << j).wrapping_sub(1);
        let modes_below = (self.0 & mask_below).count_ones();
        let sign = Parity::from_count(modes_below as usize);
        (FockConfig128(new_bits), sign)
    }
}

impl fmt::Debug for FockConfig128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FockConfig128({:#x}, k={})", self.0, self.popcount())
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__cancellation_differential__fock_config.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fock_config.rs bytes=3930 sha256=d46b27f1c2d985a9ae9b8786f6bf06173c980e82f2c0fdf7e6c18e2ca8c247f0

use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FockConfig(u64);

impl FockConfig {
    #[inline]
    pub fn new(bits: u64, expected_k: u32) -> Self {
        let actual = bits.count_ones();
        assert_eq!(
            actual, expected_k,
            "FockConfig: popcount({:#x}) = {} != expected degree {}",
            bits, actual, expected_k
        );
        Self(bits)
    }

    #[inline]
    pub fn bits(self) -> u64 {
        self.0
    }

    #[inline]
    pub fn popcount(self) -> u32 {
        self.0.count_ones()
    }

    #[inline]
    pub fn is_occupied(self, i: u32) -> bool {
        (self.0 >> i) & 1 == 1
    }

    #[inline]
    pub fn remove_mode(self, j: u32) -> (FockConfig, Parity) {
        assert!(
            self.is_occupied(j),
            "FockConfig::remove_mode: mode {} not occupied in {:#x}",
            j,
            self.0
        );
        let new_bits = self.0 & !(1u64 << j);
        let mask_below = (1u64 << j).wrapping_sub(1);
        let modes_below = (self.0 & mask_below).count_ones();
        let sign = Parity::from_count(modes_below as usize);
        (FockConfig(new_bits), sign)
    }

    #[inline]
    pub fn occupied_modes(self) -> OccupiedModeIter {
        OccupiedModeIter { remaining: self.0 }
    }
}

impl fmt::Debug for FockConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FockConfig({:#x}, k={})", self.0, self.popcount())
    }
}

impl fmt::Display for FockConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "|")?;
        let formatted = self
            .occupied_modes()
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",");
        write!(f, "{}>", formatted)
    }
}

pub struct OccupiedModeIter {
    remaining: u64,
}

impl Iterator for OccupiedModeIter {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        if self.remaining == 0 {
            None
        } else {
            let lowest = self.remaining.trailing_zeros();
            self.remaining &= self.remaining - 1; // Clear lowest set bit
            Some(lowest)
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.remaining.count_ones() as usize;
        (n, Some(n))
    }
}

impl ExactSizeIterator for OccupiedModeIter {}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FockConfig128(u128);

impl FockConfig128 {
    #[inline]
    pub fn new(bits: u128, expected_k: u32) -> Self {
        let actual = bits.count_ones();
        assert_eq!(
            actual, expected_k,
            "FockConfig128: popcount = {} != expected degree {}",
            actual, expected_k
        );
        Self(bits)
    }

    #[inline]
    pub fn bits(self) -> u128 {
        self.0
    }

    #[inline]
    pub fn popcount(self) -> u32 {
        self.0.count_ones()
    }

    #[inline]
    pub fn is_occupied(self, i: u32) -> bool {
        (self.0 >> i) & 1 == 1
    }

    #[inline]
    pub fn remove_mode(self, j: u32) -> (FockConfig128, Parity) {
        assert!(
            self.is_occupied(j),
            "FockConfig128::remove_mode: mode {} not occupied",
            j
        );
        let new_bits = self.0 & !(1u128 << j);
        let mask_below = (1u128 << j).wrapping_sub(1);
        let modes_below = (self.0 & mask_below).count_ones();
        let sign = Parity::from_count(modes_below as usize);
        (FockConfig128(new_bits), sign)
    }
}

impl fmt::Debug for FockConfig128 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FockConfig128({:#x}, k={})", self.0, self.popcount())
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fock_config.rs
