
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
