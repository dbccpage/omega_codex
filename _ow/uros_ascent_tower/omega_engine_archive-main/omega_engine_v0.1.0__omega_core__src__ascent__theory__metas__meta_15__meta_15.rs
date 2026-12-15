//! --- yaml
//! title: Meta 15
//! file_name: meta_15.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-15: HoTT Peak (Euclid's Ghost) — Sign Sector Counter
//!
//! Category: Homotopy Type Theory. The first Betti number β₁ of the
//! dependency graph determines the number of independent sign sectors:
//! 2^{β₁} sectors, each a topologically distinct sign assignment.
//!
//! FSP question: "How many sign sectors exist? 2^{β₁}?"
//!
//! This is THE PEAK of the FSP ascent: the exact enumeration of all
//! topologically inequivalent sign configurations. Below this level,
//! individual obstructions are identified; above, they are synthesized.
//!
//! Free functor: Lift a graph into a SectorCount.
//! Forgetful functor: Project to the sector count and classification.

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::ascent::{AscentLevel, FspView};

// ============================================================================
// Object: SectorEnumeration
// ============================================================================

/// Result of HoTT sign sector enumeration.
///
/// Given a dependency graph with β₁ independent cycles, there are
/// exactly 2^{β₁} topologically distinct sign sectors. Each sector
/// corresponds to a choice of holonomy (±1) around each independent loop.
#[derive(Debug, Clone)]
pub struct SectorEnumeration {
    /// First Betti number β₁ = dim H¹(G; ℤ₂).
    pub betti_1: usize,
    /// Total number of sign sectors: 2^{β₁}.
    pub n_sectors: u64,
    /// Number of sectors that are stoquastic (sign-free).
    pub n_stoquastic_sectors: u64,
    /// Number of sectors that are frustrated (topologically irreducible).
    pub n_frustrated_sectors: u64,
    /// Frustration ratio: n_frustrated / n_total.
    pub frustration_ratio: f64,
}

impl SectorEnumeration {
    /// Compute sector enumeration from the first Betti number.
    ///
    /// For a graph with β₁ independent cycles:
    /// - Total sectors = 2^{β₁}
    /// - Stoquastic sector = 1 (the trivial holonomy assignment)
    /// - Frustrated sectors = 2^{β₁} - 1
    pub fn from_betti_1(betti_1: usize) -> Self {
        let n_sectors = if betti_1 <= 63 {
            1u64 << betti_1
        } else {
            u64::MAX // overflow guard
        };
        let n_stoquastic = 1u64; // the trivial sector
        let n_frustrated = n_sectors.saturating_sub(1);
        let frustration_ratio = if n_sectors > 0 {
            n_frustrated as f64 / n_sectors as f64
        } else {
            0.0
        };

        Self {
            betti_1,
            n_sectors,
            n_stoquastic_sectors: n_stoquastic,
            n_frustrated_sectors: n_frustrated,
            frustration_ratio,
        }
    }

    /// Is the problem in a single sector (β₁ = 0)?
    pub fn is_unique_sector(&self) -> bool {
        self.betti_1 == 0
    }

    /// Is the sign problem exponentially hard?
    /// True when β₁ ≥ 10 (≥ 1024 sectors).
    pub fn is_exponentially_hard(&self) -> bool {
        self.betti_1 >= 10
    }

    /// Entropy of the sector space: log₂(n_sectors) = β₁.
    pub fn sector_entropy(&self) -> f64 {
        self.betti_1 as f64
    }

    /// Project to OmegaVerdict.
    ///
    /// β₁ = 0 → Diamond (single sector, no sign problem).
    /// β₁ = 1..3 → Goo (manageable sector enumeration).
    /// β₁ = 4..9 → SovereignParadox (challenging but structured).
    /// β₁ ≥ 10 → Coal (exponentially many sectors; sign problem is hard).
    pub fn to_verdict(&self) -> OmegaVerdict {
        match self.betti_1 {
            0 => OmegaVerdict::Diamond,
            1..=3 => OmegaVerdict::Goo,
            4..=9 => OmegaVerdict::SovereignParadox,
            _ => OmegaVerdict::Coal,
        }
    }
}

// ============================================================================
// AscentLevel Implementation
// ============================================================================

/// Meta-15: HoTT Peak — Euclid's Ghost (the exact sector count).
pub struct Meta15;

impl AscentLevel for Meta15 {
    type Object = SectorEnumeration;

    fn character() -> &'static str {
        "Euclid's Ghost"
    }

    fn level() -> u8 {
        15
    }
}

impl Meta15 {
    /// Lift a Betti number into a full sector enumeration.
    pub fn lift(betti_1: usize) -> SectorEnumeration {
        SectorEnumeration::from_betti_1(betti_1)
    }

    /// Project: extract sector count.
    pub fn forget(sectors: &SectorEnumeration) -> u64 {
        sectors.n_sectors
    }

    /// FSP reduction at this level.
    pub fn fsp_reduction(sectors: &SectorEnumeration) -> FspView {
        FspView {
            level: 15,
            character: "Euclid's Ghost",
            description: format!(
                "β₁ = {}, sectors = 2^{} = {}, frustration ratio = {:.4}, hard = {}",
                sectors.betti_1,
                sectors.betti_1,
                sectors.n_sectors,
                sectors.frustration_ratio,
                sectors.is_exponentially_hard(),
            ),
            classification: None,
            problem: None,
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_beta_0_single_sector() {
        let s = SectorEnumeration::from_betti_1(0);
        assert_eq!(s.n_sectors, 1);
        assert_eq!(s.n_frustrated_sectors, 0);
        assert!(s.is_unique_sector());
        assert_eq!(s.to_verdict(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_beta_1_two_sectors() {
        let s = SectorEnumeration::from_betti_1(1);
        assert_eq!(s.n_sectors, 2);
        assert_eq!(s.n_frustrated_sectors, 1);
        assert_eq!(s.frustration_ratio, 0.5);
        assert_eq!(s.to_verdict(), OmegaVerdict::Goo);
    }

    #[test]
    fn test_beta_5_manageable() {
        let s = SectorEnumeration::from_betti_1(5);
        assert_eq!(s.n_sectors, 32);
        assert!(!s.is_exponentially_hard());
        assert_eq!(s.to_verdict(), OmegaVerdict::SovereignParadox);
    }

    #[test]
    fn test_beta_10_hard() {
        let s = SectorEnumeration::from_betti_1(10);
        assert_eq!(s.n_sectors, 1024);
        assert!(s.is_exponentially_hard());
        assert_eq!(s.to_verdict(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_entropy_equals_betti() {
        let s = SectorEnumeration::from_betti_1(7);
        assert!((s.sector_entropy() - 7.0).abs() < 1e-12);
    }

    #[test]
    fn test_large_beta_overflow_guard() {
        let s = SectorEnumeration::from_betti_1(100);
        assert_eq!(s.n_sectors, u64::MAX);
    }

    #[test]
    fn test_ascent_level() {
        assert_eq!(Meta15::character(), "Euclid's Ghost");
        assert_eq!(Meta15::level(), 15);
    }
}
