// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__pos_weighted_sheaf.rs bytes=6484 sha256=10d66980394a6f0442e21dc038d2bbe35129c48ab524e584f9f9c723f5a2af3b
//! --- yaml
//! title: pos_weighted_sheaf
//! file_name: pos_weighted_sheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/pos_weighted_sheaf.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Weighted Sheaf Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 534 — Proof-of-Stake as Weighted Sheaf
//!
//! **Theorem:**
//! Proof-of-Stake consensus is a weighted sheaf where validator sections
//! are weighted by their staked capital. The canonical global section is
//! selected by stake-weighted voting rather than cumulative proof-of-work.
//!
//! **Topological Recast:**
//! Unlike PoW (Bounty 533) where the colimit is selected by computational
//! work, PoS defines a **weighted presheaf** where each site's section
//! carries a weight (stake). The gluing condition requires a
//! stake-weighted supermajority (typically 2/3 of total stake) for finality.
//!
//! ## Tower Bridges
//! ```text
//! down → Bounty 533 (Nakamoto: unweighted colimit selection)
//! peer → Bounty 524 (PBFT: BFT threshold maps to ⅔ stake threshold)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// A validator in the PoS system.
#[derive(Debug, Clone, PartialEq)]
pub struct Validator {
    pub id: usize,
    pub stake: u64,
}

/// A vote (attestation) from a validator.
#[derive(Debug, Clone, PartialEq)]
pub struct Attestation {
    pub validator_id: usize,
    pub stake: u64,
    pub block_hash: u64,
}

/// The PoS finality verdict.
#[derive(Debug, Clone)]
pub struct PosVerdict {
    /// Is the block finalized? (Stake-weighted supermajority achieved.)
    pub is_finalized: bool,
    /// Fraction of stake attesting to this block.
    pub stake_fraction: f64,
    /// Total stake in the system.
    pub total_stake: u64,
    /// Attesting stake.
    pub attesting_stake: u64,
    /// H¹ obstruction: non-zero if finality threshold not met.
    pub h1_obstruction: f64,
}

// ============================================================================
// Weighted Sheaf Operations
// ============================================================================

/// Computes the PoS finality verdict for a given block.
///
/// **Theorem:** A block is finalized when ≥ 2/3 of total stake attests
/// to it. This is the weighted analog of PBFT's 2f+1 threshold.
/// The ⅔ bound ensures that any two finalized blocks must share at
/// least ⅓ stake in common — enough honest stake to detect conflicts.
pub fn check_finality(
    attestations: &[Attestation],
    target_block: u64,
    validators: &[Validator],
) -> PosVerdict {
    let total_stake: u64 = validators.iter().map(|v| v.stake).sum();

    let attesting_stake: u64 = attestations
        .iter()
        .filter(|a| a.block_hash == target_block)
        .map(|a| a.stake)
        .sum();

    let fraction = match total_stake {
        0 => 0.0,
        ts => attesting_stake as f64 / ts as f64,
    };

    let threshold = 2.0 / 3.0;
    let is_finalized = fraction >= threshold;

    PosVerdict {
        is_finalized,
        stake_fraction: fraction,
        total_stake,
        attesting_stake,
        h1_obstruction: match is_finalized {
            true => 0.0,
            false => threshold - fraction,
        },
    }
}

/// Computes the slashing condition: a validator attesting to two conflicting
/// blocks can be detected and penalized.
///
/// **Theorem:** If a validator attests to blocks B₁ and B₂ where B₁ ≠ B₂
/// at the same height, this is a double-section violation. The validator's
/// stake is slashed (destroyed) to maintain the sheaf condition.
pub fn detect_double_attestation(attestations: &[Attestation], validator_id: usize) -> bool {
    let validator_attestations: Vec<&Attestation> = attestations
        .iter()
        .filter(|a| a.validator_id == validator_id)
        .collect();

    validator_attestations
        .iter()
        .flat_map(|a| {
            validator_attestations
                .iter()
                .filter(move |b| a.block_hash != b.block_hash)
        })
        .count()
        > 0
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn validators() -> Vec<Validator> {
        vec![
            Validator { id: 0, stake: 100 },
            Validator { id: 1, stake: 100 },
            Validator { id: 2, stake: 100 },
        ]
    }

    #[test]
    fn test_finality_with_supermajority() {
        let attestations = vec![
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 42,
            },
            Attestation {
                validator_id: 1,
                stake: 100,
                block_hash: 42,
            },
        ];
        let verdict = check_finality(&attestations, 42, &validators());
        assert!(verdict.is_finalized, "⅔ stake (200/300) → finalized");
        assert_eq!(verdict.h1_obstruction, 0.0);
    }

    #[test]
    fn test_no_finality_below_threshold() {
        let attestations = vec![Attestation {
            validator_id: 0,
            stake: 100,
            block_hash: 42,
        }];
        let verdict = check_finality(&attestations, 42, &validators());
        assert!(
            !verdict.is_finalized,
            "⅓ stake (100/300) < ⅔ → not finalized"
        );
        assert!(verdict.h1_obstruction > 0.0, "H¹ > 0: insufficient stake");
    }

    #[test]
    fn test_double_attestation_detected() {
        let attestations = vec![
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 42,
            },
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 99,
            },
        ];
        assert!(
            detect_double_attestation(&attestations, 0),
            "Double attestation: validator 0 attests to conflicting blocks → slashable"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__pos_weighted_sheaf.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pos_weighted_sheaf.rs bytes=3694 sha256=e26b1aaeb3628f74bd7e30348883616c9dd2f5e81997962e0a49971d44830940


#[derive(Debug, Clone, PartialEq)]
pub struct Validator {
    pub id: usize,
    pub stake: u64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Attestation {
    pub validator_id: usize,
    pub stake: u64,
    pub block_hash: u64,
}

#[derive(Debug, Clone)]
pub struct PosVerdict {
    pub is_finalized: bool,
    pub stake_fraction: f64,
    pub total_stake: u64,
    pub attesting_stake: u64,
    pub h1_obstruction: f64,
}

pub fn check_finality(
    attestations: &[Attestation],
    target_block: u64,
    validators: &[Validator],
) -> PosVerdict {
    let total_stake: u64 = validators.iter().map(|v| v.stake).sum();

    let attesting_stake: u64 = attestations
        .iter()
        .filter(|a| a.block_hash == target_block)
        .map(|a| a.stake)
        .sum();

    let fraction = match total_stake {
        0 => 0.0,
        ts => attesting_stake as f64 / ts as f64,
    };

    let threshold = 2.0 / 3.0;
    let is_finalized = fraction >= threshold;

    PosVerdict {
        is_finalized,
        stake_fraction: fraction,
        total_stake,
        attesting_stake,
        h1_obstruction: match is_finalized {
            true => 0.0,
            false => threshold - fraction,
        },
    }
}

pub fn detect_double_attestation(attestations: &[Attestation], validator_id: usize) -> bool {
    let validator_attestations: Vec<&Attestation> = attestations
        .iter()
        .filter(|a| a.validator_id == validator_id)
        .collect();

    validator_attestations
        .iter()
        .flat_map(|a| {
            validator_attestations
                .iter()
                .filter(move |b| a.block_hash != b.block_hash)
        })
        .count()
        > 0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn validators() -> Vec<Validator> {
        vec![
            Validator { id: 0, stake: 100 },
            Validator { id: 1, stake: 100 },
            Validator { id: 2, stake: 100 },
        ]
    }

    #[test]
    fn test_finality_with_supermajority() {
        let attestations = vec![
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 42,
            },
            Attestation {
                validator_id: 1,
                stake: 100,
                block_hash: 42,
            },
        ];
        let verdict = check_finality(&attestations, 42, &validators());
        assert!(verdict.is_finalized, "⅔ stake (200/300) → finalized");
        assert_eq!(verdict.h1_obstruction, 0.0);
    }

    #[test]
    fn test_no_finality_below_threshold() {
        let attestations = vec![Attestation {
            validator_id: 0,
            stake: 100,
            block_hash: 42,
        }];
        let verdict = check_finality(&attestations, 42, &validators());
        assert!(
            !verdict.is_finalized,
            "⅓ stake (100/300) < ⅔ → not finalized"
        );
        assert!(verdict.h1_obstruction > 0.0, "H¹ > 0: insufficient stake");
    }

    #[test]
    fn test_double_attestation_detected() {
        let attestations = vec![
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 42,
            },
            Attestation {
                validator_id: 0,
                stake: 100,
                block_hash: 99,
            },
        ];
        assert!(
            detect_double_attestation(&attestations, 0),
            "Double attestation: validator 0 attests to conflicting blocks → slashable"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pos_weighted_sheaf.rs
