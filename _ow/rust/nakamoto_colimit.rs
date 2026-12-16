// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__nakamoto_colimit.rs bytes=6502 sha256=8ca4d5f5fb3dd59dc08415419e112a4c42deb501e149732487313a8f12052929
//! --- yaml
//! title: nakamoto_colimit
//! file_name: nakamoto_colimit.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/nakamoto_colimit.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Colimit Selection Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 533 — Nakamoto Consensus as Colimit Selection
//!
//! **Theorem:**
//! The longest-chain rule in Bitcoin/PoW is a colimit selection over the
//! category of block histories, where mining difficulty tunes the covering
//! density of the distributed site.
//!
//! **Topological Recast:**
//! Define the block history category $\mathbf{Block}$ where:
//! - Objects: block headers (hash, prev_hash, nonce, difficulty)
//! - Morphisms: parent-child links (prev_hash pointers)
//!
//! A blockchain fork produces a diagram in $\mathbf{Block}$ with multiple
//! branches. The longest-chain rule selects the **colimit** of this diagram:
//! the unique chain that maximizes cumulative proof-of-work (difficulty-weighted
//! length).
//!
//! Mining difficulty tunes the covering density: higher difficulty → sparser
//! blocks → fewer forks → cleaner sheaf structure.
//!
//! ## Tower Bridges
//! ```text
//! peer → Bounty 521 (CAP: Nakamoto chooses AP with eventual consistency)
//! peer → Bounty 524 (PBFT: alternative BFT with instant finality)
//!  up  → Bounty 534 (PoS: weighted colimit without PoW)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// A block hash (simplified as u64 for structural modeling).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BlockHash(pub u64);

/// A block header in the blockchain.
#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    pub hash: BlockHash,
    pub prev_hash: Option<BlockHash>,
    pub height: usize,
    pub difficulty: u64,
    pub cumulative_work: u64,
}

/// A chain tip: a leaf in the block tree.
#[derive(Debug, Clone)]
pub struct ChainTip {
    pub tip_block: Block,
    pub chain_length: usize,
    pub total_work: u64,
}

/// The colimit selection verdict.
#[derive(Debug, Clone)]
pub struct NakamotoVerdict {
    /// The selected canonical chain tip (colimit).
    pub canonical_tip: ChainTip,
    /// Number of competing forks.
    pub fork_count: usize,
    /// Is there a unique colimit? (No competing chains of equal work.)
    pub is_unique: bool,
    /// H¹ obstruction: non-zero during fork ambiguity.
    pub h1_obstruction: f64,
}

// ============================================================================
// Colimit Selection: Longest Chain Rule
// ============================================================================

/// Selects the canonical chain tip via the longest-chain (heaviest-chain) rule.
///
/// **Theorem:** The colimit of the block diagram is the chain with maximum
/// cumulative proof-of-work. When unique, this defines a global section
/// (the agreed-upon transaction history). During forks, H¹ > 0 transiently
/// until the network converges.
pub fn select_canonical_chain(tips: &[ChainTip]) -> NakamotoVerdict {
    let best_tip = tips.iter().max_by_key(|tip| tip.total_work);

    match best_tip {
        None => NakamotoVerdict {
            canonical_tip: ChainTip {
                tip_block: Block {
                    hash: BlockHash(0),
                    prev_hash: None,
                    height: 0,
                    difficulty: 0,
                    cumulative_work: 0,
                },
                chain_length: 0,
                total_work: 0,
            },
            fork_count: 0,
            is_unique: true,
            h1_obstruction: 0.0,
        },
        Some(best) => {
            let max_work = best.total_work;
            let competing = tips.iter().filter(|t| t.total_work == max_work).count();

            NakamotoVerdict {
                canonical_tip: best.clone(),
                fork_count: tips.len(),
                is_unique: competing == 1,
                h1_obstruction: match competing > 1 {
                    true => 1.0, // Fork ambiguity → H¹ tear
                    false => 0.0,
                },
            }
        }
    }
}

/// Computes the difficulty-adjusted covering density.
///
/// Higher difficulty → fewer blocks per time unit → sparser cover →
/// fewer opportunities for concurrent block discovery → fewer forks.
pub fn covering_density(difficulty: u64, hash_rate: u64) -> f64 {
    match difficulty {
        0 => f64::INFINITY,
        d => hash_rate as f64 / d as f64,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn tip(hash: u64, work: u64, length: usize) -> ChainTip {
        ChainTip {
            tip_block: Block {
                hash: BlockHash(hash),
                prev_hash: Some(BlockHash(0)),
                height: length,
                difficulty: 1,
                cumulative_work: work,
            },
            chain_length: length,
            total_work: work,
        }
    }

    #[test]
    fn test_longest_chain_selected() {
        let tips = vec![tip(1, 100, 10), tip(2, 200, 20), tip(3, 150, 15)];
        let verdict = select_canonical_chain(&tips);
        assert_eq!(verdict.canonical_tip.total_work, 200, "Heaviest chain wins");
        assert!(verdict.is_unique);
        assert_eq!(verdict.h1_obstruction, 0.0, "Unique colimit: H¹ = 0");
    }

    #[test]
    fn test_fork_ambiguity_h1() {
        let tips = vec![tip(1, 200, 20), tip(2, 200, 20)]; // Equal work
        let verdict = select_canonical_chain(&tips);
        assert!(!verdict.is_unique, "Two chains with equal work: ambiguous");
        assert!(verdict.h1_obstruction > 0.0, "Fork ambiguity → H¹ > 0");
    }

    #[test]
    fn test_higher_difficulty_lower_density() {
        let low = covering_density(100, 1000);
        let high = covering_density(10000, 1000);
        assert!(
            high < low,
            "Higher difficulty → lower covering density → fewer forks"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__nakamoto_colimit.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__nakamoto_colimit.rs bytes=3477 sha256=135192b4840f0d6ff5a8d2efab5ddf660d0d027713d8baf4a97370c7638eec5f


#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BlockHash(pub u64);

#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    pub hash: BlockHash,
    pub prev_hash: Option<BlockHash>,
    pub height: usize,
    pub difficulty: u64,
    pub cumulative_work: u64,
}

#[derive(Debug, Clone)]
pub struct ChainTip {
    pub tip_block: Block,
    pub chain_length: usize,
    pub total_work: u64,
}

#[derive(Debug, Clone)]
pub struct NakamotoVerdict {
    pub canonical_tip: ChainTip,
    pub fork_count: usize,
    pub is_unique: bool,
    pub h1_obstruction: f64,
}

pub fn select_canonical_chain(tips: &[ChainTip]) -> NakamotoVerdict {
    let best_tip = tips.iter().max_by_key(|tip| tip.total_work);

    match best_tip {
        None => NakamotoVerdict {
            canonical_tip: ChainTip {
                tip_block: Block {
                    hash: BlockHash(0),
                    prev_hash: None,
                    height: 0,
                    difficulty: 0,
                    cumulative_work: 0,
                },
                chain_length: 0,
                total_work: 0,
            },
            fork_count: 0,
            is_unique: true,
            h1_obstruction: 0.0,
        },
        Some(best) => {
            let max_work = best.total_work;
            let competing = tips.iter().filter(|t| t.total_work == max_work).count();

            NakamotoVerdict {
                canonical_tip: best.clone(),
                fork_count: tips.len(),
                is_unique: competing == 1,
                h1_obstruction: match competing > 1 {
                    true => 1.0, // Fork ambiguity → H¹ tear
                    false => 0.0,
                },
            }
        }
    }
}

pub fn covering_density(difficulty: u64, hash_rate: u64) -> f64 {
    match difficulty {
        0 => f64::INFINITY,
        d => hash_rate as f64 / d as f64,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tip(hash: u64, work: u64, length: usize) -> ChainTip {
        ChainTip {
            tip_block: Block {
                hash: BlockHash(hash),
                prev_hash: Some(BlockHash(0)),
                height: length,
                difficulty: 1,
                cumulative_work: work,
            },
            chain_length: length,
            total_work: work,
        }
    }

    #[test]
    fn test_longest_chain_selected() {
        let tips = vec![tip(1, 100, 10), tip(2, 200, 20), tip(3, 150, 15)];
        let verdict = select_canonical_chain(&tips);
        assert_eq!(verdict.canonical_tip.total_work, 200, "Heaviest chain wins");
        assert!(verdict.is_unique);
        assert_eq!(verdict.h1_obstruction, 0.0, "Unique colimit: H¹ = 0");
    }

    #[test]
    fn test_fork_ambiguity_h1() {
        let tips = vec![tip(1, 200, 20), tip(2, 200, 20)]; // Equal work
        let verdict = select_canonical_chain(&tips);
        assert!(!verdict.is_unique, "Two chains with equal work: ambiguous");
        assert!(verdict.h1_obstruction > 0.0, "Fork ambiguity → H¹ > 0");
    }

    #[test]
    fn test_higher_difficulty_lower_density() {
        let low = covering_density(100, 1000);
        let high = covering_density(10000, 1000);
        assert!(
            high < low,
            "Higher difficulty → lower covering density → fewer forks"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__nakamoto_colimit.rs
