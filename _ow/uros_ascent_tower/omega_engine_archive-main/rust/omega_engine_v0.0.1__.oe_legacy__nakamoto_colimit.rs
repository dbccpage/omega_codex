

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
