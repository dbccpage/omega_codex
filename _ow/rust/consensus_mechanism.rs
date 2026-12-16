// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l418__consensus_mechanism.rs bytes=2838 sha256=d2a0d8d98113ce4117ef5669b16a490831c5b685ab5831b410f181fbad2d2d34
//! L418 — Consensus Mechanism Judge
//!
//! **Operator:** Byzantine fault tolerance for judge agreement.
//!
//! Given n judges, BFT requires agreement of at least ⌊2n/3⌋ + 1
//! to establish a valid verdict.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ConsensusProfile {
    /// Total judges participating.
    pub total_judges: usize,
    /// Judges voting Pass.
    pub pass_votes: usize,
    /// Judges voting Warn.
    pub warn_votes: usize,
    /// Judges voting Halt.
    pub halt_votes: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConsensusVerdict {
    pub consensus_reached: bool,
    pub consensus_verdict: GovernanceVerdict,
    pub agreement_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_consensus(profile: &ConsensusProfile) -> ConsensusVerdict {
    let n = profile.total_judges.max(1);
    let bft_threshold = (2 * n) / 3 + 1;

    let (consensus_reached, consensus_v) = if profile.pass_votes >= bft_threshold {
        (true, GovernanceVerdict::Pass)
    } else if profile.halt_votes >= bft_threshold {
        (true, GovernanceVerdict::Halt)
    } else if profile.warn_votes >= bft_threshold {
        (true, GovernanceVerdict::Warn)
    } else if profile.halt_votes + profile.warn_votes >= bft_threshold {
        (false, GovernanceVerdict::Warn) // Conservative fallback, but technically no strict BFT consensus
    } else {
        (false, GovernanceVerdict::Halt) // No consensus → halt
    };

    let max_votes = profile
        .pass_votes
        .max(profile.warn_votes)
        .max(profile.halt_votes);
    let agreement = max_votes as f64 / n as f64;

    let verdict = if consensus_reached {
        consensus_v
    } else {
        GovernanceVerdict::Halt
    };

    ConsensusVerdict {
        consensus_reached,
        consensus_verdict: consensus_v,
        agreement_ratio: agreement,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_unanimous_pass() {
        let p = ConsensusProfile {
            total_judges: 10,
            pass_votes: 10,
            warn_votes: 0,
            halt_votes: 0,
        };
        let v = judge_consensus(&p);
        assert!(v.consensus_reached);
        assert_eq!(v.consensus_verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_byzantine_failure() {
        let p = ConsensusProfile {
            total_judges: 10,
            pass_votes: 3,
            warn_votes: 4,
            halt_votes: 3,
        };
        let v = judge_consensus(&p);
        assert!(!v.consensus_reached);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l418__consensus_mechanism.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__consensus_mechanism.rs bytes=2492 sha256=4cffe4e98bd377c7ae0346bff879db16babc19392621a1e928fcfd9635bbf0c2

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ConsensusProfile {
    pub total_judges: usize,
    pub pass_votes: usize,
    pub warn_votes: usize,
    pub halt_votes: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConsensusVerdict {
    pub consensus_reached: bool,
    pub consensus_verdict: GovernanceVerdict,
    pub agreement_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_consensus(profile: &ConsensusProfile) -> ConsensusVerdict {
    let n = profile.total_judges.max(1);
    let bft_threshold = (2 * n) / 3 + 1;

    let (consensus_reached, consensus_v) = if profile.pass_votes >= bft_threshold {
        (true, GovernanceVerdict::Pass)
    } else if profile.halt_votes >= bft_threshold {
        (true, GovernanceVerdict::Halt)
    } else if profile.warn_votes >= bft_threshold {
        (true, GovernanceVerdict::Warn)
    } else if profile.halt_votes + profile.warn_votes >= bft_threshold {
        (false, GovernanceVerdict::Warn) // Conservative fallback, but technically no strict BFT consensus
    } else {
        (false, GovernanceVerdict::Halt) // No consensus → halt
    };

    let max_votes = profile
        .pass_votes
        .max(profile.warn_votes)
        .max(profile.halt_votes);
    let agreement = max_votes as f64 / n as f64;

    let verdict = if consensus_reached {
        consensus_v
    } else {
        GovernanceVerdict::Halt
    };

    ConsensusVerdict {
        consensus_reached,
        consensus_verdict: consensus_v,
        agreement_ratio: agreement,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_unanimous_pass() {
        let p = ConsensusProfile {
            total_judges: 10,
            pass_votes: 10,
            warn_votes: 0,
            halt_votes: 0,
        };
        let v = judge_consensus(&p);
        assert!(v.consensus_reached);
        assert_eq!(v.consensus_verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_byzantine_failure() {
        let p = ConsensusProfile {
            total_judges: 10,
            pass_votes: 3,
            warn_votes: 4,
            halt_votes: 3,
        };
        let v = judge_consensus(&p);
        assert!(!v.consensus_reached);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__consensus_mechanism.rs
