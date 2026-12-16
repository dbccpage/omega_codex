// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l406__transfer_principle.rs bytes=1528 sha256=7d12fd28f811b43b76778b1598bdcdb25b5a67ee18368c4e27b343e73d6e328c
//! L406 — Transfer Principle Judge
//!
//! **Operator:** Validates Lefschetz-type transfer between characteristic regimes.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TransferProfile {
    /// Theorems that transfer correctly.
    pub transferred_correctly: usize,
    /// Theorems that fail to transfer.
    pub transfer_failures: usize,
    /// Is the transfer natural (functorial)?
    pub natural: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransferVerdict {
    pub success_rate: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_transfer(profile: &TransferProfile) -> TransferVerdict {
    let total = (profile.transferred_correctly + profile.transfer_failures).max(1);
    let rate = profile.transferred_correctly as f64 / total as f64;

    let verdict = if rate >= 0.9 && profile.natural {
        GovernanceVerdict::Pass
    } else if rate >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    TransferVerdict {
        success_rate: rate,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_good_transfer() {
        let p = TransferProfile {
            transferred_correctly: 19,
            transfer_failures: 1,
            natural: true,
        };
        assert_eq!(judge_transfer(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l406__transfer_principle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__transfer_principle.rs bytes=1268 sha256=e1cdab823021c592bfb6fc11f2689b78b27277be7fdee235d144341066c0a2a4

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TransferProfile {
    pub transferred_correctly: usize,
    pub transfer_failures: usize,
    pub natural: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransferVerdict {
    pub success_rate: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_transfer(profile: &TransferProfile) -> TransferVerdict {
    let total = (profile.transferred_correctly + profile.transfer_failures).max(1);
    let rate = profile.transferred_correctly as f64 / total as f64;

    let verdict = if rate >= 0.9 && profile.natural {
        GovernanceVerdict::Pass
    } else if rate >= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    TransferVerdict {
        success_rate: rate,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_good_transfer() {
        let p = TransferProfile {
            transferred_correctly: 19,
            transfer_failures: 1,
            natural: true,
        };
        assert_eq!(judge_transfer(&p).verdict, GovernanceVerdict::Pass);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__transfer_principle.rs
