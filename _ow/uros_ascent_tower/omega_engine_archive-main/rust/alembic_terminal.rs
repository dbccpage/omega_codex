// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l400__alembic_terminal.rs bytes=2919 sha256=437ba7804e447ad5648314e32ac017892b3401f5b4d32868bd2e1685bd36611f
//! L400 — Alembic Terminal
//!
//! **Operator:** Terminal object of Tier 12 — the distillation that distills distillation.
//!
//! The Alembic Terminal is the unique morphism from every Alembic lambda
//! to a final attractor. It is the "distillation of distillation" — the
//! meta-operator that evaluates whether the entire Tier 12 engine is
//! functioning correctly.
//!
//! ```text
//! For each Alembic lambda λ_i, there exists a unique morphism
//!   !: λ_i → L400
//! such that L400 computes the purity of the entire distillation process.
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

/// Summary statistics from all Alembic lambdas.
#[derive(Debug, Clone)]
pub struct AlembicSummary {
    /// Total Alembic lambdas evaluated.
    pub total_lambdas: usize,
    /// Number that passed their individual judgments.
    pub pass_count: usize,
    /// Number that warned.
    pub warn_count: usize,
    /// Number that halted.
    pub halt_count: usize,
    /// Overall distillation efficiency (geomean of individual efficiencies).
    pub overall_efficiency: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlembicTerminalVerdict {
    pub pass_ratio: f64,
    pub overall_efficiency: f64,
    pub tier_healthy: bool,
    pub verdict: GovernanceVerdict,
}

/// Terminal morphism: judge the health of the entire Alembic tier.
pub fn judge_alembic_terminal(summary: &AlembicSummary) -> AlembicTerminalVerdict {
    let total = summary.total_lambdas.max(1);
    let pass_ratio = summary.pass_count as f64 / total as f64;
    let halt_ratio = summary.halt_count as f64 / total as f64;
    let tier_healthy = halt_ratio == 0.0 && pass_ratio >= 0.8;

    let verdict = if tier_healthy && summary.overall_efficiency >= 0.85 {
        GovernanceVerdict::Pass
    } else if halt_ratio <= 0.1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AlembicTerminalVerdict {
        pass_ratio,
        overall_efficiency: summary.overall_efficiency,
        tier_healthy,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_healthy_tier() {
        let s = AlembicSummary {
            total_lambdas: 50,
            pass_count: 45,
            warn_count: 5,
            halt_count: 0,
            overall_efficiency: 0.92,
        };
        assert_eq!(judge_alembic_terminal(&s).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_failing_tier() {
        let s = AlembicSummary {
            total_lambdas: 50,
            pass_count: 20,
            warn_count: 10,
            halt_count: 20,
            overall_efficiency: 0.3,
        };
        assert_eq!(judge_alembic_terminal(&s).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l400__alembic_terminal.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__alembic_terminal.rs bytes=1986 sha256=f239f94dee451908a45310908b98932d15be4c97b845df87605bd75ff17bdb71

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct AlembicSummary {
    pub total_lambdas: usize,
    pub pass_count: usize,
    pub warn_count: usize,
    pub halt_count: usize,
    pub overall_efficiency: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlembicTerminalVerdict {
    pub pass_ratio: f64,
    pub overall_efficiency: f64,
    pub tier_healthy: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_alembic_terminal(summary: &AlembicSummary) -> AlembicTerminalVerdict {
    let total = summary.total_lambdas.max(1);
    let pass_ratio = summary.pass_count as f64 / total as f64;
    let halt_ratio = summary.halt_count as f64 / total as f64;
    let tier_healthy = halt_ratio == 0.0 && pass_ratio >= 0.8;

    let verdict = if tier_healthy && summary.overall_efficiency >= 0.85 {
        GovernanceVerdict::Pass
    } else if halt_ratio <= 0.1 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    AlembicTerminalVerdict {
        pass_ratio,
        overall_efficiency: summary.overall_efficiency,
        tier_healthy,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_healthy_tier() {
        let s = AlembicSummary {
            total_lambdas: 50,
            pass_count: 45,
            warn_count: 5,
            halt_count: 0,
            overall_efficiency: 0.92,
        };
        assert_eq!(judge_alembic_terminal(&s).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_failing_tier() {
        let s = AlembicSummary {
            total_lambdas: 50,
            pass_count: 20,
            warn_count: 10,
            halt_count: 20,
            overall_efficiency: 0.3,
        };
        assert_eq!(judge_alembic_terminal(&s).verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__alembic_terminal.rs
