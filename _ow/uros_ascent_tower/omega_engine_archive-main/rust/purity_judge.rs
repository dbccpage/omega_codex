// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l301__purity_judge.rs bytes=6371 sha256=e787c4dd9c5a6c96ce4164bb624336dc600b37a01e74184c40be373a386cdcfd
//! L301 — Primitive Purity Judge
//!
//! **Operator:** Kolmogorov complexity ratio of a lambda's dependency set.
//!
//! A lambda is "pure" if its dependencies stay within its own tier or
//! immediately adjacent tiers. Cross-tier contamination indicates that the
//! lambda is mixing unrelated primitives — an H¹ tear waiting to happen.
//!
//! ```text
//! K(λ) = |deps(λ) ∩ foreign_tier| / |deps(λ)|
//!
//! K ≤ 0.15 → Pass       (clean primitive)
//! K ≤ 0.30 → Warn       (moderate cross-tier coupling)
//! K >  0.30 → Halt       (primitive impurity — decompose)
//! ```
//!
//! This is a **JUDGE** morphism: it takes tower state and returns a verdict.

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// A lambda's dependency footprint for purity analysis.
#[derive(Debug, Clone)]
pub struct LambdaFootprint {
    /// The lambda being judged.
    pub lambda_id: u32,
    /// The tier this lambda belongs to.
    pub home_tier: u32,
    /// All dependency lambda IDs with their tiers.
    pub dependencies: Vec<(u32, u32)>, // (lambda_id, tier)
}

/// Result of a purity judgment.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PurityVerdict {
    /// The lambda that was judged.
    pub lambda_id: u32,
    /// Kolmogorov purity ratio K ∈ [0, 1].
    /// 0 = perfectly pure, 1 = all dependencies foreign.
    pub k_ratio: f64,
    /// Number of foreign-tier dependencies.
    pub foreign_count: usize,
    /// Total dependency count.
    pub total_deps: usize,
    /// The verdict.
    pub verdict: GovernanceVerdict,
    /// Foreign tier IDs that cause contamination.
    pub contaminating_tiers: Vec<u32>,
}

/// Universal verdict type for all governance judges.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum GovernanceVerdict {
    /// Computation may proceed — invariant satisfied.
    Pass,
    /// Advisory warning — invariant weakly violated.
    Warn,
    /// Computation must halt — invariant critically violated.
    Halt,
}

// ============================================================================
// Operator
// ============================================================================

/// Compute the primitive purity ratio for a lambda.
///
/// This is the core JUDGE operator:
/// ```text
/// purity: LambdaFootprint → PurityVerdict
/// ```
///
/// Adjacent tiers (home_tier ± 1) are considered "near" and weighted at 0.5.
/// All other tiers are fully foreign (weight 1.0).
pub fn judge_purity(footprint: &LambdaFootprint) -> PurityVerdict {
    let total_deps = footprint.dependencies.len();

    if total_deps == 0 {
        return PurityVerdict {
            lambda_id: footprint.lambda_id,
            k_ratio: 0.0,
            foreign_count: 0,
            total_deps: 0,
            verdict: GovernanceVerdict::Pass,
            contaminating_tiers: Vec::new(),
        };
    }

    let home = footprint.home_tier;
    let mut foreign_weight = 0.0;
    let mut foreign_count = 0usize;
    let mut contaminating: Vec<u32> = Vec::new();

    for &(_dep_id, dep_tier) in &footprint.dependencies {
        if dep_tier == home {
            // Same tier — pure
            continue;
        }

        let distance = (dep_tier as i64 - home as i64).unsigned_abs() as u32;

        if distance == 1 {
            // Adjacent tier — half weight
            foreign_weight += 0.5;
        } else {
            // Distant tier — full weight
            foreign_weight += 1.0;
        }

        foreign_count += 1;
        if !contaminating.contains(&dep_tier) {
            contaminating.push(dep_tier);
        }
    }

    let k_ratio = foreign_weight / total_deps as f64;
    let k_ratio = k_ratio.clamp(0.0, 1.0);

    let verdict = if k_ratio <= 0.15 {
        GovernanceVerdict::Pass
    } else if k_ratio <= 0.30 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    contaminating.sort_unstable();

    PurityVerdict {
        lambda_id: footprint.lambda_id,
        k_ratio,
        foreign_count,
        total_deps,
        verdict,
        contaminating_tiers: contaminating,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pure_lambda_passes() {
        let footprint = LambdaFootprint {
            lambda_id: 28,
            home_tier: 3,
            dependencies: vec![(21, 3), (22, 3), (25, 3)],
        };
        let v = judge_purity(&footprint);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert!((v.k_ratio - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_adjacent_tier_half_weight() {
        let footprint = LambdaFootprint {
            lambda_id: 50,
            home_tier: 4,
            dependencies: vec![(40, 3), (41, 3), (42, 4), (43, 4)],
        };
        let v = judge_purity(&footprint);
        // 2 adjacent deps at 0.5 weight each = 1.0 / 4 = 0.25
        assert!((v.k_ratio - 0.25).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Warn);
    }

    #[test]
    fn test_distant_tier_contamination_halts() {
        let footprint = LambdaFootprint {
            lambda_id: 100,
            home_tier: 8,
            dependencies: vec![(1, 1), (2, 1), (3, 1)],
        };
        let v = judge_purity(&footprint);
        // All 3 deps are tier 1 (distance 7) → full weight → k = 1.0
        assert!((v.k_ratio - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
        assert!(v.contaminating_tiers.contains(&1));
    }

    #[test]
    fn test_no_deps_passes() {
        let footprint = LambdaFootprint {
            lambda_id: 420,
            home_tier: 16,
            dependencies: vec![],
        };
        let v = judge_purity(&footprint);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert_eq!(v.total_deps, 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l301__purity_judge.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__purity_judge.rs bytes=3827 sha256=161d4e71681d5360aa637eb8c62b7cda13ca932dd987a5e783c04eddc4d13909

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct LambdaFootprint {
    pub lambda_id: u32,
    pub home_tier: u32,
    pub dependencies: Vec<(u32, u32)>, // (lambda_id, tier)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PurityVerdict {
    pub lambda_id: u32,
    pub k_ratio: f64,
    pub foreign_count: usize,
    pub total_deps: usize,
    pub verdict: GovernanceVerdict,
    pub contaminating_tiers: Vec<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum GovernanceVerdict {
    Pass,
    Warn,
    Halt,
}

pub fn judge_purity(footprint: &LambdaFootprint) -> PurityVerdict {
    let total_deps = footprint.dependencies.len();

    if total_deps == 0 {
        return PurityVerdict {
            lambda_id: footprint.lambda_id,
            k_ratio: 0.0,
            foreign_count: 0,
            total_deps: 0,
            verdict: GovernanceVerdict::Pass,
            contaminating_tiers: Vec::new(),
        };
    }

    let home = footprint.home_tier;
    let mut foreign_weight = 0.0;
    let mut foreign_count = 0usize;
    let mut contaminating: Vec<u32> = Vec::new();

    for &(_dep_id, dep_tier) in &footprint.dependencies {
        if dep_tier == home {
            continue;
        }

        let distance = (dep_tier as i64 - home as i64).unsigned_abs() as u32;

        if distance == 1 {
            foreign_weight += 0.5;
        } else {
            foreign_weight += 1.0;
        }

        foreign_count += 1;
        if !contaminating.contains(&dep_tier) {
            contaminating.push(dep_tier);
        }
    }

    let k_ratio = foreign_weight / total_deps as f64;
    let k_ratio = k_ratio.clamp(0.0, 1.0);

    let verdict = if k_ratio <= 0.15 {
        GovernanceVerdict::Pass
    } else if k_ratio <= 0.30 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    contaminating.sort_unstable();

    PurityVerdict {
        lambda_id: footprint.lambda_id,
        k_ratio,
        foreign_count,
        total_deps,
        verdict,
        contaminating_tiers: contaminating,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pure_lambda_passes() {
        let footprint = LambdaFootprint {
            lambda_id: 28,
            home_tier: 3,
            dependencies: vec![(21, 3), (22, 3), (25, 3)],
        };
        let v = judge_purity(&footprint);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert!((v.k_ratio - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_adjacent_tier_half_weight() {
        let footprint = LambdaFootprint {
            lambda_id: 50,
            home_tier: 4,
            dependencies: vec![(40, 3), (41, 3), (42, 4), (43, 4)],
        };
        let v = judge_purity(&footprint);
        assert!((v.k_ratio - 0.25).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Warn);
    }

    #[test]
    fn test_distant_tier_contamination_halts() {
        let footprint = LambdaFootprint {
            lambda_id: 100,
            home_tier: 8,
            dependencies: vec![(1, 1), (2, 1), (3, 1)],
        };
        let v = judge_purity(&footprint);
        assert!((v.k_ratio - 1.0).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
        assert!(v.contaminating_tiers.contains(&1));
    }

    #[test]
    fn test_no_deps_passes() {
        let footprint = LambdaFootprint {
            lambda_id: 420,
            home_tier: 16,
            dependencies: vec![],
        };
        let v = judge_purity(&footprint);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
        assert_eq!(v.total_deps, 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__purity_judge.rs
