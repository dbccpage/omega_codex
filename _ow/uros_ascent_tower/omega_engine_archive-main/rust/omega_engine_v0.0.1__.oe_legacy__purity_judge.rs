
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
