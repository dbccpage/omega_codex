//! L383 — Emergence Detector Judge
//!
//! **Operator:** Tests if a composite system has properties not predictable
//! from its parts alone.
//!
//! ```text
//! emergence = H(whole) - Σ H(parts) - I(parts; parts)
//! If emergence > ε → the whole is more than the sum of its parts.
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct EmergenceProfile {
    /// Entropy of the composite system.
    pub whole_entropy: f64,
    /// Sum of individual part entropies.
    pub parts_entropy_sum: f64,
    /// Mutual information between parts.
    pub mutual_information: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EmergenceVerdict {
    /// Emergence measure (positive = emergent, negative = reductive).
    pub emergence: f64,
    pub is_emergent: bool,
    pub verdict: GovernanceVerdict,
}

pub fn judge_emergence(profile: &EmergenceProfile) -> EmergenceVerdict {
    let emergence = profile.whole_entropy - profile.parts_entropy_sum + profile.mutual_information;
    let is_emergent = emergence > 0.1;

    // Emergence is informational: we Pass if we can detect it clearly
    let verdict = if emergence.abs() < 0.1 {
        GovernanceVerdict::Pass // Reductive — no surprise
    } else if emergence > 0.0 {
        GovernanceVerdict::Warn // Emergent properties — needs attention
    } else {
        GovernanceVerdict::Halt // Negative emergence — something is wrong
    };

    EmergenceVerdict {
        emergence,
        is_emergent,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_reductive() {
        let p = EmergenceProfile {
            whole_entropy: 5.0,
            parts_entropy_sum: 5.0,
            mutual_information: 0.0,
        };
        assert_eq!(judge_emergence(&p).verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_emergent() {
        let p = EmergenceProfile {
            whole_entropy: 10.0,
            parts_entropy_sum: 5.0,
            mutual_information: 2.0,
        };
        let v = judge_emergence(&p);
        assert!(v.is_emergent);
        assert_eq!(v.verdict, GovernanceVerdict::Warn);
    }
}
