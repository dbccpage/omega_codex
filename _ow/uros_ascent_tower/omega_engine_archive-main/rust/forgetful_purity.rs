// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l360__forgetful_purity.rs bytes=2727 sha256=25b842fa3a669666d3803f29afbc9d6c05675ea5c278b9b4cecbe86261f1e8f5
//! L360 — Forgetful Functor Purity
//!
//! **Operator:** Validates that a forgetful functor U: C → D preserves exactly
//! the claimed structure and no more.
//!
//! ```text
//! Given: source_properties, target_properties, functor_image
//! preserved = |functor_image ∩ target_properties| / |target_properties|
//! leakage = |functor_image \ target_properties| / |functor_image|
//!
//! preserved ≥ 0.95 AND leakage ≤ 0.05 → Pass
//! Otherwise proportional to defect severity
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ForgetfulProfile {
    /// Properties in the target category.
    pub target_properties: usize,
    /// Properties preserved by the functor.
    pub preserved_properties: usize,
    /// Properties that leaked through (should have been forgotten).
    pub leaked_properties: usize,
    /// Total properties in the functor image.
    pub image_size: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ForgetfulVerdict {
    pub preservation_ratio: f64,
    pub leakage_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_forgetful(profile: &ForgetfulProfile) -> ForgetfulVerdict {
    let preservation = if profile.target_properties > 0 {
        profile.preserved_properties as f64 / profile.target_properties as f64
    } else {
        1.0
    };

    let leakage = if profile.image_size > 0 {
        profile.leaked_properties as f64 / profile.image_size as f64
    } else {
        0.0
    };

    let verdict = if preservation >= 0.95 && leakage <= 0.05 {
        GovernanceVerdict::Pass
    } else if preservation >= 0.80 && leakage <= 0.20 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ForgetfulVerdict {
        preservation_ratio: preservation,
        leakage_ratio: leakage,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clean_forgetful_functor() {
        let p = ForgetfulProfile {
            target_properties: 20,
            preserved_properties: 20,
            leaked_properties: 0,
            image_size: 20,
        };
        let v = judge_forgetful(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_leaky_functor() {
        let p = ForgetfulProfile {
            target_properties: 20,
            preserved_properties: 20,
            leaked_properties: 10,
            image_size: 30,
        };
        let v = judge_forgetful(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l360__forgetful_purity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__forgetful_purity.rs bytes=2009 sha256=d0c51933d973684971a71315499fda1f05bb1f474f66bbeee4b9597f0249c215

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct ForgetfulProfile {
    pub target_properties: usize,
    pub preserved_properties: usize,
    pub leaked_properties: usize,
    pub image_size: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ForgetfulVerdict {
    pub preservation_ratio: f64,
    pub leakage_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_forgetful(profile: &ForgetfulProfile) -> ForgetfulVerdict {
    let preservation = if profile.target_properties > 0 {
        profile.preserved_properties as f64 / profile.target_properties as f64
    } else {
        1.0
    };

    let leakage = if profile.image_size > 0 {
        profile.leaked_properties as f64 / profile.image_size as f64
    } else {
        0.0
    };

    let verdict = if preservation >= 0.95 && leakage <= 0.05 {
        GovernanceVerdict::Pass
    } else if preservation >= 0.80 && leakage <= 0.20 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    ForgetfulVerdict {
        preservation_ratio: preservation,
        leakage_ratio: leakage,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clean_forgetful_functor() {
        let p = ForgetfulProfile {
            target_properties: 20,
            preserved_properties: 20,
            leaked_properties: 0,
            image_size: 20,
        };
        let v = judge_forgetful(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_leaky_functor() {
        let p = ForgetfulProfile {
            target_properties: 20,
            preserved_properties: 20,
            leaked_properties: 10,
            image_size: 30,
        };
        let v = judge_forgetful(&p);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__forgetful_purity.rs
