//! `nmr_spectroscopy` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_0208d7a8;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_0208d7a8<T> = std::result::Result<T, BoundaryError_0208d7a8>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `nmr_spectroscopy` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct NmrSpectroscopy {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl NmrSpectroscopy {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = NmrSpectroscopy::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(NmrSpectroscopy::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/chemistry/src/nmr_spectroscopy.rs
// Claim: urn:omega:chemistry:nmr:binomial-multiplet:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinomialMultiplet {
    intensities: Vec<u128>,
    power_of_two: u128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BinomialMultipletError {
    EmptyLabel,
    DegreeTooLarge { degree: usize },
    BinomialOverflow { k: u32 },
    SumMismatch { sum: u128, power_of_two: u128 },
}

// Origin: code/rust/src/sciences/chemistry/src/nmr_spectroscopy.rs
// Claim: urn:omega:crates_rs:omega-chemistry:nmr-spectroscopy:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BinomialMultipletError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BinomialMultipletError {}

fn binomial(n: u32, k: u32) -> Result<u128, BinomialMultipletError> {
    let k = k.min(n - k);
    let mut value = 1u128;
    for step in 1..=k {
        value = value
            .checked_mul(u128::from(n - k + step))
            .ok_or(BinomialMultipletError::BinomialOverflow { k })?;
        if value % u128::from(step) != 0 {
            return Err(BinomialMultipletError::BinomialOverflow { k });
        }
        value /= u128::from(step);
    }
    Ok(value)
}

impl BinomialMultiplet {
    pub fn try_from_carrier(carrier: &NmrSpectroscopy) -> Result<Self, BinomialMultipletError> {
        if carrier.label.is_empty() {
            return Err(BinomialMultipletError::EmptyLabel);
        }
        let Some(n) = u32::try_from(carrier.degree).ok().filter(|n| *n <= 32) else {
            return Err(BinomialMultipletError::DegreeTooLarge { degree: carrier.degree });
        };
        let mut intensities = Vec::new();
        let mut sum = 0u128;
        for k in 0..=n {
            let term = binomial(n, k)?;
            sum = sum.checked_add(term).ok_or(BinomialMultipletError::BinomialOverflow { k })?;
            intensities.push(term);
        }
        let power_of_two = 1u128.checked_shl(n).ok_or(BinomialMultipletError::DegreeTooLarge {
            degree: carrier.degree,
        })?;
        if sum != power_of_two {
            return Err(BinomialMultipletError::SumMismatch { sum, power_of_two });
        }
        Ok(Self { intensities, power_of_two })
    }

    pub fn power_of_two(&self) -> u128 { self.power_of_two }
    pub fn intensities(&self) -> &[u128] { &self.intensities }
}

#[cfg(test)]
mod binomial_multiplet_tests {
    use super::*;

    #[test]
    fn n_plus_one_rule_sums_to_a_power_of_two() {
        let carrier = NmrSpectroscopy::new(3, "ch");
        let multiplet = BinomialMultiplet::try_from_carrier(&carrier);
        assert!(matches!(
            multiplet,
            Ok(ref m) if m.intensities() == [1, 3, 3, 1] && m.power_of_two() == 8
        ));
    }

    #[test]
    fn refuses_an_unbounded_neighbor_count() {
        let carrier = NmrSpectroscopy::new(40, "wide");
        let multiplet = BinomialMultiplet::try_from_carrier(&carrier);
        assert!(matches!(multiplet, Err(BinomialMultipletError::DegreeTooLarge { degree: 40 })));
    }
}
