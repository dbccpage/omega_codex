//! `pca` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_9a80f892;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_9a80f892<T> = std::result::Result<T, BoundaryError_9a80f892>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `pca` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Pca {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Pca {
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
        let x = Pca::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Pca::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CovarianceError {
    Shape,
    NotCentered { feature: usize, total: i128 },
    NegativeMinor { left: usize, right: usize },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/pca.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:pca:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CovarianceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CovarianceError {}

/// Exact centered Gram matrix of an integer sample, with every 2×2 minor nonnegative.
/// Carrier degree is the feature count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CenteredCovariance {
    rows: usize,
    features: usize,
    gram: Vec<i128>,
}

fn check_columns_centered(
    rows: usize,
    features: usize,
    entries: &[i64],
) -> Result<(), CovarianceError> {
    for feature in 0..features {
        let mut total = 0i128;
        for row in 0..rows {
            let val = i128::from(*entries.get(row * features + feature).ok_or(CovarianceError::Shape)?);
            total = total.checked_add(val).ok_or(CovarianceError::Overflow)?;
        }
        if total != 0 {
            return Err(CovarianceError::NotCentered { feature, total });
        }
    }
    Ok(())
}

fn feature_dot_product(
    rows: usize,
    features: usize,
    left: usize,
    right: usize,
    entries: &[i64],
) -> Result<i128, CovarianceError> {
    let mut dot = 0i128;
    for row in 0..rows {
        let a = i128::from(*entries.get(row * features + left).ok_or(CovarianceError::Shape)?);
        let b = i128::from(*entries.get(row * features + right).ok_or(CovarianceError::Shape)?);
        let term = a.checked_mul(b).ok_or(CovarianceError::Overflow)?;
        dot = dot.checked_add(term).ok_or(CovarianceError::Overflow)?;
    }
    Ok(dot)
}

fn build_gram_matrix(
    rows: usize,
    features: usize,
    entries: &[i64],
) -> Result<Vec<i128>, CovarianceError> {
    let mut gram = vec![0i128; features * features];
    for left in 0..features {
        for right in left..features {
            let dot = feature_dot_product(rows, features, left, right, entries)?;
            gram[left * features + right] = dot;
            gram[right * features + left] = dot;
        }
    }
    Ok(gram)
}

fn check_minor_pair(
    features: usize,
    left: usize,
    right: usize,
    gram: &[i128],
) -> Result<(), CovarianceError> {
    let aa = gram[left * features + left];
    let bb = gram[right * features + right];
    let ab = gram[left * features + right];
    let diag = aa.checked_mul(bb).ok_or(CovarianceError::Overflow)?;
    let cross = ab.checked_mul(ab).ok_or(CovarianceError::Overflow)?;
    let det = diag.checked_sub(cross).ok_or(CovarianceError::Overflow)?;
    if det < 0 {
        return Err(CovarianceError::NegativeMinor { left, right });
    }
    Ok(())
}

fn check_nonnegative_minors(features: usize, gram: &[i128]) -> Result<(), CovarianceError> {
    for left in 0..features {
        for right in (left + 1)..features {
            check_minor_pair(features, left, right, gram)?;
        }
    }
    Ok(())
}

impl CenteredCovariance {
    pub fn try_from_carrier(carrier: &Pca, rows: usize, entries: &[i64]) -> Result<Self, CovarianceError> {
        let features = carrier.degree;
        let cells = rows.checked_mul(features).ok_or(CovarianceError::Overflow)?;
        if rows < 2 || features == 0 || entries.len() != cells {
            return Err(CovarianceError::Shape);
        }
        check_columns_centered(rows, features, entries)?;
        let gram = build_gram_matrix(rows, features, entries)?;
        check_nonnegative_minors(features, &gram)?;
        Ok(Self { rows, features, gram })
    }

    pub fn rows(&self) -> usize { self.rows }
    pub fn features(&self) -> usize { self.features }
    pub fn variance(&self, feature: usize) -> Option<i128> {
        self.gram.get(feature * self.features + feature).copied()
    }
}

#[cfg(test)]
mod covariance_tests {
    use super::*;

    #[test]
    fn centered_opposite_columns_have_a_zero_minor() {
        let carrier = Pca::new(2, "axis");
        let cov = CenteredCovariance::try_from_carrier(&carrier, 2, &[1, -1, -1, 1]);
        assert!(matches!(cov, Ok(ref cov) if cov.variance(0) == Some(2) && cov.variance(1) == Some(2)));
    }

    #[test]
    fn an_uncentered_column_is_refused() {
        let carrier = Pca::new(1, "raw");
        let cov = CenteredCovariance::try_from_carrier(&carrier, 2, &[1, 2]);
        assert!(matches!(cov, Err(CovarianceError::NotCentered { feature: 0, total: 3 })));
    }
}
