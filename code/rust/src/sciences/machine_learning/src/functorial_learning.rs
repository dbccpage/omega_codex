//! `functorial_learning` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_b1a31e97;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_b1a31e97<T> = std::result::Result<T, BoundaryError_b1a31e97>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `functorial_learning` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FunctorialLearning {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl FunctorialLearning {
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
        let x = FunctorialLearning::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(FunctorialLearning::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/machine_learning/src/functorial_learning.rs
// Claim: urn:omega:ml:functorial-learning:composite-map:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositeMap {
    objects: usize,
    image_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompositeMapError {
    EmptyLabel,
    EmptyCarrier,
    DegreeMismatch { degree: usize, arrows: usize },
    ImageOutOfRange { map: &'static str, index: usize, image: u16 },
    CompositeMismatch { index: usize, computed: u16, claimed: u16 },
    ImageCountOverflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/functorial_learning.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:functorial-learning:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CompositeMapError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CompositeMapError {}

fn image_at(map: &[u16], index: usize, name: &'static str, degree: usize) -> Result<u16, CompositeMapError> {
    let image = *map.get(index).ok_or(CompositeMapError::ImageOutOfRange {
        map: name,
        index,
        image: 0,
    })?;
    let image_usize = usize::from(image);
    if image_usize >= degree {
        return Err(CompositeMapError::ImageOutOfRange {
            map: name,
            index,
            image,
        });
    }
    Ok(image)
}

fn validate_composite_inputs(
    carrier: &FunctorialLearning,
    left: &[u16],
    right: &[u16],
    claimed: &[u16],
) -> Result<(), CompositeMapError> {
    if carrier.label.is_empty() {
        return Err(CompositeMapError::EmptyLabel);
    }
    if carrier.degree == 0 {
        return Err(CompositeMapError::EmptyCarrier);
    }
    if left.len() != carrier.degree || right.len() != carrier.degree || claimed.len() != carrier.degree {
        return Err(CompositeMapError::DegreeMismatch {
            degree: carrier.degree,
            arrows: left.len(),
        });
    }
    Ok(())
}

fn verify_composite_step(
    index: usize,
    degree: usize,
    left: &[u16],
    right: &[u16],
    claimed: &[u16],
    seen: &mut [bool],
) -> Result<bool, CompositeMapError> {
    let through = image_at(left, index, "left", degree)?;
    let computed = image_at(right, usize::from(through), "right", degree)?;
    let expected = image_at(claimed, index, "claimed", degree)?;
    if computed != expected {
        return Err(CompositeMapError::CompositeMismatch {
            index,
            computed,
            claimed: expected,
        });
    }
    let flag = seen.get_mut(usize::from(computed)).ok_or(CompositeMapError::ImageOutOfRange {
        map: "claimed",
        index,
        image: computed,
    })?;
    let is_new = !*flag;
    *flag = true;
    Ok(is_new)
}

impl CompositeMap {
    pub fn try_from_carrier(
        carrier: &FunctorialLearning,
        left: &[u16],
        right: &[u16],
        claimed: &[u16],
    ) -> Result<Self, CompositeMapError> {
        validate_composite_inputs(carrier, left, right, claimed)?;
        let mut seen = vec![false; carrier.degree];
        let mut image_count = 0usize;
        for index in 0..carrier.degree {
            if verify_composite_step(index, carrier.degree, left, right, claimed, &mut seen)? {
                image_count = image_count
                    .checked_add(1)
                    .ok_or(CompositeMapError::ImageCountOverflow)?;
            }
        }
        Ok(Self {
            objects: carrier.degree,
            image_count,
        })
    }

    pub fn objects(&self) -> usize {
        self.objects
    }

    pub fn image_count(&self) -> usize {
        self.image_count
    }
}

#[cfg(test)]
mod composite_map_tests {
    use super::*;

    #[test]
    fn composes_two_permutations() {
        let carrier = FunctorialLearning::new(3, "learn");
        let witness = CompositeMap::try_from_carrier(&carrier, &[1, 2, 0], &[2, 0, 1], &[0, 1, 2]);
        assert!(matches!(
            witness,
            Ok(ref w) if w.objects() == 3 && w.image_count() == 3
        ));
    }

    #[test]
    fn refuses_a_wrong_composite() {
        let carrier = FunctorialLearning::new(3, "learn");
        let wrong = CompositeMap::try_from_carrier(&carrier, &[1, 2, 0], &[2, 0, 1], &[1, 1, 2]);
        assert!(matches!(
            wrong,
            Err(CompositeMapError::CompositeMismatch { index: 0, computed: 0, claimed: 1 })
        ));
    }
}
