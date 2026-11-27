//! Counts drawn from a finite-report cover classification.

use engine_category_theory::finite_report_descent::{CoverClassification, DescentOutcome};

/// Counts drawn from a cover classification.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DescentSummary {
    pub matching_families: usize,
    pub no_global_extension: usize,
    pub unique: usize,
    pub ambiguous: usize,
}

pub fn summarize_descent(classification: &CoverClassification) -> DescentSummary {
    let mut summary = DescentSummary {
        matching_families: classification.matching_fibers.len(),
        ..DescentSummary::default()
    };
    for fiber in &classification.matching_fibers {
        match fiber.outcome() {
            DescentOutcome::NoGlobalExtension => summary.no_global_extension += 1,
            DescentOutcome::Unique { .. } => summary.unique += 1,
            DescentOutcome::Ambiguous { .. } => summary.ambiguous += 1,
        }
    }
    summary
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DescentPartitionError {
    Overflow,
    Partition { classified: usize, matching_families: usize },
}

impl std::fmt::Display for DescentPartitionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Overflow => write!(formatter, "descent census overflowed"),
            Self::Partition {
                classified,
                matching_families,
            } => write!(
                formatter,
                "classified fibers {classified} disagree with matching families {matching_families}"
            ),
        }
    }
}

impl std::error::Error for DescentPartitionError {}

/// `no_global_extension + unique + ambiguous = matching_families`.
pub fn certify_partition(summary: &DescentSummary) -> Result<usize, DescentPartitionError> {
    let classified = summary
        .no_global_extension
        .checked_add(summary.unique)
        .and_then(|count| count.checked_add(summary.ambiguous))
        .ok_or(DescentPartitionError::Overflow)?;
    if classified != summary.matching_families {
        return Err(DescentPartitionError::Partition {
            classified,
            matching_families: summary.matching_families,
        });
    }
    Ok(classified)
}

/// Summarize a cover and refuse a census that does not partition the matching families.
pub fn summarize_descent_checked(
    classification: &CoverClassification,
) -> Result<DescentSummary, DescentPartitionError> {
    let summary = summarize_descent(classification);
    certify_partition(&summary)?;
    Ok(summary)
}

// Origin: code/rust/src/engine/engine_sheaf_theory/src/empirical_presheaf/descent.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:descent:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod partition_tests {
    use super::*;
    use engine_category_theory::finite_report_descent::DescentFiber;

    fn taken(result: Result<DescentSummary, DescentPartitionError>) -> DescentSummary {
        result.map_or_else(|_| loop { assert!(false); }, |value| value)
    }

    #[test]
    fn the_three_outcomes_partition_the_matching_families() {
        let classification = CoverClassification {
            target: 1,
            cover: vec![1],
            matching_fibers: vec![
                DescentFiber {
                    local_sections: vec![0],
                    global_sections: vec![],
                },
                DescentFiber {
                    local_sections: vec![1],
                    global_sections: vec![1],
                },
                DescentFiber {
                    local_sections: vec![2],
                    global_sections: vec![2, 3],
                },
            ],
            is_separated: false,
            has_existence: false,
            is_sheaf_cover: false,
        };
        let summary = taken(summarize_descent_checked(&classification));
        assert_eq!(summary.matching_families, 3);
        assert_eq!(summary.no_global_extension, 1);
        assert_eq!(summary.unique, 1);
        assert_eq!(summary.ambiguous, 1);
        assert_eq!(
            summary.no_global_extension + summary.unique + summary.ambiguous,
            summary.matching_families
        );
    }
}
