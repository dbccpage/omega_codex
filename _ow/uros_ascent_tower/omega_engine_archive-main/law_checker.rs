//! Generic Algebraic Law Checker — cross-cutting validation harness.
//!
//! Provides a uniform trait for declaring named laws over any algebraic
//! subject, and a batch runner that produces law reports.
//! Replaces ad-hoc `validate_*_laws` functions with composable law objects.

// ─── Core trait ──────────────────────────────────────────────

/// A single named algebraic law over subject type `S`.
///
/// Each law is a pure predicate: given a subject, does the law hold?
/// The name is used for reporting.
pub trait AlgebraicLaw<S> {
    /// Human-readable name of this law.
    fn name(&self) -> &'static str;

    /// Check whether the law holds for the given subject.
    fn check(&self, subject: &S) -> bool;
}

// ─── Report ──────────────────────────────────────────────────

/// Result of checking a single law.
#[derive(Debug, Clone, PartialEq)]
pub struct LawReport {
    pub law: &'static str,
    pub passed: bool,
}

/// Check all laws against a subject and collect reports.
pub fn check_all_laws<S>(subject: &S, laws: &[&dyn AlgebraicLaw<S>]) -> Vec<LawReport> {
    laws.iter()
        .map(|law| LawReport {
            law: law.name(),
            passed: law.check(subject),
        })
        .collect()
}

/// Returns true only if every law in the batch passes.
pub fn all_laws_hold<S>(subject: &S, laws: &[&dyn AlgebraicLaw<S>]) -> bool {
    laws.iter().all(|law| law.check(subject))
}

/// Returns the names of all failing laws.
pub fn failing_laws<S>(subject: &S, laws: &[&dyn AlgebraicLaw<S>]) -> Vec<&'static str> {
    laws.iter()
        .filter(|law| !law.check(subject))
        .map(|law| law.name())
        .collect()
}

// ─── Tests ───────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    // Subject: a simple pair of i64s
    struct Pair(i64, i64);

    // Law: sum is positive
    struct SumPositive;
    impl AlgebraicLaw<Pair> for SumPositive {
        fn name(&self) -> &'static str {
            "sum_positive"
        }
        fn check(&self, s: &Pair) -> bool {
            s.0 + s.1 > 0
        }
    }

    // Law: product is non-negative
    struct ProductNonNeg;
    impl AlgebraicLaw<Pair> for ProductNonNeg {
        fn name(&self) -> &'static str {
            "product_non_negative"
        }
        fn check(&self, s: &Pair) -> bool {
            s.0 * s.1 >= 0
        }
    }

    // Law: always fails
    struct AlwaysFails;
    impl AlgebraicLaw<Pair> for AlwaysFails {
        fn name(&self) -> &'static str {
            "always_fails"
        }
        fn check(&self, _s: &Pair) -> bool {
            false
        }
    }

    #[test]
    fn check_all_laws_all_pass() {
        let subject = Pair(3, 5);
        let laws: Vec<&dyn AlgebraicLaw<Pair>> = vec![&SumPositive, &ProductNonNeg];
        let reports = check_all_laws(&subject, &laws);
        assert_eq!(reports.len(), 2);
        assert!(reports.iter().all(|r| r.passed));
    }

    #[test]
    fn check_all_laws_mixed_results() {
        let subject = Pair(3, -5);
        let laws: Vec<&dyn AlgebraicLaw<Pair>> = vec![&SumPositive, &ProductNonNeg];
        let reports = check_all_laws(&subject, &laws);
        // 3 + -5 = -2, not positive → fails
        assert!(!reports[0].passed);
        // 3 * -5 = -15, negative → fails
        assert!(!reports[1].passed);
    }

    #[test]
    fn all_laws_hold_returns_false_when_any_fails() {
        let subject = Pair(3, 5);
        let laws: Vec<&dyn AlgebraicLaw<Pair>> = vec![&SumPositive, &AlwaysFails];
        assert!(!all_laws_hold(&subject, &laws));
    }

    #[test]
    fn all_laws_hold_returns_true_when_all_pass() {
        let subject = Pair(3, 5);
        let laws: Vec<&dyn AlgebraicLaw<Pair>> = vec![&SumPositive, &ProductNonNeg];
        assert!(all_laws_hold(&subject, &laws));
    }

    #[test]
    fn failing_laws_returns_only_failures() {
        let subject = Pair(3, 5);
        let laws: Vec<&dyn AlgebraicLaw<Pair>> = vec![&SumPositive, &AlwaysFails, &ProductNonNeg];
        let failures = failing_laws(&subject, &laws);
        assert_eq!(failures, vec!["always_fails"]);
    }

    #[test]
    fn failing_laws_returns_empty_when_all_pass() {
        let subject = Pair(3, 5);
        let laws: Vec<&dyn AlgebraicLaw<Pair>> = vec![&SumPositive, &ProductNonNeg];
        let failures = failing_laws(&subject, &laws);
        assert!(failures.is_empty());
    }

    #[test]
    fn law_report_eq_and_debug() {
        let r1 = LawReport {
            law: "test",
            passed: true,
        };
        let r2 = r1.clone();
        assert_eq!(r1, r2);
        assert!(format!("{:?}", r1).contains("test"));
    }
}
