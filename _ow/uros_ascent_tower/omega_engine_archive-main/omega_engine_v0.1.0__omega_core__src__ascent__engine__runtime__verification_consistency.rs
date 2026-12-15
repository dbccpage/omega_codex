//! ENC-8: Verification & Consistency
//!
//! Domain: logical coherence, structural consistency, cross-domain alignment.
//!
//! Aggregates the three verification verdicts:
//! - `boundary_check::check_boundaries` → BoundaryCheckResult (H¹/H² tears)
//! - `heyting_check::check_heyting_compliance` → HeytingViolation count
//! - Lean4 bridge status (placeholder — invoked externally)
//!
//! Produces a single `VerificationSummary` for the module.

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::compiler::boundary_check::{self, BoundaryCheckResult};
use crate::compiler::heyting_check::{self, HeytingViolation};
use crate::compiler::parser::AtpModule;
use crate::compiler::symbol_table::SymbolTable;

/// Aggregated verification summary for an ATP module.
#[derive(Debug, Clone)]
pub struct VerificationSummary {
    /// Result from the boundary checker (H¹/H² tears, obstructions).
    pub boundary_result: BoundaryCheckResult,
    /// Heyting violations (intuitionistic logic violations in proofs).
    pub heyting_violations: Vec<HeytingViolation>,
    /// Number of Heyting violations.
    pub heyting_violation_count: usize,
    /// Combined verdict: Diamond only if boundary is Diamond AND no Heyting violations.
    pub combined_verdict: OmegaVerdict,
    /// Overall consistency score: 0.0 = fully broken, 1.0 = fully verified.
    pub consistency_score: f64,
}

/// Aggregate all verification checks for an ATP module.
///
/// Corresponds to ENC-8 (logical coherence, structural consistency,
/// cross-domain alignment). Central aggregator for compiler verdicts.
pub fn aggregate_verification(
    module: &AtpModule,
    symbols: &mut SymbolTable,
) -> VerificationSummary {
    // Run boundary check.
    let boundary_result = boundary_check::check_boundaries(module, symbols);

    // Run Heyting compliance check.
    let heyting_violations = heyting_check::check_heyting_compliance(module);
    let heyting_violation_count = heyting_violations.len();

    // Combined verdict: Diamond only if both checks pass.
    let combined_verdict =
        if boundary_result.verdict == OmegaVerdict::Diamond && heyting_violation_count == 0 {
            OmegaVerdict::Diamond
        } else {
            OmegaVerdict::Coal
        };

    // Consistency score: fraction of checks that pass.
    let boundary_ok = if boundary_result.h1_tears == 0 && boundary_result.h2_tears == 0 {
        1.0
    } else {
        0.0
    };
    let heyting_ok = if heyting_violation_count == 0 {
        1.0
    } else {
        0.0
    };
    // Two checks, weighted equally.
    let consistency_score = (boundary_ok + heyting_ok) / 2.0;

    VerificationSummary {
        boundary_result,
        heyting_violations,
        heyting_violation_count,
        combined_verdict,
        consistency_score,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module_diamond() {
        let module = AtpModule {
            declarations: vec![],
        };
        let mut symbols = SymbolTable::new();
        let vs = aggregate_verification(&module, &mut symbols);
        assert_eq!(vs.combined_verdict, OmegaVerdict::Diamond);
        assert_eq!(vs.consistency_score, 1.0);
    }

    #[test]
    fn test_clean_module_diamond() {
        let src = "manifold M : Dim(1) where\n  section x : M\n  proof p : bounded";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let mut symbols = SymbolTable::from_module(&module);
        let vs = aggregate_verification(&module, &mut symbols);
        assert_eq!(vs.combined_verdict, OmegaVerdict::Diamond);
        assert_eq!(vs.heyting_violation_count, 0);
    }

    #[test]
    fn test_heyting_violation_coal() {
        let src = "manifold M : Dim(1) where\n  section x : M\n  proof p : excluded middle";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let mut symbols = SymbolTable::from_module(&module);
        let vs = aggregate_verification(&module, &mut symbols);
        assert!(vs.heyting_violation_count > 0);
        assert_eq!(vs.combined_verdict, OmegaVerdict::Coal);
        assert!(vs.consistency_score < 1.0);
    }
}
