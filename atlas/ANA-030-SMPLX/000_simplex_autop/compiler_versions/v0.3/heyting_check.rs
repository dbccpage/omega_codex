//! --- yaml
//! title: heyting_check
//! file_name: heyting_check.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/compiler/heyting_check.rs
//! status: Diamond
//! invariance_level: Tier 1
//! logic_system: Intuitionistic (Heyting) Logic
//! substrate: Rust
//! description: >
//!   Compiler phase enforcing Heyting algebra rules in proof statements.
//!   Rejects any generated code relying on the Law of Excluded Middle (LEM)
//!   or Double Negation Elimination (DNE), ensuring undecidability is handled
//!   as a first-class return type.
//!
//!   This phase scans proof statement text for classical logic patterns and
//!   emits BoundaryObservation fractures (H² tears) when violations are found.
//!   It integrates with the existing boundary_check pipeline.
//! ---

use super::parser::{AtpModule, Declaration};

pub use crate::ascent::algebra::lambdas::l241::heyting_algebra::*;

// ---------------------------------------------------------------------------
// Module-level Check
// ---------------------------------------------------------------------------

/// Check an entire ATP module for Heyting algebra violations.
///
/// Scans all proof statements across all declarations for patterns
/// that rely on classical logic (LEM, DNE, classical axioms).
///
/// Returns a list of all violations found. An empty list means
/// the module is intuitionistically clean.
pub fn check_heyting_compliance(module: &AtpModule) -> Vec<HeytingViolation> {
    let mut violations = Vec::new();

    for decl in &module.declarations {
        let (name, proofs, span) = match decl {
            Declaration::Manifold(m) => (m.name.as_str(), &m.proofs, &m.span),
            Declaration::Morphism(m) => (m.name.as_str(), &m.proofs, &m.span),
            Declaration::Sheaf(s) => (s.name.as_str(), &s.proofs, &s.span),
            Declaration::Orbit(o) => (o.name.as_str(), &o.proofs, &o.span),
            Declaration::Category(c) => (c.name.as_str(), &c.proofs, &c.span),
            Declaration::Operad(o) => (o.name.as_str(), &o.proofs, &o.span),
            Declaration::Bundle(b) => (b.name.as_str(), &b.proofs, &b.span),
            Declaration::Topos(t) => (t.name.as_str(), &t.proofs, &t.span),
            Declaration::Presheaf(p) => (p.name.as_str(), &p.proofs, &p.span),
            Declaration::Cohomology(ch) => (ch.name.as_str(), &ch.proofs, &ch.span),
            Declaration::Operator(op) => (op.name.as_str(), &op.proofs, &op.span),
            // Adjunctions have unit/counit proofs — check those
            Declaration::Adjunction(a) => {
                let v1 = scan_proof_statement(&a.name, &a.unit.name, &a.unit.statement, &a.span);
                let v2 =
                    scan_proof_statement(&a.name, &a.counit.name, &a.counit.statement, &a.span);
                violations.extend(v1);
                violations.extend(v2);
                continue;
            }
            // Tensor disjointness proofs
            Declaration::Tensor(t) => {
                let v = scan_proof_statement(
                    &t.name,
                    &t.disjointness_proof.name,
                    &t.disjointness_proof.statement,
                    &t.span,
                );
                violations.extend(v);
                continue;
            }
            // These don't carry proof blocks
            Declaration::Functor(_)
            | Declaration::NaturalTransformation(_)
            | Declaration::Network(_)
            | Declaration::Deploy(_) => continue,
        };

        for proof in proofs {
            let v = scan_proof_statement(name, &proof.name, &proof.statement, span);
            violations.extend(v);
        }
    }

    violations
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    fn check_source(source: &str) -> Vec<HeytingViolation> {
        let tokens = tokenize(source);
        let module = parse(&tokens).expect("parse failed");
        check_heyting_compliance(&module)
    }

    #[test]
    fn test_clean_proof_passes() {
        let violations =
            check_source("manifold M : Dim(1) where\n  section x : M\n  proof p : forall n, n = n");
        assert!(
            violations.is_empty(),
            "Clean proof should pass: {:?}",
            violations
        );
    }

    #[test]
    fn test_lem_rejected() {
        let violations = check_source(
            "manifold M : Dim(1) where\n  section x : M\n  proof p : P | not P excluded middle",
        );
        assert!(!violations.is_empty(), "LEM should be rejected");
        assert_eq!(violations[0].violation, ViolationType::LawOfExcludedMiddle);
    }

    #[test]
    fn test_dne_rejected() {
        let violations = check_source(
            "manifold M : Dim(1) where\n  section x : M\n  proof p : not not P implies P double negation",
        );
        assert!(!violations.is_empty(), "DNE should be rejected");
        assert_eq!(
            violations[0].violation,
            ViolationType::DoubleNegationElimination
        );
    }

    #[test]
    fn test_classical_axiom_rejected() {
        // Classical.em contains a dot which the ATP parser interprets as accessor.
        // Test the scan logic directly.
        let violations =
            scan_proof_statement("M", "p", "Using Classical.em to derive result", &(0..10));
        assert!(
            !violations.is_empty(),
            "Classical axioms should be rejected"
        );
        assert!(violations
            .iter()
            .any(|v| v.violation == ViolationType::ClassicalAxiomUsage));
    }

    #[test]
    fn test_decidability_proof_accepted() {
        // If the proof itself is named "decidability_of_eq", it's proving decidability
        let violations = check_source(
            "manifold M : Dim(1) where\n  section x : M\n  proof decidability_of_eq : Decidable",
        );
        assert!(
            violations.is_empty(),
            "Decidability proofs should be accepted: {:?}",
            violations
        );
    }

    #[test]
    fn test_unproven_decidability_rejected() {
        let violations = check_source(
            "manifold M : Dim(1) where\n  section x : M\n  proof p : Decidable applied to all",
        );
        assert!(
            !violations.is_empty(),
            "Unproven decidability should be rejected"
        );
        assert!(violations
            .iter()
            .any(|v| v.violation == ViolationType::UnprovenDecidability));
    }

    #[test]
    fn test_morphism_proof_checked() {
        let violations = check_source(
            "morphism f : A -> B where\n  f(x) = g(x)\n  proof p : byContradiction we have result",
        );
        assert!(!violations.is_empty(), "Morphism proofs should be checked");
        assert_eq!(
            violations[0].violation,
            ViolationType::DoubleNegationElimination
        );
    }

    #[test]
    fn test_multiple_violations_detected() {
        let violations = check_source(
            "manifold M : Dim(1) where\n  section x : M\n  proof p1 : excluded middle applies\n  proof p2 : double negation result",
        );
        assert!(
            violations.len() >= 2,
            "Should detect violations in multiple proofs, found: {}",
            violations.len()
        );
    }

    #[test]
    fn test_adjunction_proofs_checked() {
        // Adjunction unit/counit are special proof forms.
        // Use scan_proof_statement directly to test the scanning logic
        // without relying on complex parser interactions.
        let v1 = scan_proof_statement("TestAdj", "unit", "excluded middle proof here", &(0..10));
        let v2 = scan_proof_statement("TestAdj", "counit", "double negation proof here", &(0..10));
        assert!(!v1.is_empty(), "Unit proof LEM should be caught");
        assert!(!v2.is_empty(), "Counit proof DNE should be caught");
    }

    #[test]
    fn test_clean_sheaf_passes() {
        let violations = check_source(
            "sheaf Stack(T) where\n  section empty : Stack(T)\n  proof inverse : forall t s, pop(push(t, s)) = (t, s)",
        );
        assert!(
            violations.is_empty(),
            "Clean sheaf proof should pass: {:?}",
            violations
        );
    }

    #[test]
    fn test_lem_or_not_pattern_detected() {
        let violations = scan_proof_statement("M", "p", "we use or_not to decide", &(0..10));
        assert!(
            !violations.is_empty(),
            "or_not pattern should be detected as LEM"
        );
        assert_eq!(violations[0].violation, ViolationType::LawOfExcludedMiddle);
    }

    #[test]
    fn test_dne_raa_pattern_detected() {
        let violations = scan_proof_statement("M", "p", "apply raa to derive result", &(0..10));
        assert!(
            !violations.is_empty(),
            "raa (reductio ad absurdum) should be detected as DNE"
        );
        assert_eq!(
            violations[0].violation,
            ViolationType::DoubleNegationElimination
        );
    }

    #[test]
    fn test_tensor_disjointness_proof_classical_rejected() {
        let violations = scan_proof_statement(
            "parallel",
            "disjoint",
            "excluded middle applied to disjointness",
            &(0..10),
        );
        assert!(
            !violations.is_empty(),
            "Tensor disjointness proof with classical logic should be rejected"
        );
        assert_eq!(violations[0].violation, ViolationType::LawOfExcludedMiddle);
    }
}
