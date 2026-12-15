//! CODEX-6: Cognitive / Scaffolding / Narrative (Cartographer Role)
//!
//! Evaluates how well an ATP module supports cognitive understanding.
//! Measures scaffolding quality: does the module have a clear narrative
//! arc (foundation → construction → verification)? Are declarations
//! properly scaffolded with proofs?

use crate::compiler::parser::{AtpModule, Declaration};

/// Narrative phase of a declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NarrativePhase {
    /// Setup: foundational objects (manifolds, categories).
    Foundation,
    /// Build: constructive relations (morphisms, functors, sheaves).
    Construction,
    /// Verify: proof-heavy, consistency (adjunctions, cohomology).
    Verification,
    /// Deploy: operational infrastructure (networks, deploys, tensors).
    Deployment,
}

/// Cognitive scaffolding analysis from the Cartographer perspective.
#[derive(Debug, Clone, Default)]
pub struct CognitiveScaffoldingAnalysis {
    /// Number of declarations in foundation phase.
    pub foundation_count: usize,
    /// Number of declarations in construction phase.
    pub construction_count: usize,
    /// Number of declarations in verification phase.
    pub verification_count: usize,
    /// Number of declarations in deployment phase.
    pub deployment_count: usize,
    /// Whether the narrative arc is well-ordered (foundation before construction
    /// before verification before deployment).
    pub has_ordered_narrative: bool,
    /// Scaffolding score: fraction of declarations that have at least one proof.
    pub scaffolding_score: f64,
}

fn classify_phase(decl: &Declaration) -> NarrativePhase {
    match decl {
        Declaration::Manifold(_) | Declaration::Category(_) => NarrativePhase::Foundation,
        Declaration::Morphism(_)
        | Declaration::Operator(_)
        | Declaration::Functor(_)
        | Declaration::NaturalTransformation(_)
        | Declaration::Sheaf(_)
        | Declaration::Presheaf(_)
        | Declaration::Bundle(_) => NarrativePhase::Construction,
        Declaration::Adjunction(_)
        | Declaration::Cohomology(_)
        | Declaration::Orbit(_)
        | Declaration::Topos(_)
        | Declaration::Operad(_) => NarrativePhase::Verification,
        Declaration::Network(_) | Declaration::Deploy(_) | Declaration::Tensor(_) => {
            NarrativePhase::Deployment
        }
    }
}

fn has_proof(decl: &Declaration) -> bool {
    match decl {
        Declaration::Manifold(m) => !m.proofs.is_empty(),
        Declaration::Morphism(m) => !m.proofs.is_empty(),
        Declaration::Sheaf(s) => !s.proofs.is_empty(),
        Declaration::Adjunction(_) => true, // unit + counit are proofs
        Declaration::Orbit(o) => !o.proofs.is_empty(),
        Declaration::Category(c) => !c.proofs.is_empty(),
        Declaration::Cohomology(ch) => !ch.proofs.is_empty(),
        Declaration::Operator(op) => !op.proofs.is_empty(),
        Declaration::Bundle(b) => !b.proofs.is_empty(),
        Declaration::Topos(t) => !t.proofs.is_empty(),
        Declaration::Presheaf(p) => !p.proofs.is_empty(),
        Declaration::Operad(o) => !o.proofs.is_empty(),
        Declaration::Tensor(_) => true, // disjointness proof implicit
        _ => false,
    }
}

/// Analyze cognitive scaffolding and narrative structure.
///
/// CODEX-6 (Cartographer): cognitive / scaffolding / narrative.
pub fn analyze_cognitive_scaffolding(module: &AtpModule) -> CognitiveScaffoldingAnalysis {
    let mut csa = CognitiveScaffoldingAnalysis::default();
    let mut phases: Vec<NarrativePhase> = Vec::new();
    let mut proven_count = 0usize;

    module.declarations.iter().for_each(|decl| {
        let phase = classify_phase(decl);
        match phase {
            NarrativePhase::Foundation => csa.foundation_count += 1,
            NarrativePhase::Construction => csa.construction_count += 1,
            NarrativePhase::Verification => csa.verification_count += 1,
            NarrativePhase::Deployment => csa.deployment_count += 1,
        }
        phases.push(phase);
        if has_proof(decl) {
            proven_count += 1;
        }
    });

    // Check narrative ordering: all foundation phases come before all
    // construction, which come before all verification, which come before deployment.
    let mut max_phase_seen = 0u8;
    csa.has_ordered_narrative = true;
    phases.iter().for_each(|phase| {
        let p = match phase {
            NarrativePhase::Foundation => 0,
            NarrativePhase::Construction => 1,
            NarrativePhase::Verification => 2,
            NarrativePhase::Deployment => 3,
        };
        if p < max_phase_seen {
            csa.has_ordered_narrative = false;
        }
        max_phase_seen = max_phase_seen.max(p);
    });

    csa.scaffolding_score = if module.declarations.is_empty() {
        1.0
    } else {
        proven_count as f64 / module.declarations.len() as f64
    };

    csa
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let csa = analyze_cognitive_scaffolding(&module);
        assert_eq!(csa.scaffolding_score, 1.0);
        assert!(csa.has_ordered_narrative);
    }

    #[test]
    fn test_ordered_narrative() {
        let src = "\
            manifold M : Dim(1) where\n  section x : M\n  proof p : ok\n\
            morphism f : M -> N where\n  f(x) = g(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let csa = analyze_cognitive_scaffolding(&module);
        assert!(csa.has_ordered_narrative);
        assert_eq!(csa.foundation_count, 1);
        assert_eq!(csa.construction_count, 1);
    }
}
