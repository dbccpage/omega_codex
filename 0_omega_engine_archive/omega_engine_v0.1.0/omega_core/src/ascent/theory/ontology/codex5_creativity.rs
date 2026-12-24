//! CODEX-5: Creativity / Generation (Cartographer Role)
//!
//! Measures the creative potential of an ATP module — how many novel
//! constructions or structural patterns are present. Detects unusual
//! declaration combinations, high-arity compositions, and generative
//! patterns (orbits feeding back, adjunctions creating dualities).

use crate::compiler::parser::{AtpModule, Declaration};

/// Creativity analysis from the Cartographer perspective.
#[derive(Debug, Clone, Default)]
pub struct CreativityAnalysis {
    /// Number of generative patterns detected.
    pub generative_pattern_count: usize,
    /// Number of feedback loops (orbits with source == target).
    pub feedback_loop_count: usize,
    /// Number of duality generators (adjunctions).
    pub duality_generator_count: usize,
    /// Number of structural rewrite seeds (operads).
    pub rewrite_seed_count: usize,
    /// Novelty score: ratio of uncommon constructs to total declarations.
    pub novelty_score: f64,
    /// Whether the module has generative potential.
    pub has_generative_potential: bool,
}

/// Analyze the creative/generative potential of an ATP module.
///
/// CODEX-5 (Cartographer): creativity / generation.
pub fn analyze_creativity(module: &AtpModule) -> CreativityAnalysis {
    let mut ca = CreativityAnalysis::default();
    let mut uncommon_count = 0usize;

    module.declarations.iter().for_each(|decl| match decl {
        Declaration::Orbit(o) => {
            ca.generative_pattern_count += 1;
            if o.source.base_name() == o.target.base_name() {
                ca.feedback_loop_count += 1;
            }
        }
        Declaration::Adjunction(_) => {
            ca.duality_generator_count += 1;
            ca.generative_pattern_count += 1;
        }
        Declaration::Operad(_) => {
            ca.rewrite_seed_count += 1;
            ca.generative_pattern_count += 1;
            uncommon_count += 1;
        }
        Declaration::NaturalTransformation(_) => {
            ca.generative_pattern_count += 1;
            uncommon_count += 1;
        }
        Declaration::Topos(_) => uncommon_count += 1,
        Declaration::Cohomology(_) => uncommon_count += 1,
        _ => {}
    });

    ca.novelty_score = if module.declarations.is_empty() {
        0.0
    } else {
        uncommon_count as f64 / module.declarations.len() as f64
    };

    ca.has_generative_potential = ca.generative_pattern_count > 0;
    ca
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let ca = analyze_creativity(&module);
        assert!(!ca.has_generative_potential);
        assert_eq!(ca.novelty_score, 0.0);
    }

    #[test]
    fn test_orbit_generative() {
        use crate::compiler::lexer::tokenize;
        use crate::compiler::parser::parse;
        let src = "orbit feedback : A -> A where\n  feedback(x) = step(x)\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let ca = analyze_creativity(&module);
        assert!(ca.has_generative_potential);
        assert_eq!(ca.feedback_loop_count, 1);
    }
}
