//! # Complexity — Unified Module Complexity Analysis
//!
//! Single-pass complexity analysis of an ATP module across three dimensions:
//!
//! 1. **Time/Space** (CODEX-2 Analyst): equation/proof counts (time proxy),
//!    unique types (space proxy), max type depth, proof/equation ratio.
//!
//! 2. **Information** (ENC-5): Shannon entropy of declaration-kind distribution,
//!    Kolmogorov complexity proxy (serialized byte length / declarations).
//!
//! 3. **Representational**: declaration diversity (how many distinct kinds used).
//!
//! This file consolidates `complexity_time_space.rs` and `information_complexity.rs`
//! into a single primitive with one traversal. Those files are retained as
//! re-exports for backward compatibility.

use crate::compiler::parser::{AtpModule, Declaration};
use std::collections::{HashMap, HashSet};

// ─── Unified result ──────────────────────────────────────────────────

/// Unified complexity profile of an ATP module.
///
/// One struct, one analysis pass, all dimensions.
#[derive(Debug, Clone, Default)]
pub struct ModuleComplexity {
    // — Time / Space —
    /// Total equations across all declarations (processing work).
    pub total_equations: usize,
    /// Total proofs across all declarations.
    pub total_proofs: usize,
    /// Time proxy: equations + proofs.
    pub time_proxy: usize,
    /// Number of unique type names (memory footprint).
    pub space_proxy: usize,
    /// Proof-to-equation ratio (verification overhead).
    pub proof_equation_ratio: f64,
    /// Maximum nesting depth of type parameters.
    pub max_type_depth: usize,

    // — Information —
    /// Total number of declarations.
    pub declaration_count: usize,
    /// Shannon entropy (bits) of declaration-kind distribution.
    pub declaration_entropy: f64,
    /// Count of declarations per kind.
    pub kind_distribution: HashMap<String, usize>,
    /// Proof density: total proofs / declarations.
    pub proof_density: f64,
    /// Kolmogorov complexity proxy: serialized bytes / declarations.
    pub kolmogorov_proxy: f64,
    /// Total byte length of serialized module.
    pub serialized_bytes: usize,

    // — Representational —
    /// Number of distinct declaration kinds used.
    pub representational_diversity: usize,
}

// ─── Helpers ─────────────────────────────────────────────────────────

/// Shannon entropy (in bits) of a distribution.
fn shannon_entropy(counts: &[usize], total: usize) -> f64 {
    if total == 0 {
        return 0.0;
    }
    let total_f = total as f64;
    counts
        .iter()
        .filter(|&&c| c > 0)
        .map(|&c| {
            let p = c as f64 / total_f;
            -p * p.log2()
        })
        .sum()
}

/// Compute the nesting depth of a TypeExpr.
fn type_depth(ty: &crate::compiler::parser::TypeExpr) -> usize {
    let kids = ty.children();
    if kids.is_empty() {
        1
    } else {
        1 + kids.iter().map(|k| type_depth(k)).max().unwrap_or(0)
    }
}

/// Classify a declaration into its kind name.
fn decl_kind(decl: &Declaration) -> &'static str {
    match decl {
        Declaration::Manifold(_) => "manifold",
        Declaration::Morphism(_) => "morphism",
        Declaration::Sheaf(_) => "sheaf",
        Declaration::Adjunction(_) => "adjunction",
        Declaration::Tensor(_) => "tensor",
        Declaration::Orbit(_) => "orbit",
        Declaration::Functor(_) => "functor",
        Declaration::NaturalTransformation(_) => "natural_transformation",
        Declaration::Category(_) => "category",
        Declaration::Network(_) => "network",
        Declaration::Deploy(_) => "deploy",
        Declaration::Operad(_) => "operad",
        Declaration::Bundle(_) => "bundle",
        Declaration::Topos(_) => "topos",
        Declaration::Presheaf(_) => "presheaf",
        Declaration::Cohomology(_) => "cohomology",
        Declaration::Operator(_) => "operator",
    }
}

// ─── Single-pass analysis ────────────────────────────────────────────

/// Analyze the complexity of an ATP module in a single pass.
///
/// Covers all three dimensions: time/space (CODEX-2), information (ENC-5),
/// and representational diversity. Replaces the separate `analyze_complexity`
/// functions that previously lived in `complexity_time_space.rs` and
/// `information_complexity.rs`.
pub fn analyze_complexity(module: &AtpModule) -> ModuleComplexity {
    let mut mc = ModuleComplexity::default();
    mc.declaration_count = module.declarations.len();

    let mut types = HashSet::new();

    module.declarations.iter().for_each(|decl| {
        // Kind distribution (information dimension)
        let kind = decl_kind(decl);
        *mc.kind_distribution.entry(kind.to_string()).or_insert(0) += 1;

        // Per-declaration traversal (unified)
        match decl {
            Declaration::Manifold(m) => {
                types.insert(m.name.clone());
                mc.total_proofs += m.proofs.len();
            }
            Declaration::Morphism(m) => {
                types.insert(m.source.base_name().to_string());
                types.insert(m.target.base_name().to_string());
                mc.total_equations += m.equations.len();
                mc.total_proofs += m.proofs.len();
                mc.max_type_depth = mc
                    .max_type_depth
                    .max(type_depth(&m.source))
                    .max(type_depth(&m.target));
            }
            Declaration::Sheaf(s) => {
                types.insert(s.name.clone());
                mc.total_proofs += s.proofs.len();
            }
            Declaration::Adjunction(a) => {
                types.insert(a.left.source.base_name().to_string());
                types.insert(a.left.target.base_name().to_string());
                mc.total_proofs += 2; // unit + counit
            }
            Declaration::Orbit(o) => {
                types.insert(o.source.base_name().to_string());
                types.insert(o.target.base_name().to_string());
                mc.total_equations += o.equations.len();
                mc.total_proofs += o.proofs.len();
            }
            Declaration::Functor(f) => {
                types.insert(f.source_cat.clone());
                types.insert(f.target_cat.clone());
            }
            Declaration::Category(c) => {
                c.objects.iter().for_each(|obj| {
                    types.insert(obj.clone());
                });
                mc.total_proofs += c.proofs.len();
            }
            Declaration::Operator(op) => {
                mc.total_equations += op.equations.len();
                mc.total_proofs += op.proofs.len();
            }
            Declaration::Cohomology(ch) => {
                mc.total_equations += ch.equations.len();
                mc.total_proofs += ch.proofs.len();
            }
            Declaration::Bundle(b) => {
                mc.total_proofs += b.proofs.len();
            }
            Declaration::Topos(t) => {
                mc.total_proofs += t.proofs.len();
            }
            Declaration::Presheaf(p) => {
                mc.total_proofs += p.proofs.len();
            }
            Declaration::Operad(o) => {
                mc.total_proofs += o.proofs.len();
            }
            Declaration::Tensor(_) => {
                mc.total_proofs += 1;
            }
            Declaration::NaturalTransformation(_) => {}
            Declaration::Network(_) => {}
            Declaration::Deploy(_) => {}
        }
    });

    // Derived metrics
    mc.space_proxy = types.len();
    mc.time_proxy = mc.total_equations + mc.total_proofs;
    mc.representational_diversity = mc.kind_distribution.len();

    mc.proof_equation_ratio = if mc.total_equations > 0 {
        mc.total_proofs as f64 / mc.total_equations as f64
    } else if mc.total_proofs > 0 {
        f64::INFINITY
    } else {
        0.0
    };

    mc.proof_density = if mc.declaration_count > 0 {
        mc.total_proofs as f64 / mc.declaration_count as f64
    } else {
        0.0
    };

    // Shannon entropy
    let counts: Vec<usize> = mc.kind_distribution.values().copied().collect();
    mc.declaration_entropy = shannon_entropy(&counts, mc.declaration_count);

    // Kolmogorov proxy
    let serialized = serde_json::to_string(module).unwrap_or_default();
    mc.serialized_bytes = serialized.len();
    mc.kolmogorov_proxy = if mc.declaration_count > 0 {
        mc.serialized_bytes as f64 / mc.declaration_count as f64
    } else {
        0.0
    };

    mc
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
        let mc = analyze_complexity(&module);
        assert_eq!(mc.declaration_count, 0);
        assert_eq!(mc.time_proxy, 0);
        assert_eq!(mc.representational_diversity, 0);
        assert_eq!(mc.declaration_entropy, 0.0);
    }

    #[test]
    fn test_morphism_with_equations() {
        let src = "morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let mc = analyze_complexity(&module);
        assert_eq!(mc.representational_diversity, 1);
        assert!(mc.time_proxy >= 2); // 1 equation + 1 proof
        assert_eq!(mc.declaration_count, 1);
        // Single kind → entropy = 0
        assert!((mc.declaration_entropy - 0.0).abs() < 1e-9);
    }

    #[test]
    fn test_mixed_kinds_positive_entropy() {
        let src = "\
            manifold A : Dim(2) where\n  section x : A\n  proof p : ok\n\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let mc = analyze_complexity(&module);
        assert_eq!(mc.declaration_count, 2);
        assert!(mc.declaration_entropy > 0.0);
        assert!(mc.kolmogorov_proxy > 0.0);
        assert_eq!(mc.representational_diversity, 2);
    }
}
