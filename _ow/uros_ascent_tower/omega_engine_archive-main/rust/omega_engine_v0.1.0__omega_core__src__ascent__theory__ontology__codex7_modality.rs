//! CODEX-7: Modality — Necessity, Possibility (Cartographer Role)
//!
//! Analyzes modal structure of an ATP module. In the AutoP framework,
//! modality manifests as:
//! - Necessity (□): proofs, invariant properties, preservation statements.
//! - Possibility (◇): existential sections, orbit existence, deploy targets.
//!
//! Computes the modal balance (necessity vs possibility) of a module.

use crate::compiler::parser::{AtpModule, Declaration};

/// A modal assertion.
#[derive(Debug, Clone)]
pub struct ModalAssertion {
    /// Owning declaration name.
    pub declaration_name: String,
    /// Kind: "necessity" or "possibility".
    pub modality: ModalKind,
    /// Source of the modal assertion (proof label, section name, etc.).
    pub source: String,
}

/// Modal kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModalKind {
    /// □ — must hold in all contexts.
    Necessity,
    /// ◇ — exists in some context.
    Possibility,
}

/// Modal analysis from the Cartographer perspective.
#[derive(Debug, Clone, Default)]
pub struct ModalityAnalysis {
    /// Total necessity assertions (proofs, invariants).
    pub necessity_count: usize,
    /// Total possibility assertions (sections, existential constructs).
    pub possibility_count: usize,
    /// Modal balance: necessity / (necessity + possibility). 1.0 = all necessary, 0.0 = all possible.
    pub modal_balance: f64,
    /// Detailed modal assertions.
    pub assertions: Vec<ModalAssertion>,
}

/// Analyze the modal structure of an ATP module.
///
/// CODEX-7 (Cartographer): modality (necessity, possibility).
pub fn analyze_modality(module: &AtpModule) -> ModalityAnalysis {
    let mut ma = ModalityAnalysis::default();

    module.declarations.iter().for_each(|decl| {
        match decl {
            Declaration::Manifold(m) => {
                // Sections are possibility (existence).
                m.sections.iter().for_each(|sec| {
                    ma.possibility_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: m.name.clone(),
                        modality: ModalKind::Possibility,
                        source: format!("section:{}", sec.name),
                    });
                });
                // Proofs are necessity (must hold).
                m.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: m.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Morphism(m) => {
                m.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: m.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Sheaf(s) => {
                s.sections.iter().for_each(|sec| {
                    ma.possibility_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: s.name.clone(),
                        modality: ModalKind::Possibility,
                        source: format!("section:{}", sec.name),
                    });
                });
                s.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: s.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Adjunction(a) => {
                // Unit and counit are necessity.
                ma.necessity_count += 2;
                ma.assertions.push(ModalAssertion {
                    declaration_name: a.name.clone(),
                    modality: ModalKind::Necessity,
                    source: "unit".into(),
                });
                ma.assertions.push(ModalAssertion {
                    declaration_name: a.name.clone(),
                    modality: ModalKind::Necessity,
                    source: "counit".into(),
                });
            }
            Declaration::Orbit(o) => {
                // Orbit existence is possibility; orbit proofs are necessity.
                ma.possibility_count += 1;
                ma.assertions.push(ModalAssertion {
                    declaration_name: o.name.clone(),
                    modality: ModalKind::Possibility,
                    source: "orbit_existence".into(),
                });
                o.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: o.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Category(c) => {
                c.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: c.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Deploy(d) => {
                // Deploy is possibility (can deploy morphism).
                ma.possibility_count += 1;
                ma.assertions.push(ModalAssertion {
                    declaration_name: d.morphism.clone(),
                    modality: ModalKind::Possibility,
                    source: format!("deploy_to:{}", d.target_node),
                });
            }
            _ => {}
        }
    });

    let total = ma.necessity_count + ma.possibility_count;
    ma.modal_balance = if total > 0 {
        ma.necessity_count as f64 / total as f64
    } else {
        0.5 // perfectly balanced (vacuous)
    };

    ma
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
        let ma = analyze_modality(&module);
        assert_eq!(ma.necessity_count, 0);
        assert_eq!(ma.modal_balance, 0.5);
    }

    #[test]
    fn test_manifold_sections_and_proofs() {
        let src = "manifold M : Dim(2) where\n  section x : M\n  proof p : bounded";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let ma = analyze_modality(&module);
        assert_eq!(ma.possibility_count, 1); // section
        assert_eq!(ma.necessity_count, 1); // proof
        assert!((ma.modal_balance - 0.5).abs() < 1e-9);
    }
}
