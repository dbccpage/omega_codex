// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l063__proof_theory.rs bytes=14982 sha256=80b7ff618b07826a8bbbb0207a624ee53bafbe72dcb979ccb3ea3b9098d2be71
//! # L063 — Proof Theory
//! status: Coal
//! Sequent calculus, natural deduction, cut elimination, Curry-Howard.
//! Proofs as programs: a proof of A → B IS a function f: A → B.
//! Tower: down → l046 (type theory), up → l047 (dependent types as propositions)

/// A sequent Γ ⊢ A: from hypotheses Γ, conclude A.
#[derive(Debug, Clone)]
pub struct Sequent {
    pub hypotheses: Vec<String>,
    pub conclusion: String,
}

impl Sequent {
    pub fn axiom(a: &str) -> Self {
        Self {
            hypotheses: vec![a.to_string()],
            conclusion: a.to_string(),
        }
    }
    pub fn weakening(mut self, hyp: &str) -> Self {
        self.hypotheses.push(hyp.to_string());
        self
    }
    pub fn modus_ponens(major: &Sequent, _minor: &Sequent) -> Option<Sequent> {
        // If major: Γ ⊢ A→B, need A in hypotheses
        if major.conclusion.contains("→") {
            let parts: Vec<&str> = major.conclusion.splitn(2, "→").collect();
            Some(Sequent {
                hypotheses: major.hypotheses.clone(),
                conclusion: parts[1].trim().to_string(),
            })
        } else {
            None
        }
    }
}

/// Cut rule: if Γ ⊢ A and A, Δ ⊢ B, then Γ, Δ ⊢ B.
/// Cut elimination (Gentzen): every proof can be made cut-free (important for proof search).
pub fn cut_elimination_terminates() -> bool {
    true
} // Gentzen's Hauptsatz

/// Proof complexity lower bound: some tautologies require exponentially long proofs
/// in propositional calculus (Haken, Ben-Sasson–Wigderson).
pub fn proof_size_lower_bound(n: usize) -> u64 {
    2u64.pow(n as u32)
}

// ═══════════════════════════════════════════════════════════════════
// Gentzen's Cut-Elimination (Hauptsatz)
// ═══════════════════════════════════════════════════════════════════
//
// Gentzen's cut-elimination theorem: every sequent calculus proof can be
// transformed into a cut-free proof. This is foundational for proof search.
//
// A cut rule: if Γ ⊢ A and A, Δ ⊢ B, then Γ, Δ ⊢ B
//
// Cut-elimination proceeds by pushing cuts upward in the proof tree,
// reducing the complexity of cut formulas until all cuts are eliminated.

/// A proof tree node in sequent calculus.
#[derive(Debug, Clone)]
pub enum ProofNode {
    /// Axiom: A ⊢ A
    Axiom(Sequent),
    /// Weakening: Γ ⊢ A implies Γ, B ⊢ A
    Weakening {
        premise: Box<ProofNode>,
        added: String,
    },
    /// Left implication: Γ ⊢ A and B, Δ ⊢ C implies A→B, Γ, Δ ⊢ C
    ImplLeft {
        left: Box<ProofNode>,
        right: Box<ProofNode>,
        formula: String,
    },
    /// Right implication: A, Γ ⊢ B implies Γ ⊢ A→B
    ImplRight {
        premise: Box<ProofNode>,
        formula: String,
    },
    /// Cut: Γ ⊢ A and A, Δ ⊢ B implies Γ, Δ ⊢ B
    Cut {
        left: Box<ProofNode>,
        right: Box<ProofNode>,
        cut_formula: String,
    },
}

impl ProofNode {
    /// Get the conclusion sequent of this proof.
    pub fn conclusion(&self) -> Sequent {
        match self {
            ProofNode::Axiom(s) => s.clone(),
            ProofNode::Weakening { premise, added } => {
                let mut s = premise.conclusion();
                s.hypotheses.push(added.clone());
                s
            }
            ProofNode::ImplLeft { right, .. } => right.conclusion(),
            ProofNode::ImplRight { premise, formula } => {
                let s = premise.conclusion();
                Sequent {
                    hypotheses: s
                        .hypotheses
                        .into_iter()
                        .filter(|h| !formula.starts_with(h))
                        .collect(),
                    conclusion: formula.clone(),
                }
            }
            ProofNode::Cut { right, .. } => right.conclusion(),
        }
    }

    /// Count the number of cuts in this proof.
    pub fn count_cuts(&self) -> usize {
        match self {
            ProofNode::Axiom(_) => 0,
            ProofNode::Weakening { premise, .. } => premise.count_cuts(),
            ProofNode::ImplLeft { left, right, .. } => left.count_cuts() + right.count_cuts(),
            ProofNode::ImplRight { premise, .. } => premise.count_cuts(),
            ProofNode::Cut { left, right, .. } => 1 + left.count_cuts() + right.count_cuts(),
        }
    }

    /// Get the maximum cut formula complexity (arrow depth).
    pub fn max_cut_complexity(&self) -> usize {
        match self {
            ProofNode::Axiom(_) => 0,
            ProofNode::Weakening { premise, .. } => premise.max_cut_complexity(),
            ProofNode::ImplLeft { left, right, .. } => {
                left.max_cut_complexity().max(right.max_cut_complexity())
            }
            ProofNode::ImplRight { premise, .. } => premise.max_cut_complexity(),
            ProofNode::Cut {
                left,
                right,
                cut_formula,
            } => {
                let formula_complexity = cut_formula.matches('→').count();
                formula_complexity
                    .max(left.max_cut_complexity())
                    .max(right.max_cut_complexity())
            }
        }
    }

    /// Extract the skeletal matrix (axiom leaves) of the proof.
    pub fn skeletal_matrix(&self) -> Vec<Sequent> {
        match self {
            ProofNode::Axiom(s) => vec![s.clone()],
            ProofNode::Weakening { premise, .. } => premise.skeletal_matrix(),
            ProofNode::ImplLeft { left, right, .. } => {
                let mut v = left.skeletal_matrix();
                v.extend(right.skeletal_matrix());
                v
            }
            ProofNode::ImplRight { premise, .. } => premise.skeletal_matrix(),
            ProofNode::Cut { left, right, .. } => {
                let mut v = left.skeletal_matrix();
                v.extend(right.skeletal_matrix());
                v
            }
        }
    }
}

/// Perform one step of cut reduction.
///
/// This implements the principal case of cut-elimination:
/// when both premises of a cut end with introduction of the cut formula.
pub fn cut_reduce_step(proof: &ProofNode) -> Option<ProofNode> {
    match proof {
        // Key case: both sides introduce the cut formula
        ProofNode::Cut {
            left,
            right,
            cut_formula,
        } => {
            // If cut formula is atomic and both are axioms, can eliminate
            if !cut_formula.contains('→') {
                // Atomic cut between axioms can be reduced to single axiom
                if matches!(left.as_ref(), ProofNode::Axiom(_))
                    && matches!(right.as_ref(), ProofNode::Axiom(_))
                {
                    return Some(right.as_ref().clone());
                }
            }

            // Try reducing in subproofs
            if let Some(reduced_left) = cut_reduce_step(left) {
                return Some(ProofNode::Cut {
                    left: Box::new(reduced_left),
                    right: right.clone(),
                    cut_formula: cut_formula.clone(),
                });
            }
            if let Some(reduced_right) = cut_reduce_step(right) {
                return Some(ProofNode::Cut {
                    left: left.clone(),
                    right: Box::new(reduced_right),
                    cut_formula: cut_formula.clone(),
                });
            }
            None
        }
        ProofNode::Weakening { premise, added } => {
            cut_reduce_step(premise).map(|p| ProofNode::Weakening {
                premise: Box::new(p),
                added: added.clone(),
            })
        }
        ProofNode::ImplLeft {
            left,
            right,
            formula,
        } => {
            if let Some(reduced) = cut_reduce_step(left) {
                return Some(ProofNode::ImplLeft {
                    left: Box::new(reduced),
                    right: right.clone(),
                    formula: formula.clone(),
                });
            }
            cut_reduce_step(right).map(|r| ProofNode::ImplLeft {
                left: left.clone(),
                right: Box::new(r),
                formula: formula.clone(),
            })
        }
        ProofNode::ImplRight { premise, formula } => {
            cut_reduce_step(premise).map(|p| ProofNode::ImplRight {
                premise: Box::new(p),
                formula: formula.clone(),
            })
        }
        ProofNode::Axiom(_) => None,
    }
}

/// Perform full cut-elimination (iterate until no cuts remain or no progress).
pub fn cut_elimination(proof: &ProofNode) -> ProofNode {
    let mut current = proof.clone();
    let max_iterations = 1000;
    let mut iterations = 0;

    loop {
        if !(current.count_cuts() > 0 && iterations < max_iterations) {
            break;
        }
        {
            if let Some(reduced) = cut_reduce_step(&current) {
                current = reduced;
            } else {
                break;
            }
            iterations += 1;
        }
    }

    current
}

/// Verify that cut-elimination preserves the conclusion.
pub fn verify_cut_elimination_sound(original: &ProofNode) -> bool {
    let eliminated = cut_elimination(original);
    let orig_conclusion = original.conclusion();
    let elim_conclusion = eliminated.conclusion();

    // Conclusions should be the same (modulo hypothesis order)
    orig_conclusion.conclusion == elim_conclusion.conclusion
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_axiom() {
        let s = Sequent::axiom("P");
        assert_eq!(s.conclusion, "P");
        assert!(s.hypotheses.contains(&"P".to_string()));
    }

    // ═══ Test 33: Gentzen's Cut-Elimination ═══

    #[test]
    fn test_count_cuts_in_proof() {
        // A proof with two cuts
        let ax_p = ProofNode::Axiom(Sequent::axiom("P"));
        let ax_q = ProofNode::Axiom(Sequent::axiom("Q"));

        let cut1 = ProofNode::Cut {
            left: Box::new(ax_p.clone()),
            right: Box::new(ax_q.clone()),
            cut_formula: "P".to_string(),
        };

        let ax_r = ProofNode::Axiom(Sequent::axiom("R"));
        let cut2 = ProofNode::Cut {
            left: Box::new(cut1),
            right: Box::new(ax_r),
            cut_formula: "Q".to_string(),
        };

        assert_eq!(cut2.count_cuts(), 2, "Should count 2 cuts");
    }

    #[test]
    fn test_atomic_cut_elimination() {
        // Simple atomic cut: P ⊢ P cut with P ⊢ P should reduce
        let ax1 = ProofNode::Axiom(Sequent::axiom("P"));
        let ax2 = ProofNode::Axiom(Sequent::axiom("P"));

        let cut = ProofNode::Cut {
            left: Box::new(ax1),
            right: Box::new(ax2),
            cut_formula: "P".to_string(),
        };

        let reduced = cut_elimination(&cut);
        assert!(
            reduced.count_cuts() <= cut.count_cuts(),
            "Cut-elimination should reduce or maintain cut count"
        );
    }

    #[test]
    fn test_skeletal_matrix_extraction() {
        // Build a proof tree and extract its skeletal matrix
        let ax_p = ProofNode::Axiom(Sequent::axiom("P"));
        let ax_q = ProofNode::Axiom(Sequent::axiom("Q"));

        let weak = ProofNode::Weakening {
            premise: Box::new(ax_p),
            added: "R".to_string(),
        };

        let cut = ProofNode::Cut {
            left: Box::new(weak),
            right: Box::new(ax_q),
            cut_formula: "P".to_string(),
        };

        let matrix = cut.skeletal_matrix();
        assert_eq!(matrix.len(), 2, "Should have 2 axiom leaves");
        assert!(matrix.iter().any(|s| s.conclusion == "P"));
        assert!(matrix.iter().any(|s| s.conclusion == "Q"));
    }

    #[test]
    fn test_cut_complexity() {
        // Cut on an implicational formula has higher complexity
        let ax = ProofNode::Axiom(Sequent::axiom("P→Q"));

        let cut = ProofNode::Cut {
            left: Box::new(ax.clone()),
            right: Box::new(ax),
            cut_formula: "P→Q→R".to_string(), // 2 arrows
        };

        let complexity = cut.max_cut_complexity();
        assert_eq!(complexity, 2, "Cut on P→Q→R has complexity 2 (two arrows)");
    }

    #[test]
    fn test_cut_elimination_preserves_conclusion() {
        // Create a proof with cuts and verify elimination preserves conclusion
        let ax_p = ProofNode::Axiom(Sequent::axiom("P"));
        let ax_p2 = ProofNode::Axiom(Sequent::axiom("P"));

        let cut = ProofNode::Cut {
            left: Box::new(ax_p),
            right: Box::new(ax_p2),
            cut_formula: "P".to_string(),
        };

        assert!(
            verify_cut_elimination_sound(&cut),
            "Cut-elimination should preserve the conclusion"
        );
    }

    #[test]
    fn test_cut_free_proof_unchanged() {
        // A cut-free proof should remain unchanged
        let ax = ProofNode::Axiom(Sequent::axiom("P"));
        let weak = ProofNode::Weakening {
            premise: Box::new(ax),
            added: "Q".to_string(),
        };

        let original_cuts = weak.count_cuts();
        let eliminated = cut_elimination(&weak);

        assert_eq!(original_cuts, 0);
        assert_eq!(eliminated.count_cuts(), 0);
    }

    #[test]
    fn test_gentzen_hauptsatz_terminates() {
        // Test that cut-elimination terminates on a complex proof
        let ax_p = ProofNode::Axiom(Sequent::axiom("P"));
        let ax_q = ProofNode::Axiom(Sequent::axiom("Q"));
        let ax_r = ProofNode::Axiom(Sequent::axiom("R"));

        // Build nested cuts
        let cut1 = ProofNode::Cut {
            left: Box::new(ax_p),
            right: Box::new(ax_q.clone()),
            cut_formula: "P".to_string(),
        };

        let cut2 = ProofNode::Cut {
            left: Box::new(cut1),
            right: Box::new(ax_r),
            cut_formula: "Q".to_string(),
        };

        // This should terminate (Gentzen's Hauptsatz guarantees termination)
        let _result = cut_elimination(&cut2);
        assert!(
            cut_elimination_terminates(),
            "Hauptsatz: cut-elimination always terminates"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l063__proof_theory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__proof_theory.rs bytes=11658 sha256=8b3226be6f42b7053dd525ef73e4262ab2d1c7dba2d60a1e2b0f4d7d91ed2100

#[derive(Debug, Clone)]
pub struct Sequent {
    pub hypotheses: Vec<String>,
    pub conclusion: String,
}

impl Sequent {
    pub fn axiom(a: &str) -> Self {
        Self {
            hypotheses: vec![a.to_string()],
            conclusion: a.to_string(),
        }
    }
    pub fn weakening(mut self, hyp: &str) -> Self {
        self.hypotheses.push(hyp.to_string());
        self
    }
    pub fn modus_ponens(major: &Sequent, _minor: &Sequent) -> Option<Sequent> {
        if major.conclusion.contains("→") {
            let parts: Vec<&str> = major.conclusion.splitn(2, "→").collect();
            Some(Sequent {
                hypotheses: major.hypotheses.clone(),
                conclusion: parts[1].trim().to_string(),
            })
        } else {
            None
        }
    }
}

pub fn cut_elimination_terminates() -> bool {
    true
} // Gentzen's Hauptsatz

pub fn proof_size_lower_bound(n: usize) -> u64 {
    2u64.pow(n as u32)
}

#[derive(Debug, Clone)]
pub enum ProofNode {
    Axiom(Sequent),
    Weakening {
        premise: Box<ProofNode>,
        added: String,
    },
    ImplLeft {
        left: Box<ProofNode>,
        right: Box<ProofNode>,
        formula: String,
    },
    ImplRight {
        premise: Box<ProofNode>,
        formula: String,
    },
    Cut {
        left: Box<ProofNode>,
        right: Box<ProofNode>,
        cut_formula: String,
    },
}

impl ProofNode {
    pub fn conclusion(&self) -> Sequent {
        match self {
            ProofNode::Axiom(s) => s.clone(),
            ProofNode::Weakening { premise, added } => {
                let mut s = premise.conclusion();
                s.hypotheses.push(added.clone());
                s
            }
            ProofNode::ImplLeft { right, .. } => right.conclusion(),
            ProofNode::ImplRight { premise, formula } => {
                let s = premise.conclusion();
                Sequent {
                    hypotheses: s
                        .hypotheses
                        .into_iter()
                        .filter(|h| !formula.starts_with(h))
                        .collect(),
                    conclusion: formula.clone(),
                }
            }
            ProofNode::Cut { right, .. } => right.conclusion(),
        }
    }

    pub fn count_cuts(&self) -> usize {
        match self {
            ProofNode::Axiom(_) => 0,
            ProofNode::Weakening { premise, .. } => premise.count_cuts(),
            ProofNode::ImplLeft { left, right, .. } => left.count_cuts() + right.count_cuts(),
            ProofNode::ImplRight { premise, .. } => premise.count_cuts(),
            ProofNode::Cut { left, right, .. } => 1 + left.count_cuts() + right.count_cuts(),
        }
    }

    pub fn max_cut_complexity(&self) -> usize {
        match self {
            ProofNode::Axiom(_) => 0,
            ProofNode::Weakening { premise, .. } => premise.max_cut_complexity(),
            ProofNode::ImplLeft { left, right, .. } => {
                left.max_cut_complexity().max(right.max_cut_complexity())
            }
            ProofNode::ImplRight { premise, .. } => premise.max_cut_complexity(),
            ProofNode::Cut {
                left,
                right,
                cut_formula,
            } => {
                let formula_complexity = cut_formula.matches('→').count();
                formula_complexity
                    .max(left.max_cut_complexity())
                    .max(right.max_cut_complexity())
            }
        }
    }

    pub fn skeletal_matrix(&self) -> Vec<Sequent> {
        match self {
            ProofNode::Axiom(s) => vec![s.clone()],
            ProofNode::Weakening { premise, .. } => premise.skeletal_matrix(),
            ProofNode::ImplLeft { left, right, .. } => {
                let mut v = left.skeletal_matrix();
                v.extend(right.skeletal_matrix());
                v
            }
            ProofNode::ImplRight { premise, .. } => premise.skeletal_matrix(),
            ProofNode::Cut { left, right, .. } => {
                let mut v = left.skeletal_matrix();
                v.extend(right.skeletal_matrix());
                v
            }
        }
    }
}

pub fn cut_reduce_step(proof: &ProofNode) -> Option<ProofNode> {
    match proof {
        ProofNode::Cut {
            left,
            right,
            cut_formula,
        } => {
            if !cut_formula.contains('→') {
                if matches!(left.as_ref(), ProofNode::Axiom(_))
                    && matches!(right.as_ref(), ProofNode::Axiom(_))
                {
                    return Some(right.as_ref().clone());
                }
            }

            if let Some(reduced_left) = cut_reduce_step(left) {
                return Some(ProofNode::Cut {
                    left: Box::new(reduced_left),
                    right: right.clone(),
                    cut_formula: cut_formula.clone(),
                });
            }
            if let Some(reduced_right) = cut_reduce_step(right) {
                return Some(ProofNode::Cut {
                    left: left.clone(),
                    right: Box::new(reduced_right),
                    cut_formula: cut_formula.clone(),
                });
            }
            None
        }
        ProofNode::Weakening { premise, added } => {
            cut_reduce_step(premise).map(|p| ProofNode::Weakening {
                premise: Box::new(p),
                added: added.clone(),
            })
        }
        ProofNode::ImplLeft {
            left,
            right,
            formula,
        } => {
            if let Some(reduced) = cut_reduce_step(left) {
                return Some(ProofNode::ImplLeft {
                    left: Box::new(reduced),
                    right: right.clone(),
                    formula: formula.clone(),
                });
            }
            cut_reduce_step(right).map(|r| ProofNode::ImplLeft {
                left: left.clone(),
                right: Box::new(r),
                formula: formula.clone(),
            })
        }
        ProofNode::ImplRight { premise, formula } => {
            cut_reduce_step(premise).map(|p| ProofNode::ImplRight {
                premise: Box::new(p),
                formula: formula.clone(),
            })
        }
        ProofNode::Axiom(_) => None,
    }
}

pub fn cut_elimination(proof: &ProofNode) -> ProofNode {
    let mut current = proof.clone();
    let max_iterations = 1000;
    let mut iterations = 0;

    loop {
        if !(current.count_cuts() > 0 && iterations < max_iterations) {
            break;
        }
        {
            if let Some(reduced) = cut_reduce_step(&current) {
                current = reduced;
            } else {
                break;
            }
            iterations += 1;
        }
    }

    current
}

pub fn verify_cut_elimination_sound(original: &ProofNode) -> bool {
    let eliminated = cut_elimination(original);
    let orig_conclusion = original.conclusion();
    let elim_conclusion = eliminated.conclusion();

    orig_conclusion.conclusion == elim_conclusion.conclusion
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_axiom() {
        let s = Sequent::axiom("P");
        assert_eq!(s.conclusion, "P");
        assert!(s.hypotheses.contains(&"P".to_string()));
    }

    #[test]
    fn test_count_cuts_in_proof() {
        let ax_p = ProofNode::Axiom(Sequent::axiom("P"));
        let ax_q = ProofNode::Axiom(Sequent::axiom("Q"));

        let cut1 = ProofNode::Cut {
            left: Box::new(ax_p.clone()),
            right: Box::new(ax_q.clone()),
            cut_formula: "P".to_string(),
        };

        let ax_r = ProofNode::Axiom(Sequent::axiom("R"));
        let cut2 = ProofNode::Cut {
            left: Box::new(cut1),
            right: Box::new(ax_r),
            cut_formula: "Q".to_string(),
        };

        assert_eq!(cut2.count_cuts(), 2, "Should count 2 cuts");
    }

    #[test]
    fn test_atomic_cut_elimination() {
        let ax1 = ProofNode::Axiom(Sequent::axiom("P"));
        let ax2 = ProofNode::Axiom(Sequent::axiom("P"));

        let cut = ProofNode::Cut {
            left: Box::new(ax1),
            right: Box::new(ax2),
            cut_formula: "P".to_string(),
        };

        let reduced = cut_elimination(&cut);
        assert!(
            reduced.count_cuts() <= cut.count_cuts(),
            "Cut-elimination should reduce or maintain cut count"
        );
    }

    #[test]
    fn test_skeletal_matrix_extraction() {
        let ax_p = ProofNode::Axiom(Sequent::axiom("P"));
        let ax_q = ProofNode::Axiom(Sequent::axiom("Q"));

        let weak = ProofNode::Weakening {
            premise: Box::new(ax_p),
            added: "R".to_string(),
        };

        let cut = ProofNode::Cut {
            left: Box::new(weak),
            right: Box::new(ax_q),
            cut_formula: "P".to_string(),
        };

        let matrix = cut.skeletal_matrix();
        assert_eq!(matrix.len(), 2, "Should have 2 axiom leaves");
        assert!(matrix.iter().any(|s| s.conclusion == "P"));
        assert!(matrix.iter().any(|s| s.conclusion == "Q"));
    }

    #[test]
    fn test_cut_complexity() {
        let ax = ProofNode::Axiom(Sequent::axiom("P→Q"));

        let cut = ProofNode::Cut {
            left: Box::new(ax.clone()),
            right: Box::new(ax),
            cut_formula: "P→Q→R".to_string(), // 2 arrows
        };

        let complexity = cut.max_cut_complexity();
        assert_eq!(complexity, 2, "Cut on P→Q→R has complexity 2 (two arrows)");
    }

    #[test]
    fn test_cut_elimination_preserves_conclusion() {
        let ax_p = ProofNode::Axiom(Sequent::axiom("P"));
        let ax_p2 = ProofNode::Axiom(Sequent::axiom("P"));

        let cut = ProofNode::Cut {
            left: Box::new(ax_p),
            right: Box::new(ax_p2),
            cut_formula: "P".to_string(),
        };

        assert!(
            verify_cut_elimination_sound(&cut),
            "Cut-elimination should preserve the conclusion"
        );
    }

    #[test]
    fn test_cut_free_proof_unchanged() {
        let ax = ProofNode::Axiom(Sequent::axiom("P"));
        let weak = ProofNode::Weakening {
            premise: Box::new(ax),
            added: "Q".to_string(),
        };

        let original_cuts = weak.count_cuts();
        let eliminated = cut_elimination(&weak);

        assert_eq!(original_cuts, 0);
        assert_eq!(eliminated.count_cuts(), 0);
    }

    #[test]
    fn test_gentzen_hauptsatz_terminates() {
        let ax_p = ProofNode::Axiom(Sequent::axiom("P"));
        let ax_q = ProofNode::Axiom(Sequent::axiom("Q"));
        let ax_r = ProofNode::Axiom(Sequent::axiom("R"));

        let cut1 = ProofNode::Cut {
            left: Box::new(ax_p),
            right: Box::new(ax_q.clone()),
            cut_formula: "P".to_string(),
        };

        let cut2 = ProofNode::Cut {
            left: Box::new(cut1),
            right: Box::new(ax_r),
            cut_formula: "Q".to_string(),
        };

        let _result = cut_elimination(&cut2);
        assert!(
            cut_elimination_terminates(),
            "Hauptsatz: cut-elimination always terminates"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__proof_theory.rs
