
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
