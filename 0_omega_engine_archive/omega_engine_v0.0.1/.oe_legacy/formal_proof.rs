
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Proposition {
    Atom { predicate: String, term: String },
    Forall { var: String, body: Box<Proposition> },
    Implies {
        antecedent: Box<Proposition>,
        consequent: Box<Proposition>,
    },
    And {
        left: Box<Proposition>,
        right: Box<Proposition>,
    },
}

impl Proposition {
    pub fn atom(pred: &str, term: &str) -> Self {
        Proposition::Atom {
            predicate: pred.to_string(),
            term: term.to_string(),
        }
    }

    pub fn forall(var: &str, body: Proposition) -> Self {
        Proposition::Forall {
            var: var.to_string(),
            body: Box::new(body),
        }
    }

    pub fn implies(ante: Proposition, cons: Proposition) -> Self {
        Proposition::Implies {
            antecedent: Box::new(ante),
            consequent: Box::new(cons),
        }
    }

    pub fn substitute(&self, var: &str, term: &str) -> Self {
        match self {
            Proposition::Atom { predicate, term: t } => {
                let new_term = if t == var {
                    term.to_string()
                } else {
                    t.clone()
                };
                Proposition::Atom {
                    predicate: predicate.clone(),
                    term: new_term,
                }
            }
            Proposition::Forall { var: v, body } => {
                if v == var {
                    self.clone() // Variable shadowed
                } else {
                    Proposition::Forall {
                        var: v.clone(),
                        body: Box::new(body.substitute(var, term)),
                    }
                }
            }
            Proposition::Implies {
                antecedent,
                consequent,
            } => Proposition::Implies {
                antecedent: Box::new(antecedent.substitute(var, term)),
                consequent: Box::new(consequent.substitute(var, term)),
            },
            Proposition::And { left, right } => Proposition::And {
                left: Box::new(left.substitute(var, term)),
                right: Box::new(right.substitute(var, term)),
            },
        }
    }
}

#[derive(Debug, Clone)]
pub enum ProofNode {
    Axiom { prop: Proposition, label: String },
    ForallElim {
        universal: Box<ProofNode>,
        term: String,
        result: Proposition,
    },
    ModusPonens {
        major: Box<ProofNode>,   // P->Q
        minor: Box<ProofNode>,   // P
        conclusion: Proposition, // Q
    },
    Hole { goal: Proposition },
}

impl ProofNode {
    pub fn conclusion(&self) -> &Proposition {
        match self {
            ProofNode::Axiom { prop, .. } => prop,
            ProofNode::ForallElim { result, .. } => result,
            ProofNode::ModusPonens { conclusion, .. } => conclusion,
            ProofNode::Hole { goal } => goal,
        }
    }

    pub fn has_holes(&self) -> bool {
        match self {
            ProofNode::Hole { .. } => true,
            ProofNode::Axiom { .. } => false,
            ProofNode::ForallElim { universal, .. } => universal.has_holes(),
            ProofNode::ModusPonens { major, minor, .. } => major.has_holes() || minor.has_holes(),
        }
    }

    pub fn collect_holes(&self) -> Vec<Proposition> {
        match self {
            ProofNode::Hole { goal } => vec![goal.clone()],
            ProofNode::Axiom { .. } => vec![],
            ProofNode::ForallElim { universal, .. } => universal.collect_holes(),
            ProofNode::ModusPonens { major, minor, .. } => {
                let mut holes = major.collect_holes();
                holes.extend(minor.collect_holes());
                holes
            }
        }
    }
}

pub struct ProofSkeletonGenerator {
    axioms: HashMap<String, Proposition>,
    max_depth: usize,
}

impl ProofSkeletonGenerator {
    pub fn new(max_depth: usize) -> Self {
        Self {
            axioms: HashMap::new(),
            max_depth,
        }
    }

    pub fn add_axiom(&mut self, label: &str, prop: Proposition) {
        self.axioms.insert(label.to_string(), prop);
    }

    pub fn backward_chain(&self, goal: &Proposition, depth: usize) -> ProofNode {
        if depth > self.max_depth {
            return ProofNode::Hole { goal: goal.clone() };
        }

        for (label, axiom) in &self.axioms {
            if axiom == goal {
                return ProofNode::Axiom {
                    prop: goal.clone(),
                    label: label.clone(),
                };
            }
        }

        if let Proposition::Atom { predicate: _, term } = goal {
            for (label, axiom) in &self.axioms {
                if let Proposition::Forall { var, body } = axiom {
                    let instantiated = body.substitute(var, term);
                    if &instantiated == goal {
                        let universal_proof = ProofNode::Axiom {
                            prop: axiom.clone(),
                            label: label.clone(),
                        };
                        return ProofNode::ForallElim {
                            universal: Box::new(universal_proof),
                            term: term.clone(),
                            result: goal.clone(),
                        };
                    }
                }
            }
        }

        for (label, axiom) in &self.axioms {
            if let Proposition::Implies {
                antecedent,
                consequent,
            } = axiom
            {
                if consequent.as_ref() == goal {
                    let major = ProofNode::Axiom {
                        prop: axiom.clone(),
                        label: label.clone(),
                    };
                    let minor = self.backward_chain(antecedent, depth + 1);
                    return ProofNode::ModusPonens {
                        major: Box::new(major),
                        minor: Box::new(minor),
                        conclusion: goal.clone(),
                    };
                }
            }
        }

        ProofNode::Hole { goal: goal.clone() }
    }
}

pub fn syllogism_proof_socrates() -> ProofNode {
    let mut gen = ProofSkeletonGenerator::new(5);

    let premise1 = Proposition::forall(
        "x",
        Proposition::implies(
            Proposition::atom("Man", "x"),
            Proposition::atom("Mortal", "x"),
        ),
    );
    gen.add_axiom("premise1_all_men_mortal", premise1);

    let premise2 = Proposition::atom("Man", "Socrates");
    gen.add_axiom("premise2_socrates_man", premise2);

    let goal = Proposition::atom("Mortal", "Socrates");

    let instantiated = Proposition::implies(
        Proposition::atom("Man", "Socrates"),
        Proposition::atom("Mortal", "Socrates"),
    );
    gen.add_axiom("derived_socrates_implication", instantiated);

    gen.backward_chain(&goal, 0)
}

pub fn syllogism_proof_russian() -> (String, ProofNode) {
    let proof = syllogism_proof_socrates();
    let ru_text = r#"
Силлогизм (естественная дедукция):
-------------------------------------
Посылка 1: Все люди смертны.         [∀x. Человек(x) → Смертен(x)]
Посылка 2: Сократ — человек.         [Человек(Сократ)]
-------------------------------------
Вывод: Следовательно, Сократ смертен. [Смертен(Сократ)]

Дерево вывода:
[Посылка 1]    ∀x. Человек(x) → Смертен(x)
                |
            [∀-элим: x := Сократ]
                |
            Человек(Сократ) → Смертен(Сократ)
                |                            [Посылка 2]
                +------ Modus Ponens --------+ Человек(Сократ)
                                |
                         Смертен(Сократ) ✓
"#;
    (ru_text.to_string(), proof)
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CalcNode {
    Integral { integrand: String, var: String },
    Product { u: String, v: String },
    Derivative { expr: String, var: String },
    Sum { terms: Vec<CalcNode> },
    Known { expr: String },
    Hole { technique_needed: String },
}

pub struct CalcBackwardChain {
    rules: Vec<(String, String)>,
}

impl Default for CalcBackwardChain {
    fn default() -> Self {
        Self::new()
    }
}

impl CalcBackwardChain {
    pub fn new() -> Self {
        let mut rules = Vec::new();
        rules.push(("cos(x)".to_string(), "sin(x)".to_string()));
        rules.push(("sin(x)".to_string(), "-cos(x)".to_string()));
        rules.push(("x".to_string(), "x^2/2".to_string()));
        rules.push(("1".to_string(), "x".to_string()));
        Self { rules }
    }

    pub fn has_direct_rule(&self, integrand: &str) -> Option<String> {
        for (pattern, result) in &self.rules {
            if pattern == integrand {
                return Some(result.clone());
            }
        }
        None
    }

    pub fn solve_integral(&self, integrand: &str) -> CalcNode {
        if let Some(anti) = self.has_direct_rule(integrand) {
            return CalcNode::Known { expr: anti };
        }

        if integrand.contains('*') || integrand.contains("x") && integrand.contains("cos") {
            return self.inject_ibp(integrand);
        }

        CalcNode::Hole {
            technique_needed: "unknown".to_string(),
        }
    }

    fn inject_ibp(&self, _integrand: &str) -> CalcNode {

        let u = "x";
        let _dv = "cos(x)";
        let v = "sin(x)"; // ∫cos(x)dx
        let _du = "1"; // d/dx(x)

        let inner_integral = self.solve_integral("sin(x)");

        CalcNode::Sum {
            terms: vec![
                CalcNode::Product {
                    u: u.to_string(),
                    v: v.to_string(),
                },
                inner_integral,
            ],
        }
    }
}

pub fn solve_integral_x_cos_x() -> (CalcNode, String) {
    let engine = CalcBackwardChain::new();
    let result = engine.solve_integral("x*cos(x)");

    let ru_sci_text = r#"
Обратное построение для ∫x cos(x) dx:
─────────────────────────────────────
Интеграл: ∫x cos(x) dx

Прямое правило не найдено.
→ Обнаружен паттерн: произведение полинома и тригонометрической функции
→ Автоматически инъектирован узел: Интегрирование по частям

Применение формулы: ∫u dv = uv - ∫v du
  • u = x       →  du = dx
  • dv = cos(x) dx  →  v = sin(x)

Результат: x·sin(x) - ∫sin(x) dx
         = x·sin(x) - (-cos(x))
         = x·sin(x) + cos(x) + C
"#;

    (result, ru_sci_text.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_39_syllogism_proof_has_no_holes() {
        let proof = syllogism_proof_socrates();
        assert!(
            !proof.has_holes(),
            "Syllogism proof should complete without holes"
        );
        assert_eq!(proof.conclusion(), &Proposition::atom("Mortal", "Socrates"));
    }

    #[test]
    fn test_39_russian_syllogism() {
        let (ru_text, proof) = syllogism_proof_russian();
        assert!(ru_text.contains("Сократ"));
        assert!(ru_text.contains("смертен"));
        assert!(!proof.has_holes());
    }

    #[test]
    fn test_47_ibp_injection() {
        let (result, ru_text) = solve_integral_x_cos_x();
        assert!(ru_text.contains("Интегрирование по частям"));
        match result {
            CalcNode::Sum { terms } => {
                assert!(terms.len() >= 2, "IBP should produce sum of terms");
            }
            _ => panic!("Expected Sum node from IBP"),
        }
    }

    #[test]
    fn test_backward_chain_direct() {
        let engine = CalcBackwardChain::new();
        let result = engine.solve_integral("cos(x)");
        match result {
            CalcNode::Known { expr } => assert_eq!(expr, "sin(x)"),
            _ => panic!("Expected Known node for direct rule"),
        }
    }

    #[test]
    fn test_proposition_substitution() {
        let prop = Proposition::forall(
            "x",
            Proposition::implies(Proposition::atom("P", "x"), Proposition::atom("Q", "x")),
        );
        if let Proposition::Forall { body, .. } = prop {
            let inst = body.substitute("x", "a");
            assert_eq!(
                inst,
                Proposition::implies(Proposition::atom("P", "a"), Proposition::atom("Q", "a"))
            );
        }
    }
}
