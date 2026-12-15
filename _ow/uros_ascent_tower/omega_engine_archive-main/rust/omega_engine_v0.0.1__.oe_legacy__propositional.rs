
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, PartialEq)]
pub enum Formula {
    Var(String),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    Iff(Box<Formula>, Box<Formula>),
    True,
    False,
}

impl Formula {
    pub fn var(name: &str) -> Self {
        Formula::Var(name.to_string())
    }

    pub fn not(phi: Formula) -> Self {
        Formula::Not(Box::new(phi))
    }

    pub fn and(phi: Formula, psi: Formula) -> Self {
        Formula::And(Box::new(phi), Box::new(psi))
    }

    pub fn or(phi: Formula, psi: Formula) -> Self {
        Formula::Or(Box::new(phi), Box::new(psi))
    }

    pub fn implies(phi: Formula, psi: Formula) -> Self {
        Formula::Implies(Box::new(phi), Box::new(psi))
    }

    pub fn iff(phi: Formula, psi: Formula) -> Self {
        Formula::Iff(Box::new(phi), Box::new(psi))
    }

    pub fn variables(&self) -> HashSet<String> {
        match self {
            Formula::Var(x) => {
                let mut s = HashSet::new();
                s.insert(x.clone());
                s
            }
            Formula::Not(phi) => phi.variables(),
            Formula::And(phi, psi)
            | Formula::Or(phi, psi)
            | Formula::Implies(phi, psi)
            | Formula::Iff(phi, psi) => {
                let mut vars = phi.variables();
                vars.extend(psi.variables());
                vars
            }
            Formula::True | Formula::False => HashSet::new(),
        }
    }

    pub fn eval(&self, assignment: &HashMap<String, bool>) -> bool {
        match self {
            Formula::Var(x) => *assignment.get(x).unwrap_or(&false),
            Formula::Not(phi) => !phi.eval(assignment),
            Formula::And(phi, psi) => phi.eval(assignment) && psi.eval(assignment),
            Formula::Or(phi, psi) => phi.eval(assignment) || psi.eval(assignment),
            Formula::Implies(phi, psi) => !phi.eval(assignment) || psi.eval(assignment),
            Formula::Iff(phi, psi) => phi.eval(assignment) == psi.eval(assignment),
            Formula::True => true,
            Formula::False => false,
        }
    }

    pub fn is_tautology(&self) -> bool {
        let vars: Vec<String> = self.variables().into_iter().collect();
        let n = vars.len();

        for bits in 0..(1u64 << n) {
            let mut assignment = HashMap::new();
            for (i, var) in vars.iter().enumerate() {
                assignment.insert(var.clone(), (bits >> i) & 1 == 1);
            }
            if !self.eval(&assignment) {
                return false;
            }
        }
        true
    }

    pub fn is_satisfiable(&self) -> bool {
        let vars: Vec<String> = self.variables().into_iter().collect();
        let n = vars.len();

        for bits in 0..(1u64 << n) {
            let mut assignment = HashMap::new();
            for (i, var) in vars.iter().enumerate() {
                assignment.insert(var.clone(), (bits >> i) & 1 == 1);
            }
            if self.eval(&assignment) {
                return true;
            }
        }
        false
    }

    pub fn truth_table(&self) -> (Vec<String>, Vec<(u64, bool)>) {
        let vars: Vec<String> = self.variables().into_iter().collect();
        let n = vars.len();
        let mut rows = Vec::new();

        for bits in 0..(1u64 << n) {
            let mut assignment = HashMap::new();
            for (i, var) in vars.iter().enumerate() {
                assignment.insert(var.clone(), (bits >> i) & 1 == 1);
            }
            let result = self.eval(&assignment);
            rows.push((bits, result));
        }

        (vars, rows)
    }

    pub fn to_string(&self) -> String {
        match self {
            Formula::Var(x) => x.clone(),
            Formula::Not(phi) => format!("(NOT {})", phi.to_string()),
            Formula::And(phi, psi) => format!("({} AND {})", phi.to_string(), psi.to_string()),
            Formula::Or(phi, psi) => format!("({} OR {})", phi.to_string(), psi.to_string()),
            Formula::Implies(phi, psi) => format!("({} -> {})", phi.to_string(), psi.to_string()),
            Formula::Iff(phi, psi) => format!("({} <-> {})", phi.to_string(), psi.to_string()),
            Formula::True => "T".to_string(),
            Formula::False => "F".to_string(),
        }
    }
}

pub fn s_combinator_formula() -> Formula {
    let p = Formula::var("P");
    let q = Formula::var("Q");
    let r = Formula::var("R");

    let q_implies_r = Formula::implies(q.clone(), r.clone());
    let p_implies_q_implies_r = Formula::implies(p.clone(), q_implies_r);

    let p_implies_q = Formula::implies(p.clone(), q.clone());
    let p_implies_r = Formula::implies(p.clone(), r);
    let pq_implies_pr = Formula::implies(p_implies_q, p_implies_r);

    Formula::implies(p_implies_q_implies_r, pq_implies_pr)
}

pub fn k_combinator_formula() -> Formula {
    let p = Formula::var("P");
    let q = Formula::var("Q");
    Formula::implies(p.clone(), Formula::implies(q, p))
}

pub fn modus_ponens_formula() -> Formula {
    let p = Formula::var("P");
    let q = Formula::var("Q");
    let p_implies_q = Formula::implies(p.clone(), q.clone());
    let premise = Formula::and(p_implies_q, p);
    Formula::implies(premise, q)
}

pub fn de_morgan_formula() -> Formula {
    let p = Formula::var("P");
    let q = Formula::var("Q");
    let lhs = Formula::not(Formula::and(p.clone(), q.clone()));
    let rhs = Formula::or(Formula::not(p), Formula::not(q));
    Formula::iff(lhs, rhs)
}

pub fn excluded_middle_formula() -> Formula {
    let p = Formula::var("P");
    Formula::or(p.clone(), Formula::not(p))
}

pub fn double_negation_formula() -> Formula {
    let p = Formula::var("P");
    Formula::implies(Formula::not(Formula::not(p.clone())), p)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_23_s_combinator_tautology() {
        let s = s_combinator_formula();

        assert!(
            s.is_tautology(),
            "S combinator (P -> (Q -> R)) -> ((P -> Q) -> (P -> R)) should be a tautology"
        );

        let (vars, rows) = s.truth_table();
        assert_eq!(vars.len(), 3, "Should have 3 variables: P, Q, R");
        assert_eq!(rows.len(), 8, "Should have 2^3 = 8 rows");

        for (bits, result) in &rows {
            assert!(
                *result,
                "S combinator should be true for assignment {:03b}",
                bits
            );
        }
    }

    #[test]
    fn test_k_combinator_tautology() {
        let k = k_combinator_formula();
        assert!(k.is_tautology(), "K combinator should be a tautology");
    }

    #[test]
    fn test_modus_ponens_tautology() {
        let mp = modus_ponens_formula();
        assert!(mp.is_tautology(), "Modus ponens should be a tautology");
    }

    #[test]
    fn test_de_morgan_tautology() {
        let dm = de_morgan_formula();
        assert!(dm.is_tautology(), "De Morgan's law should be a tautology");
    }

    #[test]
    fn test_excluded_middle_tautology() {
        let em = excluded_middle_formula();
        assert!(em.is_tautology(), "Excluded middle should be a tautology");
    }

    #[test]
    fn test_double_negation_tautology() {
        let dn = double_negation_formula();
        assert!(
            dn.is_tautology(),
            "Double negation elimination should be a tautology"
        );
    }

    #[test]
    fn test_non_tautology() {
        let phi = Formula::implies(Formula::var("P"), Formula::var("Q"));
        assert!(!phi.is_tautology(), "P -> Q should not be a tautology");
        assert!(phi.is_satisfiable(), "P -> Q should be satisfiable");
    }

    #[test]
    fn test_contradiction() {
        let phi = Formula::and(Formula::var("P"), Formula::not(Formula::var("P")));
        assert!(!phi.is_satisfiable(), "P AND NOT P should be unsatisfiable");
    }

    #[test]
    fn test_variable_collection() {
        let s = s_combinator_formula();
        let vars = s.variables();
        assert!(vars.contains("P"));
        assert!(vars.contains("Q"));
        assert!(vars.contains("R"));
        assert_eq!(vars.len(), 3);
    }

    #[test]
    fn test_eval_simple() {
        let phi = Formula::implies(Formula::var("P"), Formula::var("Q"));

        let mut assignment = HashMap::new();
        assignment.insert("P".to_string(), true);
        assignment.insert("Q".to_string(), false);

        assert!(!phi.eval(&assignment));

        assignment.insert("Q".to_string(), true);
        assert!(phi.eval(&assignment));

        assignment.insert("P".to_string(), false);
        assert!(phi.eval(&assignment));
    }

    #[test]
    fn test_formula_to_string() {
        let s = s_combinator_formula();
        let s_str = s.to_string();

        assert!(s_str.contains("->"));
        assert!(s_str.contains("P") && s_str.contains("Q") && s_str.contains("R"));
    }
}
