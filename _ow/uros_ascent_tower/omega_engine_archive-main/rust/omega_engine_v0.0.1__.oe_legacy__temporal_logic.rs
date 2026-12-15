
use crate::ascent::lambdas::l201::kripke_frame::KripkeFrame;
use crate::ascent::lambdas::l202::kripke_model::KripkeModel;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CTLFormula {
    Atom(String),
    Top,
    Bot,
    Not(Box<CTLFormula>),
    And(Box<CTLFormula>, Box<CTLFormula>),
    Or(Box<CTLFormula>, Box<CTLFormula>),
    Implies(Box<CTLFormula>, Box<CTLFormula>),
    EX(Box<CTLFormula>),
    AX(Box<CTLFormula>),
    EF(Box<CTLFormula>),
    AF(Box<CTLFormula>),
    EG(Box<CTLFormula>),
    AG(Box<CTLFormula>),
    EU(Box<CTLFormula>, Box<CTLFormula>),
    AU(Box<CTLFormula>, Box<CTLFormula>),
}

impl CTLFormula {
    pub fn atom(name: &str) -> Self {
        CTLFormula::Atom(name.to_string())
    }
    pub fn not(phi: CTLFormula) -> Self {
        CTLFormula::Not(Box::new(phi))
    }
    pub fn and(a: CTLFormula, b: CTLFormula) -> Self {
        CTLFormula::And(Box::new(a), Box::new(b))
    }
    pub fn or(a: CTLFormula, b: CTLFormula) -> Self {
        CTLFormula::Or(Box::new(a), Box::new(b))
    }
    pub fn implies(a: CTLFormula, b: CTLFormula) -> Self {
        CTLFormula::Implies(Box::new(a), Box::new(b))
    }
    pub fn ex(phi: CTLFormula) -> Self {
        CTLFormula::EX(Box::new(phi))
    }
    pub fn ax(phi: CTLFormula) -> Self {
        CTLFormula::AX(Box::new(phi))
    }
    pub fn ef(phi: CTLFormula) -> Self {
        CTLFormula::EF(Box::new(phi))
    }
    pub fn af(phi: CTLFormula) -> Self {
        CTLFormula::AF(Box::new(phi))
    }
    pub fn eg(phi: CTLFormula) -> Self {
        CTLFormula::EG(Box::new(phi))
    }
    pub fn ag(phi: CTLFormula) -> Self {
        CTLFormula::AG(Box::new(phi))
    }
    pub fn eu(phi: CTLFormula, psi: CTLFormula) -> Self {
        CTLFormula::EU(Box::new(phi), Box::new(psi))
    }
    pub fn au(phi: CTLFormula, psi: CTLFormula) -> Self {
        CTLFormula::AU(Box::new(phi), Box::new(psi))
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SatisfactionResult {
    pub sat_set: HashSet<usize>,
    pub iterations: usize,
}

pub fn check(model: &KripkeModel, formula: &CTLFormula) -> SatisfactionResult {
    let worlds: HashSet<usize> = model.frame.worlds.iter().copied().collect();
    let mut iterations = 0;

    let sat_set = eval(model, formula, &worlds, &mut iterations);
    SatisfactionResult {
        sat_set,
        iterations,
    }
}

fn eval(
    model: &KripkeModel,
    formula: &CTLFormula,
    all_worlds: &HashSet<usize>,
    iterations: &mut usize,
) -> HashSet<usize> {
    match formula {
        CTLFormula::Top => all_worlds.clone(),

        CTLFormula::Bot => HashSet::new(),

        CTLFormula::Atom(p) => model.extension(p),

        CTLFormula::Not(phi) => {
            let s = eval(model, phi, all_worlds, iterations);
            all_worlds.difference(&s).copied().collect()
        }

        CTLFormula::And(phi, psi) => {
            let a = eval(model, phi, all_worlds, iterations);
            let b = eval(model, psi, all_worlds, iterations);
            a.intersection(&b).copied().collect()
        }

        CTLFormula::Or(phi, psi) => {
            let a = eval(model, phi, all_worlds, iterations);
            let b = eval(model, psi, all_worlds, iterations);
            a.union(&b).copied().collect()
        }

        CTLFormula::Implies(phi, psi) => {
            let not_phi = eval(model, phi, all_worlds, iterations);
            let not_phi: HashSet<usize> = all_worlds.difference(&not_phi).copied().collect();
            let b = eval(model, psi, all_worlds, iterations);
            not_phi.union(&b).copied().collect()
        }

        CTLFormula::EX(phi) => {
            let s = eval(model, phi, all_worlds, iterations);
            all_worlds
                .iter()
                .filter(|&&w| model.frame.accessible(w).iter().any(|v| s.contains(v)))
                .copied()
                .collect()
        }

        CTLFormula::AX(phi) => {
            let s = eval(model, phi, all_worlds, iterations);
            all_worlds
                .iter()
                .filter(|&&w| {
                    let acc = model.frame.accessible(w);
                    acc.iter().all(|v| s.contains(v))
                })
                .copied()
                .collect()
        }

        CTLFormula::EF(phi) => {
            let s_phi = eval(model, phi, all_worlds, iterations);
            least_fixed_point(model, &s_phi, all_worlds, iterations)
        }

        CTLFormula::EG(phi) => {
            let s_phi = eval(model, phi, all_worlds, iterations);
            greatest_fixed_point(model, &s_phi, all_worlds, iterations)
        }

        CTLFormula::AF(phi) => {
            let not_phi = CTLFormula::not((**phi).clone());
            let eg_not = eval(model, &CTLFormula::eg(not_phi), all_worlds, iterations);
            all_worlds.difference(&eg_not).copied().collect()
        }

        CTLFormula::AG(phi) => {
            let not_phi = CTLFormula::not((**phi).clone());
            let ef_not = eval(model, &CTLFormula::ef(not_phi), all_worlds, iterations);
            all_worlds.difference(&ef_not).copied().collect()
        }

        CTLFormula::EU(phi, psi) => {
            let s_phi = eval(model, phi, all_worlds, iterations);
            let s_psi = eval(model, psi, all_worlds, iterations);
            eu_fixed_point(model, &s_phi, &s_psi, all_worlds, iterations)
        }

        CTLFormula::AU(phi, psi) => {
            let not_phi = CTLFormula::not((**phi).clone());
            let not_psi = CTLFormula::not((**psi).clone());
            let not_phi_and_not_psi = CTLFormula::and(not_phi.clone(), not_psi.clone());
            let eu_part = eval(
                model,
                &CTLFormula::eu(not_psi.clone(), not_phi_and_not_psi),
                all_worlds,
                iterations,
            );
            let eg_part = eval(model, &CTLFormula::eg(not_psi), all_worlds, iterations);
            let bad: HashSet<usize> = eu_part.union(&eg_part).copied().collect();
            all_worlds.difference(&bad).copied().collect()
        }
    }
}

fn least_fixed_point(
    model: &KripkeModel,
    base: &HashSet<usize>,
    all_worlds: &HashSet<usize>,
    iterations: &mut usize,
) -> HashSet<usize> {
    let mut z = base.clone();
    loop {
        *iterations += 1;
        let pre_ex: HashSet<usize> = all_worlds
            .iter()
            .filter(|&&w| model.frame.accessible(w).iter().any(|v| z.contains(v)))
            .copied()
            .collect();
        let next: HashSet<usize> = z.union(&pre_ex).copied().collect();
        if next.len() == z.len() {
            break;
        }
        z = next;
    }
    z
}

fn greatest_fixed_point(
    model: &KripkeModel,
    base: &HashSet<usize>,
    _all_worlds: &HashSet<usize>,
    iterations: &mut usize,
) -> HashSet<usize> {
    let mut z = base.clone();
    loop {
        *iterations += 1;
        let next: HashSet<usize> = z
            .iter()
            .filter(|&&w| model.frame.accessible(w).iter().any(|v| z.contains(v)))
            .copied()
            .collect();
        if next.len() == z.len() {
            break;
        }
        z = next;
    }
    z
}

fn eu_fixed_point(
    model: &KripkeModel,
    s_phi: &HashSet<usize>,
    s_psi: &HashSet<usize>,
    all_worlds: &HashSet<usize>,
    iterations: &mut usize,
) -> HashSet<usize> {
    let mut z = s_psi.clone();
    loop {
        *iterations += 1;
        let pre_ex: HashSet<usize> = all_worlds
            .iter()
            .filter(|&&w| {
                s_phi.contains(&w) && model.frame.accessible(w).iter().any(|v| z.contains(v))
            })
            .copied()
            .collect();
        let next: HashSet<usize> = z.union(&pre_ex).copied().collect();
        if next.len() == z.len() {
            break;
        }
        z = next;
    }
    z
}

pub fn satisfies(model: &KripkeModel, w: usize, formula: &CTLFormula) -> bool {
    check(model, formula).sat_set.contains(&w)
}

pub fn is_valid(model: &KripkeModel, formula: &CTLFormula) -> bool {
    let result = check(model, formula);
    result.sat_set.len() == model.frame.worlds.len()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TacticTransition {
    pub from_state: usize,
    pub to_state: usize,
    pub tactic_name: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofSearchTree {
    pub n_states: usize,
    pub transitions: Vec<TacticTransition>,
    pub complete_states: HashSet<usize>,
    pub valid_states: HashSet<usize>,
}

impl ProofSearchTree {
    pub fn to_kripke_model(&self) -> KripkeModel {
        let mut frame = KripkeFrame::new("ProofSearch");
        (0..self.n_states).for_each(|w| frame.add_world(w));
        self.transitions
            .iter()
            .for_each(|t| frame.add_access(t.from_state, t.to_state));
        (0..self.n_states)
            .filter(|w| frame.accessible(*w).is_empty())
            .collect::<Vec<_>>()
            .into_iter()
            .for_each(|w| frame.add_access(w, w));

        let mut model = KripkeModel::new(frame);

        self.complete_states
            .iter()
            .for_each(|&w| model.set_true("complete", w));
        self.valid_states
            .iter()
            .for_each(|&w| model.set_true("valid", w));

        (0..self.n_states)
            .filter(|&w| {
                let acc = model.frame.accessible(w);
                acc.is_empty() || (acc.len() == 1 && acc.contains(&w))
            })
            .filter(|w| !self.complete_states.contains(w))
            .collect::<Vec<_>>()
            .into_iter()
            .for_each(|w| model.set_true("stuck", w));

        model
    }

    pub fn proof_exists(&self) -> bool {
        let model = self.to_kripke_model();
        satisfies(&model, 0, &CTLFormula::ef(CTLFormula::atom("complete")))
    }

    pub fn proof_inevitable(&self) -> bool {
        let model = self.to_kripke_model();
        satisfies(&model, 0, &CTLFormula::af(CTLFormula::atom("complete")))
    }

    pub fn all_steps_valid(&self) -> bool {
        let model = self.to_kripke_model();
        satisfies(&model, 0, &CTLFormula::ag(CTLFormula::atom("valid")))
    }

    pub fn alphaproof_soundness(&self) -> bool {
        let model = self.to_kripke_model();
        let formula = CTLFormula::implies(
            CTLFormula::ag(CTLFormula::atom("valid")),
            CTLFormula::ef(CTLFormula::atom("complete")),
        );
        satisfies(&model, 0, &formula)
    }

    pub fn branching_factors(&self) -> Vec<(usize, usize)> {
        let model = self.to_kripke_model();
        (0..self.n_states)
            .map(|w| {
                let acc = model.frame.accessible(w);
                let real_successors = acc.iter().filter(|&&v| v != w).count();
                (w, real_successors)
            })
            .collect()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TemporalVerdict {
    pub proof_reachable: bool,
    pub proof_inevitable: bool,
    pub all_valid: bool,
    pub soundness: bool,
    pub search_space_size: usize,
    pub max_branching: usize,
    pub n_complete: usize,
    pub n_stuck: usize,
}

pub fn analyze_proof_search(tree: &ProofSearchTree) -> TemporalVerdict {
    let model = tree.to_kripke_model();

    let reachable = satisfies(&model, 0, &CTLFormula::ef(CTLFormula::atom("complete")));
    let inevitable = satisfies(&model, 0, &CTLFormula::af(CTLFormula::atom("complete")));
    let all_valid = satisfies(&model, 0, &CTLFormula::ag(CTLFormula::atom("valid")));
    let soundness = tree.alphaproof_soundness();

    let branches = tree.branching_factors();
    let max_branching = branches.iter().map(|&(_, b)| b).max().unwrap_or(0);

    let n_stuck = check(&model, &CTLFormula::atom("stuck")).sat_set.len();

    TemporalVerdict {
        proof_reachable: reachable,
        proof_inevitable: inevitable,
        all_valid,
        soundness,
        search_space_size: tree.n_states,
        max_branching,
        n_complete: tree.complete_states.len(),
        n_stuck,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l201::kripke_frame::{chain_frame, s5_frame};

    #[test]
    fn test_top_valid_everywhere() {
        let model = KripkeModel::new(s5_frame(3));
        assert!(is_valid(&model, &CTLFormula::Top));
    }

    #[test]
    fn test_bot_nowhere() {
        let model = KripkeModel::new(s5_frame(3));
        let result = check(&model, &CTLFormula::Bot);
        assert!(result.sat_set.is_empty());
    }

    #[test]
    fn test_atom_valuation() {
        let mut model = KripkeModel::new(s5_frame(3));
        model.set_true("p", 0);
        model.set_true("p", 2);
        let result = check(&model, &CTLFormula::atom("p"));
        assert!(result.sat_set.contains(&0));
        assert!(!result.sat_set.contains(&1));
        assert!(result.sat_set.contains(&2));
    }

    #[test]
    fn test_negation() {
        let mut model = KripkeModel::new(s5_frame(3));
        model.set_true("p", 0);
        let result = check(&model, &CTLFormula::not(CTLFormula::atom("p")));
        assert!(!result.sat_set.contains(&0));
        assert!(result.sat_set.contains(&1));
        assert!(result.sat_set.contains(&2));
    }

    #[test]
    fn test_conjunction() {
        let mut model = KripkeModel::new(s5_frame(3));
        model.set_true("p", 0);
        model.set_true("p", 1);
        model.set_true("q", 1);
        model.set_true("q", 2);
        let result = check(
            &model,
            &CTLFormula::and(CTLFormula::atom("p"), CTLFormula::atom("q")),
        );
        assert_eq!(result.sat_set, HashSet::from([1]));
    }

    #[test]
    fn test_ex_on_chain() {
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        model.set_true("goal", 3);

        let result = check(&model, &CTLFormula::ex(CTLFormula::atom("goal")));
        assert!(result.sat_set.contains(&2));
        assert!(result.sat_set.contains(&3)); // 3→3 (reflexive) and goal@3
        assert!(!result.sat_set.contains(&0));
    }

    #[test]
    fn test_ax_on_chain() {
        let frame = chain_frame(2);
        let mut model = KripkeModel::new(frame);
        model.set_true("p", 1);
        model.set_true("p", 2);

        let result = check(&model, &CTLFormula::ax(CTLFormula::atom("p")));
        assert!(!result.sat_set.contains(&0));
    }

    #[test]
    fn test_ef_reachability() {
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        model.set_true("goal", 3);

        let result = check(&model, &CTLFormula::ef(CTLFormula::atom("goal")));
        assert!(result.sat_set.contains(&0));
        assert!(result.sat_set.contains(&1));
        assert!(result.sat_set.contains(&2));
        assert!(result.sat_set.contains(&3));
    }

    #[test]
    fn test_ef_unreachable() {
        let mut frame = KripkeFrame::new("disconnected");
        (0..4).for_each(|w| frame.add_world(w));
        frame.add_access(0, 1);
        frame.add_access(2, 3);
        let mut model = KripkeModel::new(frame);
        model.set_true("goal", 3);

        let result = check(&model, &CTLFormula::ef(CTLFormula::atom("goal")));
        assert!(!result.sat_set.contains(&0));
        assert!(!result.sat_set.contains(&1));
        assert!(result.sat_set.contains(&2));
        assert!(result.sat_set.contains(&3));
    }

    #[test]
    fn test_af_on_linear_chain() {
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        model.set_true("goal", 3);

        let result = check(&model, &CTLFormula::af(CTLFormula::atom("goal")));
        assert!(result.sat_set.contains(&3));
    }

    #[test]
    fn test_eg_on_cycle() {
        let mut frame = KripkeFrame::new("cycle");
        (0..3).for_each(|w| frame.add_world(w));
        frame.add_access(0, 1);
        frame.add_access(1, 2);
        frame.add_access(2, 0);
        let mut model = KripkeModel::new(frame);
        model.set_true("p", 0);
        model.set_true("p", 1);
        model.set_true("p", 2);

        let result = check(&model, &CTLFormula::eg(CTLFormula::atom("p")));
        assert_eq!(result.sat_set.len(), 3);
    }

    #[test]
    fn test_ag_valid() {
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        (0..=3).for_each(|w| model.set_true("valid", w));

        assert!(is_valid(&model, &CTLFormula::ag(CTLFormula::atom("valid"))));
    }

    #[test]
    fn test_eu_until() {
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        model.set_true("p", 0);
        model.set_true("p", 1);
        model.set_true("p", 2);
        model.set_true("goal", 3);

        let result = check(
            &model,
            &CTLFormula::eu(CTLFormula::atom("p"), CTLFormula::atom("goal")),
        );
        assert!(result.sat_set.contains(&0));
        assert!(result.sat_set.contains(&1));
        assert!(result.sat_set.contains(&2));
        assert!(result.sat_set.contains(&3)); // goal holds immediately
    }

    #[test]
    fn test_implication_tautology() {
        let model = KripkeModel::new(s5_frame(3));
        let formula = CTLFormula::implies(CTLFormula::atom("p"), CTLFormula::atom("p"));
        assert!(is_valid(&model, &formula));
    }

    #[test]
    fn test_proof_search_simple_success() {
        let tree = ProofSearchTree {
            n_states: 3,
            transitions: vec![
                TacticTransition {
                    from_state: 0,
                    to_state: 1,
                    tactic_name: "intro".into(),
                },
                TacticTransition {
                    from_state: 1,
                    to_state: 2,
                    tactic_name: "apply".into(),
                },
            ],
            complete_states: HashSet::from([2]),
            valid_states: HashSet::from([0, 1, 2]),
        };

        assert!(tree.proof_exists(), "EF(complete) should hold");
        assert!(tree.all_steps_valid(), "AG(valid) should hold");
        assert!(tree.alphaproof_soundness(), "AG(valid) → EF(complete)");
    }

    #[test]
    fn test_proof_search_branching() {
        let tree = ProofSearchTree {
            n_states: 4,
            transitions: vec![
                TacticTransition {
                    from_state: 0,
                    to_state: 1,
                    tactic_name: "intro".into(),
                },
                TacticTransition {
                    from_state: 0,
                    to_state: 2,
                    tactic_name: "destruct".into(),
                },
                TacticTransition {
                    from_state: 2,
                    to_state: 3,
                    tactic_name: "exact".into(),
                },
            ],
            complete_states: HashSet::from([3]),
            valid_states: HashSet::from([0, 1, 2, 3]),
        };

        assert!(
            tree.proof_exists(),
            "EF(complete): there IS a path to proof"
        );
        assert!(
            !tree.proof_inevitable(),
            "AF(complete): NOT all paths lead to proof (branch 1 stuck)"
        );
    }

    #[test]
    fn test_proof_search_no_proof() {
        let tree = ProofSearchTree {
            n_states: 3,
            transitions: vec![
                TacticTransition {
                    from_state: 0,
                    to_state: 1,
                    tactic_name: "intro".into(),
                },
                TacticTransition {
                    from_state: 0,
                    to_state: 2,
                    tactic_name: "intro".into(),
                },
            ],
            complete_states: HashSet::new(),
            valid_states: HashSet::from([0, 1, 2]),
        };

        assert!(!tree.proof_exists(), "No complete states exist");
        assert!(!tree.alphaproof_soundness());
    }

    #[test]
    fn test_proof_search_invalid_step() {
        let tree = ProofSearchTree {
            n_states: 3,
            transitions: vec![
                TacticTransition {
                    from_state: 0,
                    to_state: 1,
                    tactic_name: "bad".into(),
                },
                TacticTransition {
                    from_state: 0,
                    to_state: 2,
                    tactic_name: "good".into(),
                },
            ],
            complete_states: HashSet::from([2]),
            valid_states: HashSet::from([0, 2]), // state 1 is NOT valid
        };

        assert!(
            tree.proof_exists(),
            "EF(complete) still true via good branch"
        );
        assert!(
            !tree.all_steps_valid(),
            "AG(valid) fails — state 1 is invalid"
        );
        assert!(
            tree.alphaproof_soundness(),
            "Vacuously true since AG(valid) is false"
        );
    }

    #[test]
    fn test_temporal_verdict() {
        let tree = ProofSearchTree {
            n_states: 5,
            transitions: vec![
                TacticTransition {
                    from_state: 0,
                    to_state: 1,
                    tactic_name: "intro".into(),
                },
                TacticTransition {
                    from_state: 0,
                    to_state: 2,
                    tactic_name: "cases".into(),
                },
                TacticTransition {
                    from_state: 1,
                    to_state: 3,
                    tactic_name: "exact".into(),
                },
                TacticTransition {
                    from_state: 2,
                    to_state: 4,
                    tactic_name: "simp".into(),
                },
            ],
            complete_states: HashSet::from([3, 4]),
            valid_states: HashSet::from([0, 1, 2, 3, 4]),
        };

        let verdict = analyze_proof_search(&tree);
        assert!(verdict.proof_reachable);
        assert!(verdict.all_valid);
        assert!(verdict.soundness);
        assert_eq!(verdict.search_space_size, 5);
        assert_eq!(verdict.n_complete, 2);
        assert_eq!(verdict.max_branching, 2); // state 0 has 2 branches
    }

    #[test]
    fn test_branching_factors() {
        let tree = ProofSearchTree {
            n_states: 4,
            transitions: vec![
                TacticTransition {
                    from_state: 0,
                    to_state: 1,
                    tactic_name: "a".into(),
                },
                TacticTransition {
                    from_state: 0,
                    to_state: 2,
                    tactic_name: "b".into(),
                },
                TacticTransition {
                    from_state: 0,
                    to_state: 3,
                    tactic_name: "c".into(),
                },
            ],
            complete_states: HashSet::from([3]),
            valid_states: HashSet::from([0, 1, 2, 3]),
        };

        let factors = tree.branching_factors();
        let root_branching = factors
            .iter()
            .find(|&&(w, _)| w == 0)
            .map(|&(_, b)| b)
            .unwrap();
        assert_eq!(root_branching, 3, "Root has 3 tactic branches");
    }
}
