// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l209__temporal_logic.rs bytes=34931 sha256=3b73bb555349e01687a3a8fb2c83e691058cf862fd325b54c015c38500fbe18b
//! --- yaml
//! title: temporal_logic
//! file_name: temporal_logic.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l209/temporal_logic.rs
//! lambda: L209
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: LTL/CTL Temporal Logic
//! substrate: Rust
//! version: 2
//! ---
//!
//! # L209 — Temporal Logic (LTL / CTL Model Checking)
//!
//! **Operator:** `(KripkeModel, TemporalFormula) → SatisfactionSet`
//!
//! Computes the set of worlds satisfying a temporal formula on a finite
//! Kripke model via fixed-point iteration (Tarski-Knaster).
//!
//! ## Temporal Operators
//!
//! | Symbol | Name       | Semantics                                      |
//! |--------|------------|-------------------------------------------------|
//! | □ φ    | Always     | φ holds at all future states on all paths (AG)  |
//! | ◇ φ    | Eventually | φ holds at some future state on some path (EF)  |
//! | X φ    | Next       | φ holds at the next state (EX)                  |
//! | φ U ψ  | Until      | φ holds until ψ becomes true (EU)               |
//!
//! Implements CTL branching-time semantics (state formulas):
//! - EX φ: ∃ successor satisfying φ
//! - EF φ: ∃ path reaching a state satisfying φ (= E[⊤ U φ])
//! - EG φ: ∃ path where φ holds globally
//! - AF φ: on all paths, φ is eventually reached (= ¬EG(¬φ))
//! - AG φ: on all paths, φ holds globally (= ¬EF(¬φ))
//!
//! ## Fixed-point characterizations
//! ```text
//! EF φ = μZ. (φ ∨ EX Z)     (least fixed point)
//! EG φ = νZ. (φ ∧ EX Z)     (greatest fixed point)
//! E[φ U ψ] = μZ. (ψ ∨ (φ ∧ EX Z))
//! AF φ = μZ. (φ ∨ AX Z)
//! AG φ = νZ. (φ ∧ AX Z)
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke Frame: accessibility relation)
//!        L202 (Kripke Model: frame + propositional valuation)
//! up   → L210 (μ-calculus: subsumes LTL/CTL via fixed-point operators)
//! peer → L071 (Topos: Ω as internal truth value for temporal propositions)
//! ```
//!
//! ## DM_101 Bridge: AlphaProof as Temporal Logic
//! ```text
//! Proof states     ↔ Kripke worlds W
//! Tactic applications ↔ Accessibility relation R
//! MCTS exploration ↔ Search for witness of ◇(proof_complete)
//! □(valid_step)    ↔ All transitions preserve proof validity
//! ```

use crate::ascent::lambdas::l201::kripke_frame::KripkeFrame;
use crate::ascent::lambdas::l202::kripke_model::KripkeModel;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;

// ============================================================================
// Temporal Formula AST
// ============================================================================

/// A CTL temporal formula (state formulas only).
///
/// The grammar:
/// ```text
/// φ ::= ⊤ | ⊥ | p | ¬φ | φ ∧ ψ | φ ∨ ψ | φ → ψ
///     | EX φ | AX φ | EF φ | AF φ | EG φ | AG φ
///     | E[φ U ψ] | A[φ U ψ]
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CTLFormula {
    /// Atomic proposition (variable name).
    Atom(String),
    /// ⊤ (verum).
    Top,
    /// ⊥ (falsum).
    Bot,
    /// ¬φ (negation).
    Not(Box<CTLFormula>),
    /// φ ∧ ψ (conjunction).
    And(Box<CTLFormula>, Box<CTLFormula>),
    /// φ ∨ ψ (disjunction).
    Or(Box<CTLFormula>, Box<CTLFormula>),
    /// φ → ψ (implication = ¬φ ∨ ψ).
    Implies(Box<CTLFormula>, Box<CTLFormula>),
    /// EX φ: ∃ a successor satisfying φ.
    EX(Box<CTLFormula>),
    /// AX φ: all successors satisfy φ.
    AX(Box<CTLFormula>),
    /// EF φ: ∃ a path reaching φ. (= E[⊤ U φ])
    EF(Box<CTLFormula>),
    /// AF φ: on all paths, φ is eventually reached. (= ¬EG(¬φ))
    AF(Box<CTLFormula>),
    /// EG φ: ∃ a path where φ holds globally.
    EG(Box<CTLFormula>),
    /// AG φ: on all paths, φ holds globally. (= ¬EF(¬φ))
    AG(Box<CTLFormula>),
    /// E[φ U ψ]: ∃ path where φ holds until ψ.
    EU(Box<CTLFormula>, Box<CTLFormula>),
    /// A[φ U ψ]: on all paths, φ holds until ψ.
    AU(Box<CTLFormula>, Box<CTLFormula>),
}

// ============================================================================
// Convenience constructors
// ============================================================================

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

// ============================================================================
// CTL Model Checker
// ============================================================================

/// Result of model checking: the set of worlds satisfying the formula.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SatisfactionResult {
    /// Worlds where the formula holds.
    pub sat_set: HashSet<usize>,
    /// Number of fixed-point iterations used (for EF/EG/EU/AF/AG/AU).
    pub iterations: usize,
}

/// Evaluate a CTL formula on a Kripke model, returning the satisfaction set.
///
/// This is the core model-checking algorithm (Emerson-Clarke, 1980).
/// All temporal operators are computed via fixed-point iteration over
/// the finite state space, guaranteeing termination in O(|W|·|φ|) steps.
pub fn check(model: &KripkeModel, formula: &CTLFormula) -> SatisfactionResult {
    let worlds: HashSet<usize> = model.frame.worlds.iter().copied().collect();
    let mut iterations = 0;

    let sat_set = eval(model, formula, &worlds, &mut iterations);
    SatisfactionResult {
        sat_set,
        iterations,
    }
}

/// Internal recursive evaluator.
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
            // φ → ψ = ¬φ ∨ ψ
            let not_phi = eval(model, phi, all_worlds, iterations);
            let not_phi: HashSet<usize> = all_worlds.difference(&not_phi).copied().collect();
            let b = eval(model, psi, all_worlds, iterations);
            not_phi.union(&b).copied().collect()
        }

        // EX φ: {w | ∃v: wRv ∧ v ∈ ⟦φ⟧}
        CTLFormula::EX(phi) => {
            let s = eval(model, phi, all_worlds, iterations);
            all_worlds
                .iter()
                .filter(|&&w| model.frame.accessible(w).iter().any(|v| s.contains(v)))
                .copied()
                .collect()
        }

        // AX φ: {w | ∀v: wRv → v ∈ ⟦φ⟧}
        CTLFormula::AX(phi) => {
            let s = eval(model, phi, all_worlds, iterations);
            all_worlds
                .iter()
                .filter(|&&w| {
                    let acc = model.frame.accessible(w);
                    // AX is vacuously true at dead ends (no successors)
                    acc.iter().all(|v| s.contains(v))
                })
                .copied()
                .collect()
        }

        // EF φ = μZ. (φ ∨ EX Z) — least fixed point
        CTLFormula::EF(phi) => {
            let s_phi = eval(model, phi, all_worlds, iterations);
            least_fixed_point(model, &s_phi, all_worlds, iterations)
        }

        // EG φ = νZ. (φ ∧ EX Z) — greatest fixed point
        CTLFormula::EG(phi) => {
            let s_phi = eval(model, phi, all_worlds, iterations);
            greatest_fixed_point(model, &s_phi, all_worlds, iterations)
        }

        // AF φ = ¬EG(¬φ)
        CTLFormula::AF(phi) => {
            let not_phi = CTLFormula::not((**phi).clone());
            let eg_not = eval(model, &CTLFormula::eg(not_phi), all_worlds, iterations);
            all_worlds.difference(&eg_not).copied().collect()
        }

        // AG φ = ¬EF(¬φ)
        CTLFormula::AG(phi) => {
            let not_phi = CTLFormula::not((**phi).clone());
            let ef_not = eval(model, &CTLFormula::ef(not_phi), all_worlds, iterations);
            all_worlds.difference(&ef_not).copied().collect()
        }

        // E[φ U ψ] = μZ. (ψ ∨ (φ ∧ EX Z))
        CTLFormula::EU(phi, psi) => {
            let s_phi = eval(model, phi, all_worlds, iterations);
            let s_psi = eval(model, psi, all_worlds, iterations);
            eu_fixed_point(model, &s_phi, &s_psi, all_worlds, iterations)
        }

        // A[φ U ψ] = ¬(E[¬ψ U (¬φ ∧ ¬ψ)] ∨ EG(¬ψ))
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

// ============================================================================
// Fixed-Point Computations
// ============================================================================

/// Least fixed point for EF: μZ. (base ∨ EX Z).
/// Iteratively adds worlds that can reach `base` via R.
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

/// Greatest fixed point for EG: νZ. (base ∧ EX Z).
/// Iteratively removes worlds that cannot continue satisfying `base`.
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

/// Fixed point for E[φ U ψ]: μZ. (ψ ∨ (φ ∧ EX Z)).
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

// ============================================================================
// Satisfaction Predicates
// ============================================================================

/// Check if world w satisfies formula φ in model M.
pub fn satisfies(model: &KripkeModel, w: usize, formula: &CTLFormula) -> bool {
    check(model, formula).sat_set.contains(&w)
}

/// Check if formula φ is valid in model M (true at ALL worlds).
pub fn is_valid(model: &KripkeModel, formula: &CTLFormula) -> bool {
    let result = check(model, formula);
    result.sat_set.len() == model.frame.worlds.len()
}

// ============================================================================
// Proof Search Frame Constructors (DM_101 Bridge)
// ============================================================================

/// A labeled transition in a proof search tree.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TacticTransition {
    pub from_state: usize,
    pub to_state: usize,
    pub tactic_name: String,
}

/// A proof search tree modeled as a Kripke structure.
///
/// Each world is a partial proof state. The accessibility relation
/// encodes tactic application: wRv means "applying some tactic at w
/// yields proof state v."
///
/// Propositions:
/// - "valid": the proof state is internally consistent
/// - "complete": the proof state has no remaining goals
/// - "stuck": no tactics are applicable (dead end)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofSearchTree {
    /// Number of proof states (worlds 0..n-1).
    pub n_states: usize,
    /// Labeled transitions (tactic applications).
    pub transitions: Vec<TacticTransition>,
    /// Set of states that are complete proofs.
    pub complete_states: HashSet<usize>,
    /// Set of states that are valid (proof-so-far is consistent).
    pub valid_states: HashSet<usize>,
}

impl ProofSearchTree {
    /// Convert to a KripkeModel for temporal logic analysis.
    pub fn to_kripke_model(&self) -> KripkeModel {
        let mut frame = KripkeFrame::new("ProofSearch");
        // Add all states as worlds
        (0..self.n_states).for_each(|w| frame.add_world(w));
        // Add tactic transitions as accessibility
        self.transitions
            .iter()
            .for_each(|t| frame.add_access(t.from_state, t.to_state));
        // Make reflexive at terminal (complete or stuck) states
        (0..self.n_states)
            .filter(|w| frame.accessible(*w).is_empty())
            .collect::<Vec<_>>()
            .into_iter()
            .for_each(|w| frame.add_access(w, w));

        let mut model = KripkeModel::new(frame);

        // Set propositional valuations
        self.complete_states
            .iter()
            .for_each(|&w| model.set_true("complete", w));
        self.valid_states
            .iter()
            .for_each(|&w| model.set_true("valid", w));

        // Mark dead ends (no non-self transitions)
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

    /// DM_101 §4: Does there EXIST a path from the initial state
    /// to a complete proof? (= EF(complete) at state 0)
    pub fn proof_exists(&self) -> bool {
        let model = self.to_kripke_model();
        satisfies(&model, 0, &CTLFormula::ef(CTLFormula::atom("complete")))
    }

    /// DM_101 §4: Do ALL paths from the initial state eventually
    /// reach a complete proof? (= AF(complete) at state 0)
    pub fn proof_inevitable(&self) -> bool {
        let model = self.to_kripke_model();
        satisfies(&model, 0, &CTLFormula::af(CTLFormula::atom("complete")))
    }

    /// DM_101 §4: Are ALL reachable states valid?
    /// (= AG(valid) at state 0)
    pub fn all_steps_valid(&self) -> bool {
        let model = self.to_kripke_model();
        satisfies(&model, 0, &CTLFormula::ag(CTLFormula::atom("valid")))
    }

    /// DM_101 §4: The core AlphaProof characterization:
    /// □(valid) → ◇(complete)
    /// "If every step is valid, then a proof is eventually found."
    ///
    /// In CTL: AG(valid) → EF(complete), checked at initial state 0.
    pub fn alphaproof_soundness(&self) -> bool {
        let model = self.to_kripke_model();
        let formula = CTLFormula::implies(
            CTLFormula::ag(CTLFormula::atom("valid")),
            CTLFormula::ef(CTLFormula::atom("complete")),
        );
        satisfies(&model, 0, &formula)
    }

    /// Branching factor at each state: |{v : wRv}|.
    /// This is the "number of applicable tactics" — the search space
    /// that MCTS must navigate.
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

// ============================================================================
// Model Checking Verdict (for integration with L101 coherence)
// ============================================================================

/// Full temporal analysis of a proof search tree.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TemporalVerdict {
    /// EF(complete) at root: ∃ a path to a proof.
    pub proof_reachable: bool,
    /// AF(complete) at root: all paths lead to a proof.
    pub proof_inevitable: bool,
    /// AG(valid) at root: all reachable states are valid.
    pub all_valid: bool,
    /// AG(valid) → EF(complete): the AlphaProof soundness property.
    pub soundness: bool,
    /// Total worlds in the proof search space.
    pub search_space_size: usize,
    /// Maximum branching factor.
    pub max_branching: usize,
    /// Number of complete proof states found.
    pub n_complete: usize,
    /// Number of stuck (dead-end, non-complete) states.
    pub n_stuck: usize,
}

/// Perform a full temporal analysis of a proof search tree.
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

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l201::kripke_frame::{chain_frame, s5_frame};

    // ─── Basic propositional logic ───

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

    // ─── EX / AX ───

    #[test]
    fn test_ex_on_chain() {
        // Chain: 0 → 1 → 2 → 3 (reflexive)
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        model.set_true("goal", 3);

        // EX(goal) holds at world 2 (since 2→3 and goal@3)
        let result = check(&model, &CTLFormula::ex(CTLFormula::atom("goal")));
        assert!(result.sat_set.contains(&2));
        assert!(result.sat_set.contains(&3)); // 3→3 (reflexive) and goal@3
        assert!(!result.sat_set.contains(&0));
    }

    #[test]
    fn test_ax_on_chain() {
        // AX(p) at world w: ALL successors satisfy p
        let frame = chain_frame(2);
        let mut model = KripkeModel::new(frame);
        model.set_true("p", 1);
        model.set_true("p", 2);

        // World 0 has successors {0, 1}. p@1 but ¬p@0 → AX(p) fails at 0
        let result = check(&model, &CTLFormula::ax(CTLFormula::atom("p")));
        assert!(!result.sat_set.contains(&0));
    }

    // ─── EF / AF ───

    #[test]
    fn test_ef_reachability() {
        // Chain: 0 → 1 → 2 → 3
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        model.set_true("goal", 3);

        // EF(goal) should hold at ALL worlds (all can reach 3)
        let result = check(&model, &CTLFormula::ef(CTLFormula::atom("goal")));
        assert!(result.sat_set.contains(&0));
        assert!(result.sat_set.contains(&1));
        assert!(result.sat_set.contains(&2));
        assert!(result.sat_set.contains(&3));
    }

    #[test]
    fn test_ef_unreachable() {
        // Two disconnected components: 0→1, 2→3. goal only at 3.
        let mut frame = KripkeFrame::new("disconnected");
        (0..4).for_each(|w| frame.add_world(w));
        frame.add_access(0, 1);
        frame.add_access(2, 3);
        let mut model = KripkeModel::new(frame);
        model.set_true("goal", 3);

        let result = check(&model, &CTLFormula::ef(CTLFormula::atom("goal")));
        // Only 2 and 3 can reach goal
        assert!(!result.sat_set.contains(&0));
        assert!(!result.sat_set.contains(&1));
        assert!(result.sat_set.contains(&2));
        assert!(result.sat_set.contains(&3));
    }

    #[test]
    fn test_af_on_linear_chain() {
        // AF(goal) on a linear chain where every path eventually reaches goal
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        model.set_true("goal", 3);

        // AF(goal) at 0: on ALL paths from 0, goal is eventually reached
        // But chain_frame is reflexive, so from 0 you can loop at 0 forever!
        // Therefore AF(goal) should NOT hold at 0.
        let result = check(&model, &CTLFormula::af(CTLFormula::atom("goal")));
        // goal@3 and 3 is reflexive → AF(goal)@3 ✓
        assert!(result.sat_set.contains(&3));
    }

    // ─── EG / AG ───

    #[test]
    fn test_eg_on_cycle() {
        // Cycle: 0 → 1 → 2 → 0. p holds at all three.
        let mut frame = KripkeFrame::new("cycle");
        (0..3).for_each(|w| frame.add_world(w));
        frame.add_access(0, 1);
        frame.add_access(1, 2);
        frame.add_access(2, 0);
        let mut model = KripkeModel::new(frame);
        model.set_true("p", 0);
        model.set_true("p", 1);
        model.set_true("p", 2);

        // EG(p): there exists a path where p holds globally → the cycle itself!
        let result = check(&model, &CTLFormula::eg(CTLFormula::atom("p")));
        assert_eq!(result.sat_set.len(), 3);
    }

    #[test]
    fn test_ag_valid() {
        // AG(valid) on a frame where all worlds are valid
        let frame = chain_frame(3);
        let mut model = KripkeModel::new(frame);
        (0..=3).for_each(|w| model.set_true("valid", w));

        assert!(is_valid(&model, &CTLFormula::ag(CTLFormula::atom("valid"))));
    }

    // ─── E[φ U ψ] ───

    #[test]
    fn test_eu_until() {
        // Chain: 0→1→2→3. p holds at 0,1,2. goal at 3.
        // E[p U goal] should hold at 0,1,2,3.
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

    // ─── Implication ───

    #[test]
    fn test_implication_tautology() {
        // p → p is a tautology
        let model = KripkeModel::new(s5_frame(3));
        let formula = CTLFormula::implies(CTLFormula::atom("p"), CTLFormula::atom("p"));
        assert!(is_valid(&model, &formula));
    }

    // ─── DM_101: Proof Search Tree ───

    #[test]
    fn test_proof_search_simple_success() {
        // Simple tree: 0 →[intro] 1 →[apply] 2 (complete)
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
        // Branching: 0 →[intro] 1, 0 →[destruct] 2
        // Only branch 2 leads to completion: 2 →[exact] 3 (complete)
        // Branch 1 is stuck.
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
        // Dead end: 0 → 1, 0 → 2. Neither is complete.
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
        // AG(valid) → EF(complete): valid is true everywhere but complete nowhere.
        // AG(valid) = true, EF(complete) = false → implication false.
        assert!(!tree.alphaproof_soundness());
    }

    #[test]
    fn test_proof_search_invalid_step() {
        // Tree with an invalid step: 0 →[bad_tactic] 1 (invalid), 0 →[good] 2 (complete)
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
        // AG(valid) is false, so AG(valid)→EF(complete) is vacuously true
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l209__temporal_logic.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__temporal_logic.rs bytes=24135 sha256=a8ff0c163c2d69efa77baf2dc300534c36c1b187cd9b73e769c5050b2c421974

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__temporal_logic.rs
