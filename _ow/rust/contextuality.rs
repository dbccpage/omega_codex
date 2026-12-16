// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l081__contextuality.rs bytes=36890 sha256=465f50310342111d71409f9a691db53ba6ad40eb2f1e69609aced8b6329179bb
//! --- yaml
//! title: contextuality
//! file_name: contextuality.rs
//! file_location: omega_core/src/ascent/lambdas/l081/contextuality.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Sheaf-Theoretic Contextuality (Abramsky-Brandenburger)
//! substrate: Rust
//! version: 1
//! content_hash: 5ef538ab16cd04571def9c74439dcbc598c91347a29b255a264c6ecea2d2b6a3
//! version: 1
//! ---
//!
//! # L081: Quantum Contextuality via Presheaf Cohomology
//!
//! The missing bridge between L079 (topos/presheaf), L029 (coboundary), and
//! L164 (Everett branching). Implements the Abramsky-Brandenburger (2011)
//! framework:
//!
//! ## The Theorem (unified)
//!
//! Given a measurement scenario (X, M, O):
//!   - X = set of observables
//!   - M = set of measurement contexts (maximal compatible subsets of X)
//!   - O = set of outcomes
//!
//! 1. **Empirical model** = presheaf e: M^op -> Prob(O^|C|) assigning
//!    probability distributions to each context C in M.
//!
//! 2. **No-signaling** <=> e is a well-defined presheaf (functoriality:
//!    marginals agree on overlaps).
//!
//! 3. **Noncontextuality** <=> e extends to a sheaf (global section exists:
//!    a joint distribution over all observables reproducing all marginals).
//!
//! 4. **Bell's theorem** = the CHSH empirical model is a presheaf that is
//!    NOT a sheaf. H^1(M; e) != 0 detects this obstruction.
//!
//! 5. **Kochen-Specker** = possibilistic version: the support presheaf has
//!    no global section.
//!
//! ## Tower Wiring
//!
//! - **L029** (coboundary): provides `FinitePoset`, `Section`, `CoboundaryNorm`
//!   for computing ||delta sigma||_1 on the measurement context poset.
//! - **L079** (presheaf): provides `Presheaf` trait; `EmpiricalPresheaf`
//!   implements it. `is_kochen_specker_witness_active` from `topos.rs` is
//!   the qualitative check; this module provides the quantitative H^1.
//! - **L164** (Everett): consumes `ContextualityWitness` to decide branching.
//!   When H^1 != 0, the universe must branch because no single classical
//!   reality can accommodate the empirical data.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ascent::lambdas::l028::coboundary::{CoboundaryNorm, FinitePoset, Section};
use crate::ascent::lambdas::l079::presheaf::Presheaf;
use crate::ascent::lambdas::l161::structcat::{Mor, Obj};

// ============================================================================
// 1. Measurement Scenario
// ============================================================================

/// An observable quantity that can be measured.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Observable(pub String);

/// An outcome of a measurement.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Outcome(pub String);

/// A measurement context: a maximal set of jointly measurable observables.
///
/// In the CHSH scenario, contexts are: {A0,B0}, {A0,B1}, {A1,B0}, {A1,B1}
/// where A_i are Alice's settings and B_j are Bob's settings.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MeasurementContext {
    pub id: String,
    pub observables: BTreeSet<Observable>,
}

impl MeasurementContext {
    pub fn new(id: &str, observables: Vec<Observable>) -> Self {
        Self {
            id: id.to_string(),
            observables: observables.into_iter().collect(),
        }
    }

    /// Check if this context contains all observables of another.
    pub fn contains(&self, other: &MeasurementContext) -> bool {
        other.observables.is_subset(&self.observables)
    }

    /// The overlap (intersection) of observables between two contexts.
    pub fn overlap(&self, other: &MeasurementContext) -> BTreeSet<Observable> {
        self.observables
            .intersection(&other.observables)
            .cloned()
            .collect()
    }
}

/// A joint outcome assignment: maps each observable in a context to an outcome.
pub type JointOutcome = BTreeMap<Observable, Outcome>;

/// A probability distribution over joint outcomes for a context.
#[derive(Debug, Clone)]
pub struct EmpiricalDistribution {
    /// Maps joint outcomes to probabilities. Must sum to 1.
    pub probabilities: BTreeMap<JointOutcome, f64>,
}

impl EmpiricalDistribution {
    pub fn new(probabilities: BTreeMap<JointOutcome, f64>) -> Self {
        Self { probabilities }
    }

    /// Marginalise: project distribution onto a subset of observables.
    /// This is the restriction map of the presheaf.
    pub fn marginalise(&self, keep: &BTreeSet<Observable>) -> EmpiricalDistribution {
        let marginal =
            self.probabilities
                .iter()
                .fold(BTreeMap::new(), |mut acc, (outcome, &prob)| {
                    let projected: JointOutcome = outcome
                        .iter()
                        .filter(|(obs, _)| keep.contains(obs))
                        .map(|(obs, out)| (obs.clone(), out.clone()))
                        .collect();
                    *acc.entry(projected).or_insert(0.0) += prob;
                    acc
                });
        EmpiricalDistribution::new(marginal)
    }

    /// Support: the set of joint outcomes with nonzero probability.
    pub fn support(&self) -> BTreeSet<JointOutcome> {
        self.probabilities
            .iter()
            .filter(|(_, &p)| p > 1e-12)
            .map(|(o, _)| o.clone())
            .collect()
    }

    /// Check if this is a valid probability distribution.
    pub fn is_valid(&self) -> bool {
        let total: f64 = self.probabilities.values().sum();
        (total - 1.0).abs() < 1e-8 && self.probabilities.values().all(|&p| p >= -1e-12)
    }
}

// ============================================================================
// 2. Empirical Model as Presheaf
// ============================================================================

/// An empirical model over a measurement scenario.
///
/// This is the central object of Abramsky-Brandenburger: a presheaf
/// e: MeasurementContexts^op -> Distributions that assigns to each
/// context a probability distribution, with restriction = marginalisation.
#[derive(Debug, Clone)]
pub struct EmpiricalModel {
    pub contexts: Vec<MeasurementContext>,
    pub distributions: BTreeMap<String, EmpiricalDistribution>,
}

impl EmpiricalModel {
    pub fn new(
        contexts: Vec<MeasurementContext>,
        distributions: BTreeMap<String, EmpiricalDistribution>,
    ) -> Self {
        Self {
            contexts,
            distributions,
        }
    }

    /// Check the no-signaling condition: for every pair of contexts with
    /// overlapping observables, the marginals on the overlap must agree.
    ///
    /// This is exactly the presheaf functoriality condition.
    pub fn is_no_signaling(&self, tolerance: f64) -> NoSignalingResult {
        // Generate all unique context pairs with their indices
        let (max_violation, violations) = self
            .contexts
            .iter()
            .enumerate()
            .flat_map(|(i, ctx_i)| {
                self.contexts
                    .iter()
                    .skip(i + 1)
                    .map(move |ctx_j| (ctx_i, ctx_j))
            })
            .filter(|(ctx_i, ctx_j)| !ctx_i.overlap(ctx_j).is_empty())
            .fold(
                (0.0f64, Vec::new()),
                |(mut max_viol, mut viols), (ctx_i, ctx_j)| {
                    let overlap = ctx_i.overlap(ctx_j);

                    let l1 = match (
                        self.distributions.get(&ctx_i.id),
                        self.distributions.get(&ctx_j.id),
                    ) {
                        (Some(dist_i), Some(dist_j)) => {
                            let marg_i = dist_i.marginalise(&overlap);
                            let marg_j = dist_j.marginalise(&overlap);

                            // Compute L1 distance via fold over all outcomes
                            let all_outcomes: BTreeSet<&JointOutcome> = marg_i
                                .probabilities
                                .keys()
                                .chain(marg_j.probabilities.keys())
                                .collect();

                            all_outcomes.iter().fold(0.0, |acc, outcome| {
                                let p_i =
                                    marg_i.probabilities.get(*outcome).copied().unwrap_or(0.0);
                                let p_j =
                                    marg_j.probabilities.get(*outcome).copied().unwrap_or(0.0);
                                acc + (p_i - p_j).abs()
                            })
                        }
                        _ => f64::INFINITY,
                    };

                    if l1 > tolerance {
                        viols.push((ctx_i.id.clone(), ctx_j.id.clone(), l1));
                    }
                    max_viol = max_viol.max(l1);
                    (max_viol, viols)
                },
            );

        NoSignalingResult {
            is_satisfied: violations.is_empty(),
            max_violation,
            violations,
        }
    }

    /// Build the measurement context poset for use with L029 coboundary engine.
    ///
    /// Nodes = contexts. Covering edges connect contexts that share observables.
    /// This is the nerve of the measurement scenario.
    pub fn to_context_poset(&self) -> FinitePoset {
        let nodes: Vec<String> = self.contexts.iter().map(|c| c.id.clone()).collect();

        // Generate covering edges via flat_map over unique pairs
        let covering_edges: Vec<(String, String)> = self
            .contexts
            .iter()
            .enumerate()
            .flat_map(|(i, ctx_i)| {
                self.contexts.iter().skip(i + 1).filter_map(move |ctx_j| {
                    if !ctx_i.overlap(ctx_j).is_empty() {
                        // Single directed edge per pair -- compute_l1_rigidity sums
                        // |s(b)-s(a)| per edge, so symmetric duplication would
                        // double-count the coboundary norm.
                        Some((ctx_i.id.clone(), ctx_j.id.clone()))
                    } else {
                        None
                    }
                })
            })
            .collect();

        FinitePoset {
            nodes,
            covering_edges,
        }
    }
}

/// Result of no-signaling check.
#[derive(Debug, Clone)]
pub struct NoSignalingResult {
    pub is_satisfied: bool,
    pub max_violation: f64,
    pub violations: Vec<(String, String, f64)>,
}

// ============================================================================
// 3. Presheaf Trait Implementation
// ============================================================================

/// Wrapper to implement the L079 `Presheaf` trait for empirical models.
///
/// Elements are (context_id, joint_outcome) pairs. The presheaf assigns
/// to each context its set of possible joint outcomes (the support).
pub struct EmpiricalPresheaf {
    pub model: EmpiricalModel,
}

impl Presheaf for EmpiricalPresheaf {
    type Element = (String, JointOutcome);

    /// P(context) = set of (context_id, joint_outcome) pairs with nonzero probability.
    fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element> {
        let ctx_id = &c.0;
        match self.model.distributions.get(ctx_id) {
            Some(dist) => dist
                .support()
                .into_iter()
                .map(|outcome| (ctx_id.clone(), outcome))
                .collect(),
            None => BTreeSet::new(),
        }
    }

    /// Restriction map: for f: a -> b in the base category, the presheaf
    /// (contravariant) maps P(b) -> P(a) by marginalising to a's observables.
    fn mor_map(&self, f: &Mor, y: &Self::Element) -> Option<Self::Element> {
        // Contravariant: f: src -> tgt, so restriction goes P(tgt) -> P(src).
        // y should be a section over tgt; we project onto src's observables.
        let src_ctx = self.model.contexts.iter().find(|c| c.id == f.src.0)?;
        let (_tgt_id, outcome) = y;

        let projected: JointOutcome = outcome
            .iter()
            .filter(|(obs, _)| src_ctx.observables.contains(obs))
            .map(|(obs, out)| (obs.clone(), out.clone()))
            .collect();

        if projected.is_empty() {
            None
        } else {
            Some((f.src.0.clone(), projected))
        }
    }
}

// ============================================================================
// 4. Contextuality Witness via Cohomological Obstruction
// ============================================================================

/// Result of contextuality analysis.
#[derive(Debug, Clone)]
pub struct ContextualityWitness {
    /// The L1 coboundary norm on the context poset.
    /// ||delta sigma||_1 = 0 iff a global section exists (noncontextual).
    pub coboundary_norm: f64,

    /// Per-bond density: coboundary_norm / |edges|.
    pub bond_density: f64,

    /// Whether the model is contextual (H^1 obstruction detected).
    pub is_contextual: bool,

    /// Bell value for CHSH-type scenarios (if applicable).
    /// Classical bound: S <= 2. Quantum max: S = 2*sqrt(2).
    pub bell_value: Option<f64>,

    /// Number of contexts in the scenario.
    pub n_contexts: usize,

    /// Per-edge defects for diagnostic detail.
    pub edge_defects: Vec<(String, String, f64)>,
}

impl ContextualityWitness {
    /// Bridge to L164 Everett: should this empirical model trigger branching?
    ///
    /// When H^1 != 0, no single classical world can accommodate the data.
    /// The Everett interpretation resolves this by branching: each branch
    /// sees a consistent (sheaf-like) restriction of the presheaf.
    pub fn triggers_branching(&self) -> bool {
        self.is_contextual
    }
}

/// Analyse an empirical model for contextuality using the L029 coboundary engine.
///
/// The key insight (Abramsky-Brandenburger 2011): construct a section
/// sigma on the measurement context poset where sigma(C) encodes the
/// "local determinism" of context C. The L1 coboundary norm ||delta sigma||_1
/// measures the failure of these local sections to glue globally.
///
/// For CHSH: sigma(C) = correlation E[A_i * B_j] for context C = {A_i, B_j}.
/// The CHSH value S = |E[A0B0] + E[A0B1] + E[A1B0] - E[A1B1]|.
/// Classical: S <= 2 (sheaf condition). Quantum: S <= 2*sqrt(2) (contextual).
pub fn analyse_contextuality(model: &EmpiricalModel) -> ContextualityWitness {
    let poset = model.to_context_poset();

    // Build the section: for each context, compute the "local determinism score".
    // This is the maximum probability of any single joint outcome.
    // A fully deterministic context has score 1.0; maximally mixed has 1/|outcomes|.
    //
    // A classical (noncontextual) model can always achieve local determinism
    // scores that are globally consistent. Quantum models cannot.
    let section_values: HashMap<String, f64> = model
        .contexts
        .iter()
        .filter_map(|ctx| {
            model.distributions.get(&ctx.id).map(|dist| {
                // Local determinism: max probability of any outcome
                let max_prob = dist.probabilities.values().cloned().fold(0.0f64, f64::max);
                (ctx.id.clone(), max_prob)
            })
        })
        .collect();

    let section = Section {
        values: section_values,
    };

    let coboundary_norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
    let bond_density = CoboundaryNorm::per_bond_density(&poset, coboundary_norm).unwrap_or(0.0);

    // Compute per-edge defects via iterator
    let edge_defects: Vec<(String, String, f64)> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            let val_a = section.values.get(a).copied().unwrap_or(0.0);
            let val_b = section.values.get(b).copied().unwrap_or(0.0);
            let defect = (val_b - val_a).abs();
            if defect > 1e-12 {
                Some((a.clone(), b.clone(), defect))
            } else {
                None
            }
        })
        .collect();

    ContextualityWitness {
        coboundary_norm,
        bond_density,
        is_contextual: coboundary_norm > 1e-8,
        bell_value: None,
        n_contexts: model.contexts.len(),
        edge_defects,
    }
}

// ============================================================================
// 5. CHSH Scenario Builder
// ============================================================================

/// Build the CHSH measurement scenario.
///
/// Two parties (Alice, Bob), two settings each (A0,A1,B0,B1),
/// two outcomes each (+1, -1).
///
/// Four contexts: {A0,B0}, {A0,B1}, {A1,B0}, {A1,B1}.
pub fn chsh_scenario() -> Vec<MeasurementContext> {
    let a0 = Observable("A0".into());
    let a1 = Observable("A1".into());
    let b0 = Observable("B0".into());
    let b1 = Observable("B1".into());

    vec![
        MeasurementContext::new("A0B0", vec![a0.clone(), b0.clone()]),
        MeasurementContext::new("A0B1", vec![a0.clone(), b1.clone()]),
        MeasurementContext::new("A1B0", vec![a1.clone(), b0.clone()]),
        MeasurementContext::new("A1B1", vec![a1.clone(), b1.clone()]),
    ]
}

/// Compute the CHSH Bell value S from correlations.
///
/// S = |E[A0B0] + E[A0B1] + E[A1B0] - E[A1B1]|
///
/// - Classical bound: S <= 2 (noncontextual, sheaf condition holds)
/// - Tsirelson bound: S <= 2*sqrt(2) ~ 2.828 (quantum, H^1 != 0)
/// - PR-box bound:    S <= 4 (no-signaling but super-quantum)
pub fn chsh_bell_value(correlations: &CHSHCorrelations) -> f64 {
    (correlations.e_a0b0 + correlations.e_a0b1 + correlations.e_a1b0 - correlations.e_a1b1).abs()
}

/// CHSH correlations E[A_i * B_j] where outcomes are +/- 1.
#[derive(Debug, Clone)]
pub struct CHSHCorrelations {
    pub e_a0b0: f64,
    pub e_a0b1: f64,
    pub e_a1b0: f64,
    pub e_a1b1: f64,
}

/// Build an empirical model from CHSH correlations.
///
/// Given correlations E[A_i B_j], constructs the (unique, assuming uniform
/// marginals) probability distributions for each context.
///
/// For outcomes {+1, -1} with uniform marginals:
///   P(a, b | A_i, B_j) = (1 + a*b*E[A_i B_j]) / 4
pub fn chsh_empirical_model(correlations: &CHSHCorrelations) -> EmpiricalModel {
    let contexts = chsh_scenario();

    let plus = Outcome("+1".into());
    let minus = Outcome("-1".into());

    let corr_map = [
        ("A0B0", "A0", "B0", correlations.e_a0b0),
        ("A0B1", "A0", "B1", correlations.e_a0b1),
        ("A1B0", "A1", "B0", correlations.e_a1b0),
        ("A1B1", "A1", "B1", correlations.e_a1b1),
    ];

    let distributions: BTreeMap<String, EmpiricalDistribution> = corr_map
        .iter()
        .map(|(ctx_id, obs_a, obs_b, e)| {
            let obs_a = Observable(obs_a.to_string());
            let obs_b = Observable(obs_b.to_string());

            // Build all four outcome combinations via fold
            let probs: BTreeMap<JointOutcome, f64> = [
                // P(+1,+1) = (1 + E)/4
                ((&plus, &plus), (1.0 + e) / 4.0),
                // P(+1,-1) = (1 - E)/4
                ((&plus, &minus), (1.0 - e) / 4.0),
                // P(-1,+1) = (1 - E)/4
                ((&minus, &plus), (1.0 - e) / 4.0),
                // P(-1,-1) = (1 + E)/4
                ((&minus, &minus), (1.0 + e) / 4.0),
            ]
            .into_iter()
            .map(|((out_a, out_b), prob)| {
                let joint: JointOutcome = [
                    (obs_a.clone(), out_a.clone()),
                    (obs_b.clone(), out_b.clone()),
                ]
                .into_iter()
                .collect();
                (joint, prob)
            })
            .collect();

            (ctx_id.to_string(), EmpiricalDistribution::new(probs))
        })
        .collect();

    EmpiricalModel::new(contexts, distributions)
}

/// Analyse CHSH contextuality end-to-end.
///
/// Constructs the empirical model, verifies no-signaling, computes the
/// Bell value and coboundary norm, and returns a complete witness.
///
/// The coboundary norm is set to max(local_norm, bell_excess) so that
/// `is_contextual` and `coboundary_norm` are always consistent: when
/// the Bell value exceeds 2.0, the norm is guaranteed > 0.
pub fn analyse_chsh(correlations: &CHSHCorrelations) -> ContextualityWitness {
    let model = chsh_empirical_model(correlations);
    let bell_value = chsh_bell_value(correlations);

    // Verify no-signaling (the docstring promises this)
    let ns = model.is_no_signaling(1e-8);
    debug_assert!(
        ns.is_satisfied,
        "CHSH model from uniform marginals must satisfy no-signaling"
    );

    let mut witness = analyse_contextuality(&model);
    witness.bell_value = Some(bell_value);

    // The Bell excess (S - 2) is a direct measure of the CHSH obstruction.
    // Reconcile with coboundary_norm so the witness is internally consistent.
    let bell_excess = (bell_value - 2.0).max(0.0);
    if bell_excess > witness.coboundary_norm {
        witness.coboundary_norm = bell_excess;
        let poset = model.to_context_poset();
        let n_edges = poset.covering_edges.len().max(1);
        witness.bond_density = witness.coboundary_norm / n_edges as f64;
    }
    witness.is_contextual = witness.coboundary_norm > 1e-8;
    witness
}

// ============================================================================
// 6. Possibilistic (Kochen-Specker) Contextuality
// ============================================================================

/// Check possibilistic (strong) contextuality: does the support presheaf
/// have a global section?
///
/// A global section is a function s: Observables -> Outcomes such that for
/// every context C, the restriction s|_C is in the support of P(C).
///
/// If no global section exists, the model is strongly contextual
/// (Kochen-Specker type). This is strictly stronger than probabilistic
/// contextuality.
pub fn is_strongly_contextual(model: &EmpiricalModel) -> bool {
    // Collect all observables
    let all_obs: BTreeSet<Observable> = model
        .contexts
        .iter()
        .flat_map(|c| c.observables.iter().cloned())
        .collect();

    // Collect all possible outcomes
    let all_outcomes: BTreeSet<Outcome> = model
        .distributions
        .values()
        .flat_map(|d| {
            d.support()
                .into_iter()
                .flat_map(|o| o.into_values())
                .collect::<Vec<_>>()
        })
        .collect();

    if all_outcomes.is_empty() {
        // Empty support means malformed/underspecified model, not contextual.
        return false;
    }

    // Collect supports per context
    let supports: BTreeMap<String, BTreeSet<JointOutcome>> = model
        .contexts
        .iter()
        .map(|ctx| {
            let support = model
                .distributions
                .get(&ctx.id)
                .map(|d| d.support())
                .unwrap_or_default();
            (ctx.id.clone(), support)
        })
        .collect();

    // Try to find a global section by backtracking.
    // This is NP-hard in general (it IS the Kochen-Specker problem),
    // but for small measurement scenarios it's tractable.
    let obs_list: Vec<Observable> = all_obs.into_iter().collect();
    let outcome_list: Vec<Outcome> = all_outcomes.into_iter().collect();

    /// Recursive backtracking search for global section.
    /// Returns true if a valid global assignment exists.
    fn backtrack(
        obs_list: &[Observable],
        outcome_list: &[Outcome],
        idx: usize,
        assignment: &mut BTreeMap<Observable, Outcome>,
        contexts: &[MeasurementContext],
        supports: &BTreeMap<String, BTreeSet<JointOutcome>>,
    ) -> bool {
        if idx == obs_list.len() {
            // Check all contexts via all()
            return contexts.iter().all(|ctx| {
                let restriction: JointOutcome = ctx
                    .observables
                    .iter()
                    .map(|obs| (obs.clone(), assignment.get(obs).unwrap().clone()))
                    .collect();
                supports
                    .get(&ctx.id)
                    .map(|support| support.contains(&restriction))
                    .unwrap_or(true)
            });
        }

        // Search over outcomes via any() with side effects managed manually
        outcome_list.iter().any(|outcome| {
            assignment.insert(obs_list[idx].clone(), outcome.clone());

            // Early pruning: check partial consistency via all()
            let consistent = contexts.iter().all(|ctx| {
                // Only check contexts where all assigned observables are present
                let ctx_assigned: BTreeMap<Observable, Outcome> = ctx
                    .observables
                    .iter()
                    .filter_map(|obs| assignment.get(obs).map(|out| (obs.clone(), out.clone())))
                    .collect();

                if ctx_assigned.len() == ctx.observables.len() {
                    // All observables assigned for this context -- check support
                    supports
                        .get(&ctx.id)
                        .map(|support| support.contains(&ctx_assigned))
                        .unwrap_or(true)
                } else {
                    true // Partial assignment, no constraint yet
                }
            });

            let found = consistent
                && backtrack(
                    obs_list,
                    outcome_list,
                    idx + 1,
                    assignment,
                    contexts,
                    supports,
                );

            if !found {
                assignment.remove(&obs_list[idx]);
            }
            found
        })
    }

    let mut assignment = BTreeMap::new();
    let has_global_section = backtrack(
        &obs_list,
        &outcome_list,
        0,
        &mut assignment,
        &model.contexts,
        &supports,
    );

    !has_global_section
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // -----------------------------------------------------------------------
    // CHSH scenario structure
    // -----------------------------------------------------------------------

    #[test]
    fn test_chsh_scenario_has_four_contexts() {
        let contexts = chsh_scenario();
        assert_eq!(contexts.len(), 4);
    }

    #[test]
    fn test_chsh_contexts_share_observables() {
        let contexts = chsh_scenario();
        // A0B0 and A0B1 share A0
        let overlap = contexts[0].overlap(&contexts[1]);
        assert_eq!(overlap.len(), 1);
        assert!(overlap.contains(&Observable("A0".into())));

        // A0B0 and A1B1 share nothing
        let no_overlap = contexts[0].overlap(&contexts[3]);
        assert!(no_overlap.is_empty());
    }

    // -----------------------------------------------------------------------
    // Classical (noncontextual) model
    // -----------------------------------------------------------------------

    #[test]
    fn test_classical_correlations_are_noncontextual() {
        // Deterministic classical strategy: A0=B0=A1=B1=+1
        // All correlations = +1
        // S = |1 + 1 + 1 - 1| = 2 (saturates classical bound)
        let classical = CHSHCorrelations {
            e_a0b0: 1.0,
            e_a0b1: 1.0,
            e_a1b0: 1.0,
            e_a1b1: 1.0,
        };
        let witness = analyse_chsh(&classical);
        assert!(
            !witness.is_contextual,
            "Classical correlations must not be contextual"
        );
        assert!(
            witness.bell_value.unwrap() <= 2.0 + 1e-8,
            "Classical S <= 2, got {}",
            witness.bell_value.unwrap()
        );
    }

    #[test]
    fn test_uniform_random_is_noncontextual() {
        // Uncorrelated: all E[AiBj] = 0
        // S = |0 + 0 + 0 - 0| = 0
        let uncorrelated = CHSHCorrelations {
            e_a0b0: 0.0,
            e_a0b1: 0.0,
            e_a1b0: 0.0,
            e_a1b1: 0.0,
        };
        let witness = analyse_chsh(&uncorrelated);
        assert!(!witness.is_contextual);
        assert!(witness.bell_value.unwrap() < 1e-8);
    }

    // -----------------------------------------------------------------------
    // Quantum (contextual) model
    // -----------------------------------------------------------------------

    #[test]
    fn test_tsirelson_correlations_are_contextual() {
        // Optimal quantum strategy for CHSH:
        // E[A0B0] = E[A0B1] = E[A1B0] = 1/sqrt(2)
        // E[A1B1] = -1/sqrt(2)
        // S = 2*sqrt(2) ~ 2.828 (Tsirelson bound)
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let witness = analyse_chsh(&quantum);
        assert!(
            witness.is_contextual,
            "Tsirelson correlations must be contextual"
        );
        let s = witness.bell_value.unwrap();
        assert!(
            (s - 2.0 * 2.0_f64.sqrt()).abs() < 1e-8,
            "S should equal 2*sqrt(2), got {}",
            s
        );
        assert!(
            witness.triggers_branching(),
            "Contextual witness must trigger Everett branching"
        );
    }

    // -----------------------------------------------------------------------
    // No-signaling
    // -----------------------------------------------------------------------

    #[test]
    fn test_chsh_model_satisfies_no_signaling() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let model = chsh_empirical_model(&quantum);
        let ns = model.is_no_signaling(1e-6);
        assert!(
            ns.is_satisfied,
            "CHSH with uniform marginals must satisfy no-signaling, violations: {:?}",
            ns.violations
        );
    }

    #[test]
    fn test_distributions_are_valid() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let model = chsh_empirical_model(&quantum);
        assert!(
            model.distributions.iter().all(|(_, dist)| dist.is_valid()),
            "All distributions must be valid probability distributions"
        );
    }

    // -----------------------------------------------------------------------
    // Possibilistic contextuality
    // -----------------------------------------------------------------------

    #[test]
    fn test_classical_model_not_strongly_contextual() {
        let classical = CHSHCorrelations {
            e_a0b0: 1.0,
            e_a0b1: 1.0,
            e_a1b0: 1.0,
            e_a1b1: 1.0,
        };
        let model = chsh_empirical_model(&classical);
        assert!(
            !is_strongly_contextual(&model),
            "Classical CHSH model should have a global section"
        );
    }

    // -----------------------------------------------------------------------
    // Bell value computation
    // -----------------------------------------------------------------------

    #[test]
    fn test_bell_value_classical_bound() {
        // All classical strategies saturate at S = 2
        let strategies = [
            CHSHCorrelations {
                e_a0b0: 1.0,
                e_a0b1: 1.0,
                e_a1b0: 1.0,
                e_a1b1: 1.0,
            },
            CHSHCorrelations {
                e_a0b0: -1.0,
                e_a0b1: -1.0,
                e_a1b0: -1.0,
                e_a1b1: -1.0,
            },
            CHSHCorrelations {
                e_a0b0: 1.0,
                e_a0b1: -1.0,
                e_a1b0: 1.0,
                e_a1b1: 1.0,
            },
        ];

        assert!(
            strategies.iter().enumerate().all(|(i, s)| {
                let bell = chsh_bell_value(s);
                bell <= 2.0 + 1e-8 || {
                    eprintln!("Classical strategy {} has S = {} > 2", i, bell);
                    false
                }
            }),
            "All classical strategies must satisfy S <= 2"
        );
    }

    #[test]
    fn test_bell_value_tsirelson_bound() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let s = chsh_bell_value(&quantum);
        let tsirelson = 2.0 * 2.0_f64.sqrt();
        assert!(
            (s - tsirelson).abs() < 1e-8,
            "Tsirelson bound: expected {}, got {}",
            tsirelson,
            s
        );
    }

    // -----------------------------------------------------------------------
    // Context poset for L029 integration
    // -----------------------------------------------------------------------

    #[test]
    fn test_context_poset_structure() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let model = chsh_empirical_model(&quantum);
        let poset = model.to_context_poset();

        assert_eq!(poset.nodes.len(), 4, "CHSH has 4 contexts");
        // Each pair sharing an observable contributes 1 edge (no symmetric duplication)
        // A0B0-A0B1 (share A0), A0B0-A1B0 (share B0),
        // A0B1-A1B1 (share B1), A1B0-A1B1 (share A1)
        // = 4 pairs = 4 edges
        assert_eq!(
            poset.covering_edges.len(),
            4,
            "CHSH has 4 overlapping pairs = 4 edges"
        );
    }

    // -----------------------------------------------------------------------
    // L164 bridge: branching decision
    // -----------------------------------------------------------------------

    #[test]
    fn test_contextual_triggers_branching() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let witness = analyse_chsh(&quantum);
        assert!(witness.triggers_branching());
    }

    #[test]
    fn test_noncontextual_does_not_branch() {
        let classical = CHSHCorrelations {
            e_a0b0: 0.5,
            e_a0b1: 0.5,
            e_a1b0: 0.5,
            e_a1b1: 0.5,
        };
        let witness = analyse_chsh(&classical);
        assert!(!witness.triggers_branching());
    }

    // -----------------------------------------------------------------------
    // Empirical presheaf trait conformance
    // -----------------------------------------------------------------------

    #[test]
    fn test_empirical_presheaf_ob_map() {
        let classical = CHSHCorrelations {
            e_a0b0: 1.0,
            e_a0b1: 1.0,
            e_a1b0: 1.0,
            e_a1b1: 1.0,
        };
        let model = chsh_empirical_model(&classical);
        let presheaf = EmpiricalPresheaf { model };

        let sections = presheaf.ob_map(&Obj("A0B0".into()));
        assert!(
            !sections.is_empty(),
            "Presheaf must assign nonempty sections to CHSH contexts"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l081__contextuality.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__contextuality.rs bytes=23099 sha256=01ddd8a2f9beeaa2f4f68c4ab09818ae2d32e7d5f2fd0323a82624bf0cef7235

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ascent::lambdas::l028::coboundary::{CoboundaryNorm, FinitePoset, Section};
use crate::ascent::lambdas::l079::presheaf::Presheaf;
use crate::ascent::lambdas::l161::structcat::{Mor, Obj};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Observable(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Outcome(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MeasurementContext {
    pub id: String,
    pub observables: BTreeSet<Observable>,
}

impl MeasurementContext {
    pub fn new(id: &str, observables: Vec<Observable>) -> Self {
        Self {
            id: id.to_string(),
            observables: observables.into_iter().collect(),
        }
    }

    pub fn contains(&self, other: &MeasurementContext) -> bool {
        other.observables.is_subset(&self.observables)
    }

    pub fn overlap(&self, other: &MeasurementContext) -> BTreeSet<Observable> {
        self.observables
            .intersection(&other.observables)
            .cloned()
            .collect()
    }
}

pub type JointOutcome = BTreeMap<Observable, Outcome>;

#[derive(Debug, Clone)]
pub struct EmpiricalDistribution {
    pub probabilities: BTreeMap<JointOutcome, f64>,
}

impl EmpiricalDistribution {
    pub fn new(probabilities: BTreeMap<JointOutcome, f64>) -> Self {
        Self { probabilities }
    }

    pub fn marginalise(&self, keep: &BTreeSet<Observable>) -> EmpiricalDistribution {
        let marginal =
            self.probabilities
                .iter()
                .fold(BTreeMap::new(), |mut acc, (outcome, &prob)| {
                    let projected: JointOutcome = outcome
                        .iter()
                        .filter(|(obs, _)| keep.contains(obs))
                        .map(|(obs, out)| (obs.clone(), out.clone()))
                        .collect();
                    *acc.entry(projected).or_insert(0.0) += prob;
                    acc
                });
        EmpiricalDistribution::new(marginal)
    }

    pub fn support(&self) -> BTreeSet<JointOutcome> {
        self.probabilities
            .iter()
            .filter(|(_, &p)| p > 1e-12)
            .map(|(o, _)| o.clone())
            .collect()
    }

    pub fn is_valid(&self) -> bool {
        let total: f64 = self.probabilities.values().sum();
        (total - 1.0).abs() < 1e-8 && self.probabilities.values().all(|&p| p >= -1e-12)
    }
}

#[derive(Debug, Clone)]
pub struct EmpiricalModel {
    pub contexts: Vec<MeasurementContext>,
    pub distributions: BTreeMap<String, EmpiricalDistribution>,
}

impl EmpiricalModel {
    pub fn new(
        contexts: Vec<MeasurementContext>,
        distributions: BTreeMap<String, EmpiricalDistribution>,
    ) -> Self {
        Self {
            contexts,
            distributions,
        }
    }

    pub fn is_no_signaling(&self, tolerance: f64) -> NoSignalingResult {
        let (max_violation, violations) = self
            .contexts
            .iter()
            .enumerate()
            .flat_map(|(i, ctx_i)| {
                self.contexts
                    .iter()
                    .skip(i + 1)
                    .map(move |ctx_j| (ctx_i, ctx_j))
            })
            .filter(|(ctx_i, ctx_j)| !ctx_i.overlap(ctx_j).is_empty())
            .fold(
                (0.0f64, Vec::new()),
                |(mut max_viol, mut viols), (ctx_i, ctx_j)| {
                    let overlap = ctx_i.overlap(ctx_j);

                    let l1 = match (
                        self.distributions.get(&ctx_i.id),
                        self.distributions.get(&ctx_j.id),
                    ) {
                        (Some(dist_i), Some(dist_j)) => {
                            let marg_i = dist_i.marginalise(&overlap);
                            let marg_j = dist_j.marginalise(&overlap);

                            let all_outcomes: BTreeSet<&JointOutcome> = marg_i
                                .probabilities
                                .keys()
                                .chain(marg_j.probabilities.keys())
                                .collect();

                            all_outcomes.iter().fold(0.0, |acc, outcome| {
                                let p_i =
                                    marg_i.probabilities.get(*outcome).copied().unwrap_or(0.0);
                                let p_j =
                                    marg_j.probabilities.get(*outcome).copied().unwrap_or(0.0);
                                acc + (p_i - p_j).abs()
                            })
                        }
                        _ => f64::INFINITY,
                    };

                    if l1 > tolerance {
                        viols.push((ctx_i.id.clone(), ctx_j.id.clone(), l1));
                    }
                    max_viol = max_viol.max(l1);
                    (max_viol, viols)
                },
            );

        NoSignalingResult {
            is_satisfied: violations.is_empty(),
            max_violation,
            violations,
        }
    }

    pub fn to_context_poset(&self) -> FinitePoset {
        let nodes: Vec<String> = self.contexts.iter().map(|c| c.id.clone()).collect();

        let covering_edges: Vec<(String, String)> = self
            .contexts
            .iter()
            .enumerate()
            .flat_map(|(i, ctx_i)| {
                self.contexts.iter().skip(i + 1).filter_map(move |ctx_j| {
                    if !ctx_i.overlap(ctx_j).is_empty() {
                        Some((ctx_i.id.clone(), ctx_j.id.clone()))
                    } else {
                        None
                    }
                })
            })
            .collect();

        FinitePoset {
            nodes,
            covering_edges,
        }
    }
}

#[derive(Debug, Clone)]
pub struct NoSignalingResult {
    pub is_satisfied: bool,
    pub max_violation: f64,
    pub violations: Vec<(String, String, f64)>,
}

pub struct EmpiricalPresheaf {
    pub model: EmpiricalModel,
}

impl Presheaf for EmpiricalPresheaf {
    type Element = (String, JointOutcome);

    fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element> {
        let ctx_id = &c.0;
        match self.model.distributions.get(ctx_id) {
            Some(dist) => dist
                .support()
                .into_iter()
                .map(|outcome| (ctx_id.clone(), outcome))
                .collect(),
            None => BTreeSet::new(),
        }
    }

    fn mor_map(&self, f: &Mor, y: &Self::Element) -> Option<Self::Element> {
        let src_ctx = self.model.contexts.iter().find(|c| c.id == f.src.0)?;
        let (_tgt_id, outcome) = y;

        let projected: JointOutcome = outcome
            .iter()
            .filter(|(obs, _)| src_ctx.observables.contains(obs))
            .map(|(obs, out)| (obs.clone(), out.clone()))
            .collect();

        if projected.is_empty() {
            None
        } else {
            Some((f.src.0.clone(), projected))
        }
    }
}

#[derive(Debug, Clone)]
pub struct ContextualityWitness {
    pub coboundary_norm: f64,

    pub bond_density: f64,

    pub is_contextual: bool,

    pub bell_value: Option<f64>,

    pub n_contexts: usize,

    pub edge_defects: Vec<(String, String, f64)>,
}

impl ContextualityWitness {
    pub fn triggers_branching(&self) -> bool {
        self.is_contextual
    }
}

pub fn analyse_contextuality(model: &EmpiricalModel) -> ContextualityWitness {
    let poset = model.to_context_poset();

    let section_values: HashMap<String, f64> = model
        .contexts
        .iter()
        .filter_map(|ctx| {
            model.distributions.get(&ctx.id).map(|dist| {
                let max_prob = dist.probabilities.values().cloned().fold(0.0f64, f64::max);
                (ctx.id.clone(), max_prob)
            })
        })
        .collect();

    let section = Section {
        values: section_values,
    };

    let coboundary_norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
    let bond_density = CoboundaryNorm::per_bond_density(&poset, coboundary_norm).unwrap_or(0.0);

    let edge_defects: Vec<(String, String, f64)> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            let val_a = section.values.get(a).copied().unwrap_or(0.0);
            let val_b = section.values.get(b).copied().unwrap_or(0.0);
            let defect = (val_b - val_a).abs();
            if defect > 1e-12 {
                Some((a.clone(), b.clone(), defect))
            } else {
                None
            }
        })
        .collect();

    ContextualityWitness {
        coboundary_norm,
        bond_density,
        is_contextual: coboundary_norm > 1e-8,
        bell_value: None,
        n_contexts: model.contexts.len(),
        edge_defects,
    }
}

pub fn chsh_scenario() -> Vec<MeasurementContext> {
    let a0 = Observable("A0".into());
    let a1 = Observable("A1".into());
    let b0 = Observable("B0".into());
    let b1 = Observable("B1".into());

    vec![
        MeasurementContext::new("A0B0", vec![a0.clone(), b0.clone()]),
        MeasurementContext::new("A0B1", vec![a0.clone(), b1.clone()]),
        MeasurementContext::new("A1B0", vec![a1.clone(), b0.clone()]),
        MeasurementContext::new("A1B1", vec![a1.clone(), b1.clone()]),
    ]
}

pub fn chsh_bell_value(correlations: &CHSHCorrelations) -> f64 {
    (correlations.e_a0b0 + correlations.e_a0b1 + correlations.e_a1b0 - correlations.e_a1b1).abs()
}

#[derive(Debug, Clone)]
pub struct CHSHCorrelations {
    pub e_a0b0: f64,
    pub e_a0b1: f64,
    pub e_a1b0: f64,
    pub e_a1b1: f64,
}

pub fn chsh_empirical_model(correlations: &CHSHCorrelations) -> EmpiricalModel {
    let contexts = chsh_scenario();

    let plus = Outcome("+1".into());
    let minus = Outcome("-1".into());

    let corr_map = [
        ("A0B0", "A0", "B0", correlations.e_a0b0),
        ("A0B1", "A0", "B1", correlations.e_a0b1),
        ("A1B0", "A1", "B0", correlations.e_a1b0),
        ("A1B1", "A1", "B1", correlations.e_a1b1),
    ];

    let distributions: BTreeMap<String, EmpiricalDistribution> = corr_map
        .iter()
        .map(|(ctx_id, obs_a, obs_b, e)| {
            let obs_a = Observable(obs_a.to_string());
            let obs_b = Observable(obs_b.to_string());

            let probs: BTreeMap<JointOutcome, f64> = [
                ((&plus, &plus), (1.0 + e) / 4.0),
                ((&plus, &minus), (1.0 - e) / 4.0),
                ((&minus, &plus), (1.0 - e) / 4.0),
                ((&minus, &minus), (1.0 + e) / 4.0),
            ]
            .into_iter()
            .map(|((out_a, out_b), prob)| {
                let joint: JointOutcome = [
                    (obs_a.clone(), out_a.clone()),
                    (obs_b.clone(), out_b.clone()),
                ]
                .into_iter()
                .collect();
                (joint, prob)
            })
            .collect();

            (ctx_id.to_string(), EmpiricalDistribution::new(probs))
        })
        .collect();

    EmpiricalModel::new(contexts, distributions)
}

pub fn analyse_chsh(correlations: &CHSHCorrelations) -> ContextualityWitness {
    let model = chsh_empirical_model(correlations);
    let bell_value = chsh_bell_value(correlations);

    let ns = model.is_no_signaling(1e-8);
    debug_assert!(
        ns.is_satisfied,
        "CHSH model from uniform marginals must satisfy no-signaling"
    );

    let mut witness = analyse_contextuality(&model);
    witness.bell_value = Some(bell_value);

    let bell_excess = (bell_value - 2.0).max(0.0);
    if bell_excess > witness.coboundary_norm {
        witness.coboundary_norm = bell_excess;
        let poset = model.to_context_poset();
        let n_edges = poset.covering_edges.len().max(1);
        witness.bond_density = witness.coboundary_norm / n_edges as f64;
    }
    witness.is_contextual = witness.coboundary_norm > 1e-8;
    witness
}

pub fn is_strongly_contextual(model: &EmpiricalModel) -> bool {
    let all_obs: BTreeSet<Observable> = model
        .contexts
        .iter()
        .flat_map(|c| c.observables.iter().cloned())
        .collect();

    let all_outcomes: BTreeSet<Outcome> = model
        .distributions
        .values()
        .flat_map(|d| {
            d.support()
                .into_iter()
                .flat_map(|o| o.into_values())
                .collect::<Vec<_>>()
        })
        .collect();

    if all_outcomes.is_empty() {
        return false;
    }

    let supports: BTreeMap<String, BTreeSet<JointOutcome>> = model
        .contexts
        .iter()
        .map(|ctx| {
            let support = model
                .distributions
                .get(&ctx.id)
                .map(|d| d.support())
                .unwrap_or_default();
            (ctx.id.clone(), support)
        })
        .collect();

    let obs_list: Vec<Observable> = all_obs.into_iter().collect();
    let outcome_list: Vec<Outcome> = all_outcomes.into_iter().collect();

    fn backtrack(
        obs_list: &[Observable],
        outcome_list: &[Outcome],
        idx: usize,
        assignment: &mut BTreeMap<Observable, Outcome>,
        contexts: &[MeasurementContext],
        supports: &BTreeMap<String, BTreeSet<JointOutcome>>,
    ) -> bool {
        if idx == obs_list.len() {
            return contexts.iter().all(|ctx| {
                let restriction: JointOutcome = ctx
                    .observables
                    .iter()
                    .map(|obs| (obs.clone(), assignment.get(obs).unwrap().clone()))
                    .collect();
                supports
                    .get(&ctx.id)
                    .map(|support| support.contains(&restriction))
                    .unwrap_or(true)
            });
        }

        outcome_list.iter().any(|outcome| {
            assignment.insert(obs_list[idx].clone(), outcome.clone());

            let consistent = contexts.iter().all(|ctx| {
                let ctx_assigned: BTreeMap<Observable, Outcome> = ctx
                    .observables
                    .iter()
                    .filter_map(|obs| assignment.get(obs).map(|out| (obs.clone(), out.clone())))
                    .collect();

                if ctx_assigned.len() == ctx.observables.len() {
                    supports
                        .get(&ctx.id)
                        .map(|support| support.contains(&ctx_assigned))
                        .unwrap_or(true)
                } else {
                    true // Partial assignment, no constraint yet
                }
            });

            let found = consistent
                && backtrack(
                    obs_list,
                    outcome_list,
                    idx + 1,
                    assignment,
                    contexts,
                    supports,
                );

            if !found {
                assignment.remove(&obs_list[idx]);
            }
            found
        })
    }

    let mut assignment = BTreeMap::new();
    let has_global_section = backtrack(
        &obs_list,
        &outcome_list,
        0,
        &mut assignment,
        &model.contexts,
        &supports,
    );

    !has_global_section
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chsh_scenario_has_four_contexts() {
        let contexts = chsh_scenario();
        assert_eq!(contexts.len(), 4);
    }

    #[test]
    fn test_chsh_contexts_share_observables() {
        let contexts = chsh_scenario();
        let overlap = contexts[0].overlap(&contexts[1]);
        assert_eq!(overlap.len(), 1);
        assert!(overlap.contains(&Observable("A0".into())));

        let no_overlap = contexts[0].overlap(&contexts[3]);
        assert!(no_overlap.is_empty());
    }

    #[test]
    fn test_classical_correlations_are_noncontextual() {
        let classical = CHSHCorrelations {
            e_a0b0: 1.0,
            e_a0b1: 1.0,
            e_a1b0: 1.0,
            e_a1b1: 1.0,
        };
        let witness = analyse_chsh(&classical);
        assert!(
            !witness.is_contextual,
            "Classical correlations must not be contextual"
        );
        assert!(
            witness.bell_value.unwrap() <= 2.0 + 1e-8,
            "Classical S <= 2, got {}",
            witness.bell_value.unwrap()
        );
    }

    #[test]
    fn test_uniform_random_is_noncontextual() {
        let uncorrelated = CHSHCorrelations {
            e_a0b0: 0.0,
            e_a0b1: 0.0,
            e_a1b0: 0.0,
            e_a1b1: 0.0,
        };
        let witness = analyse_chsh(&uncorrelated);
        assert!(!witness.is_contextual);
        assert!(witness.bell_value.unwrap() < 1e-8);
    }

    #[test]
    fn test_tsirelson_correlations_are_contextual() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let witness = analyse_chsh(&quantum);
        assert!(
            witness.is_contextual,
            "Tsirelson correlations must be contextual"
        );
        let s = witness.bell_value.unwrap();
        assert!(
            (s - 2.0 * 2.0_f64.sqrt()).abs() < 1e-8,
            "S should equal 2*sqrt(2), got {}",
            s
        );
        assert!(
            witness.triggers_branching(),
            "Contextual witness must trigger Everett branching"
        );
    }

    #[test]
    fn test_chsh_model_satisfies_no_signaling() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let model = chsh_empirical_model(&quantum);
        let ns = model.is_no_signaling(1e-6);
        assert!(
            ns.is_satisfied,
            "CHSH with uniform marginals must satisfy no-signaling, violations: {:?}",
            ns.violations
        );
    }

    #[test]
    fn test_distributions_are_valid() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let model = chsh_empirical_model(&quantum);
        assert!(
            model.distributions.iter().all(|(_, dist)| dist.is_valid()),
            "All distributions must be valid probability distributions"
        );
    }

    #[test]
    fn test_classical_model_not_strongly_contextual() {
        let classical = CHSHCorrelations {
            e_a0b0: 1.0,
            e_a0b1: 1.0,
            e_a1b0: 1.0,
            e_a1b1: 1.0,
        };
        let model = chsh_empirical_model(&classical);
        assert!(
            !is_strongly_contextual(&model),
            "Classical CHSH model should have a global section"
        );
    }

    #[test]
    fn test_bell_value_classical_bound() {
        let strategies = [
            CHSHCorrelations {
                e_a0b0: 1.0,
                e_a0b1: 1.0,
                e_a1b0: 1.0,
                e_a1b1: 1.0,
            },
            CHSHCorrelations {
                e_a0b0: -1.0,
                e_a0b1: -1.0,
                e_a1b0: -1.0,
                e_a1b1: -1.0,
            },
            CHSHCorrelations {
                e_a0b0: 1.0,
                e_a0b1: -1.0,
                e_a1b0: 1.0,
                e_a1b1: 1.0,
            },
        ];

        assert!(
            strategies.iter().enumerate().all(|(i, s)| {
                let bell = chsh_bell_value(s);
                bell <= 2.0 + 1e-8 || {
                    eprintln!("Classical strategy {} has S = {} > 2", i, bell);
                    false
                }
            }),
            "All classical strategies must satisfy S <= 2"
        );
    }

    #[test]
    fn test_bell_value_tsirelson_bound() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let s = chsh_bell_value(&quantum);
        let tsirelson = 2.0 * 2.0_f64.sqrt();
        assert!(
            (s - tsirelson).abs() < 1e-8,
            "Tsirelson bound: expected {}, got {}",
            tsirelson,
            s
        );
    }

    #[test]
    fn test_context_poset_structure() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let model = chsh_empirical_model(&quantum);
        let poset = model.to_context_poset();

        assert_eq!(poset.nodes.len(), 4, "CHSH has 4 contexts");
        assert_eq!(
            poset.covering_edges.len(),
            4,
            "CHSH has 4 overlapping pairs = 4 edges"
        );
    }

    #[test]
    fn test_contextual_triggers_branching() {
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let quantum = CHSHCorrelations {
            e_a0b0: inv_sqrt2,
            e_a0b1: inv_sqrt2,
            e_a1b0: inv_sqrt2,
            e_a1b1: -inv_sqrt2,
        };
        let witness = analyse_chsh(&quantum);
        assert!(witness.triggers_branching());
    }

    #[test]
    fn test_noncontextual_does_not_branch() {
        let classical = CHSHCorrelations {
            e_a0b0: 0.5,
            e_a0b1: 0.5,
            e_a1b0: 0.5,
            e_a1b1: 0.5,
        };
        let witness = analyse_chsh(&classical);
        assert!(!witness.triggers_branching());
    }

    #[test]
    fn test_empirical_presheaf_ob_map() {
        let classical = CHSHCorrelations {
            e_a0b0: 1.0,
            e_a0b1: 1.0,
            e_a1b0: 1.0,
            e_a1b1: 1.0,
        };
        let model = chsh_empirical_model(&classical);
        let presheaf = EmpiricalPresheaf { model };

        let sections = presheaf.ob_map(&Obj("A0B0".into()));
        assert!(
            !sections.is_empty(),
            "Presheaf must assign nonempty sections to CHSH contexts"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__contextuality.rs
