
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
