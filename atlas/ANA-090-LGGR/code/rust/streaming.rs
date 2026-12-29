//! Online monitors for report fibers, prefix budgets, and one cochain cycle.
//!
//! AuthorityEffect: None. These monitors return a status, not a schema string.

use num_rational::BigRational;
use num_traits::{Signed, Zero};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Online report-fiber monitor. Once a collision is seen it is never retracted.
#[derive(Default)]
pub struct FiberMonitor {
    fibers: BTreeMap<String, (String, String)>,
    pub collision: Option<(String, String)>,
}

impl FiberMonitor {
    pub fn observe(&mut self, state_id: &str, report: &Value, query: &Value) -> bool {
        let key = fiber_key(report);
        let query_key = fiber_key(query);
        match self.fibers.get(&key) {
            Some((left, seen_query)) if seen_query != &query_key && self.collision.is_none() => {
                self.collision = Some((left.clone(), state_id.to_string()));
            }
            Some(_) => {}
            None => {
                self.fibers.insert(key, (state_id.to_string(), query_key));
            }
        }
        self.collision.is_some()
    }

    pub const fn authority_effect(&self) -> &'static str {
        "None"
    }
}

fn fiber_key(value: &Value) -> String {
    serde_json::to_string(value).unwrap_or_default()
}

/// Every-prefix budget monitor. The first excursion latches an alert.
pub struct PrefixMonitor {
    bound: i64,
    pub cumulative: i64,
    pub steps: usize,
    pub first_alert: Option<usize>,
}

impl PrefixMonitor {
    pub fn new(bound: i64) -> Self {
        Self {
            bound,
            cumulative: 0,
            steps: 0,
            first_alert: None,
        }
    }

    pub fn step(&mut self, delta: i64) -> bool {
        self.cumulative += delta;
        self.steps += 1;
        if self.cumulative.abs() > self.bound && self.first_alert.is_none() {
            self.first_alert = Some(self.steps);
        }
        self.first_alert.is_some()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleReport {
    pub defect: BigRational,
    pub l1_distance: BigRational,
    pub dual: BTreeMap<usize, BigRational>,
}

/// Incremental 1-cochain monitor. One fundamental cycle keeps its defect and dual.
#[derive(Default)]
pub struct CochainMonitor {
    tree: BTreeMap<String, Vec<(String, usize, i64)>>,
    potential: BTreeMap<String, BigRational>,
    pub edges: Vec<(String, String, BigRational, BigRational)>,
    pub cycles: Vec<CycleReport>,
}

impl CochainMonitor {
    fn tree_path(&self, from: &str, to: &str) -> Option<Vec<(usize, i64)>> {
        let mut previous: BTreeMap<String, (String, usize, i64)> = BTreeMap::new();
        let mut queue = VecDeque::from([from.to_string()]);
        let mut seen = BTreeSet::from([from.to_string()]);
        while let Some(node) = queue.pop_front() {
            if node == to {
                let mut path = Vec::new();
                let mut current = node;
                while let Some((parent, edge_index, orientation)) = previous.get(&current).cloned()
                {
                    path.push((edge_index, orientation));
                    current = parent;
                }
                path.reverse();
                return Some(path);
            }
            let neighbors = match self.tree.get(&node) {
                Some(neighbors) => neighbors.clone(),
                None => Vec::new(),
            };
            for (neighbor, edge_index, orientation) in neighbors {
                if seen.insert(neighbor.clone()) {
                    previous.insert(neighbor.clone(), (node.clone(), edge_index, orientation));
                    queue.push_back(neighbor);
                }
            }
        }
        None
    }

    fn reset_potentials_from(&mut self, start: &str) {
        let mut queue = VecDeque::from([start.to_string()]);
        let mut seen = BTreeSet::from([start.to_string()]);
        while let Some(node) = queue.pop_front() {
            let neighbors = match self.tree.get(&node) {
                Some(neighbors) => neighbors.clone(),
                None => Vec::new(),
            };
            for (neighbor, edge_index, orientation) in neighbors {
                if !seen.insert(neighbor.clone()) {
                    continue;
                }
                let height = match self.edges.get(edge_index) {
                    Some(edge) => edge.2.clone(),
                    None => rational(0),
                };
                let base = self.potential_of(&node);
                let next = if orientation > 0 {
                    base + height
                } else {
                    base - height
                };
                self.potential.insert(neighbor.clone(), next);
                queue.push_back(neighbor);
            }
        }
    }

    fn potential_of(&self, node: &str) -> BigRational {
        match self.potential.get(node) {
            Some(value) => value.clone(),
            None => rational(0),
        }
    }

    /// Add edge `u -> v` with value `h` and weight `w`. Returns the cycle when it closes one.
    pub fn add_edge(
        &mut self,
        u: &str,
        v: &str,
        h: BigRational,
        w: BigRational,
    ) -> Option<CycleReport> {
        let edge_index = self.edges.len();
        self.edges
            .push((u.to_string(), v.to_string(), h.clone(), w));
        for node in [u, v] {
            self.tree.entry(node.to_string()).or_default();
            self.potential
                .entry(node.to_string())
                .or_insert_with(|| rational(0));
        }
        match self.tree_path(v, u) {
            None => {
                self.tree
                    .entry(u.to_string())
                    .or_default()
                    .push((v.to_string(), edge_index, 1));
                self.tree
                    .entry(v.to_string())
                    .or_default()
                    .push((u.to_string(), edge_index, -1));
                self.reset_potentials_from(u);
                None
            }
            Some(back) => {
                let defect = h - (self.potential_of(v) - self.potential_of(u));
                let mut directions = vec![(edge_index, 1_i64)];
                directions.extend(back);
                let mut min_weight = match self.edges.get(directions[0].0) {
                    Some(edge) => edge.3.clone(),
                    None => rational(0),
                };
                for (index, _) in directions.iter().skip(1) {
                    let weight = match self.edges.get(*index) {
                        Some(edge) => edge.3.clone(),
                        None => rational(0),
                    };
                    if weight < min_weight {
                        min_weight = weight;
                    }
                }
                let sign = if defect.is_negative() { -1 } else { 1 };
                let dual = directions
                    .iter()
                    .map(|(index, orientation)| {
                        (*index, min_weight.clone() * rational(sign * orientation))
                    })
                    .collect();
                let report = CycleReport {
                    l1_distance: defect.abs() * &min_weight,
                    defect,
                    dual,
                };
                self.cycles.push(report.clone());
                Some(report)
            }
        }
    }

    /// Return `z · h` when `z` is a cycle flow bounded by the edge weights.
    pub fn dual_value(&self, dual: &BTreeMap<usize, BigRational>) -> Option<BigRational> {
        let mut divergence: BTreeMap<String, BigRational> = BTreeMap::new();
        let mut total = rational(0);
        for (index, coefficient) in dual {
            let edge = self.edges.get(*index)?;
            if coefficient.clone().abs() > edge.3 {
                return None;
            }
            let source = edge.0.clone();
            let target = edge.1.clone();
            let height = edge.2.clone();
            *divergence.entry(source).or_insert_with(|| rational(0)) -= coefficient;
            *divergence.entry(target).or_insert_with(|| rational(0)) += coefficient;
            total += coefficient * &height;
        }
        if divergence.values().any(|value| !value.is_zero()) {
            return None;
        }
        Some(total)
    }
}

fn rational(value: i64) -> BigRational {
    BigRational::from_integer(value.into())
}

struct ReplayEvent {
    arrival_index: usize,
    causal_index: i64,
    delta: i64,
}

/// Phase-1 replay result. Phases 2 and 3 are not fields of this value.
#[derive(Debug)]
pub struct ReplayOrderPhase1 {
    pub arrival_max_prefix: i64,
    pub causal_max_prefix: i64,
    pub endpoint_sum: i64,
    pub positive_delta_mass: i64,
    status: &'static str,
}

impl ReplayOrderPhase1 {
    pub const fn status(&self) -> &'static str {
        self.status
    }

    pub const fn authority_effect(&self) -> &'static str {
        "None"
    }
}

/// Arrival order versus causal order under one prefix budget. Phase 1 only.
pub struct ReplayOrderMonitor {
    budget: i64,
    events: Vec<ReplayEvent>,
}

impl ReplayOrderMonitor {
    pub fn new(budget: i64) -> Self {
        Self {
            budget,
            events: Vec::new(),
        }
    }

    pub fn register_event(
        &mut self,
        event_id: &str,
        delta: i64,
        causal_index: i64,
    ) -> ReplayOrderPhase1 {
        let _ = event_id;
        let arrival_index = self.events.len();
        self.events.push(ReplayEvent {
            arrival_index,
            causal_index,
            delta,
        });
        self.phase1()
    }

    fn phase1(&self) -> ReplayOrderPhase1 {
        let arrival: Vec<i64> = self.events.iter().map(|event| event.delta).collect();
        let mut causal_order: Vec<usize> = (0..self.events.len()).collect();
        causal_order.sort_by(|&left, &right| {
            self.events[left]
                .causal_index
                .cmp(&self.events[right].causal_index)
                .then(
                    self.events[left]
                        .arrival_index
                        .cmp(&self.events[right].arrival_index),
                )
        });
        let causal: Vec<i64> = causal_order
            .iter()
            .map(|&index| self.events[index].delta)
            .collect();
        let mut worst = arrival.clone();
        worst.sort_by(|left, right| right.cmp(left));
        let (endpoint_sum, arrival_max_prefix) = prefix_profile(&arrival);
        let (_, causal_max_prefix) = prefix_profile(&causal);
        let (_, worst_max_prefix) = prefix_profile(&worst);
        let positive_delta_mass = arrival.iter().copied().filter(|delta| *delta > 0).sum();
        let arrival_breach = arrival_max_prefix > self.budget;
        let causal_breach = causal_max_prefix > self.budget;
        let worst_breach = worst_max_prefix > self.budget;
        let status = if arrival_breach && causal_breach {
            "CAUSAL_AND_ARRIVAL_PREFIX_BREACH"
        } else if causal_breach && !arrival_breach {
            "ARRIVAL_MASKED_CAUSAL_BREACH_LGGR"
        } else if arrival_breach || worst_breach {
            "REORDER_SENSITIVE_PREFIX_EXCURSION_LGGR"
        } else {
            "PERMUTATION_ROBUST_PREFIX_LGGG"
        };
        ReplayOrderPhase1 {
            arrival_max_prefix,
            causal_max_prefix,
            endpoint_sum,
            positive_delta_mass,
            status,
        }
    }
}

fn prefix_profile(deltas: &[i64]) -> (i64, i64) {
    let mut running = 0;
    let mut max_prefix = 0;
    for delta in deltas {
        running += delta;
        if running > max_prefix {
            max_prefix = running;
        }
    }
    (running, max_prefix)
}

pub struct ThresholdVote {
    pub product_l: i64,
    pub quorum_m: i64,
}

impl ThresholdVote {
    pub const fn status(&self) -> &'static str {
        "QUORUM_MASKED_DEFECT_LGGR"
    }
}

/// k-of-n quorum versus the strict product. This slice returns only a masked veto.
pub struct ThresholdGovernanceMonitor {
    n: i64,
    k: i64,
}

impl ThresholdGovernanceMonitor {
    pub fn new(n: i64, k: i64) -> Self {
        Self { n, k }
    }

    pub fn record_vote(&mut self, locals: &[i64], eg: i64) -> Option<ThresholdVote> {
        if locals.len() as i64 != self.n {
            return None;
        }
        let vote_sum: i64 = locals.iter().sum();
        let product_l = if vote_sum == self.n { 1 } else { 0 };
        let quorum_m = if vote_sum >= self.k { 1 } else { 0 };
        if quorum_m == 1 && product_l == 0 && eg == 0 {
            Some(ThresholdVote {
                product_l,
                quorum_m,
            })
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_rational::BigRational;
    use serde_json::json;

    #[test]
    fn fiber_collision_latches_on_shared_report() {
        let mut monitor = FiberMonitor::default();
        let report = json!({
            "workload_type": "distributed_etl",
            "target_environment": "production",
            "data_classification": "confidential"
        });
        let first_query = json!({
            "requires_isolated_vpc": true,
            "encryption_at_rest": "customer_managed_kms",
            "approval_tier": "Tier-3"
        });
        let second_query = json!({
            "requires_isolated_vpc": false,
            "encryption_at_rest": "default_cloud_kms",
            "approval_tier": "Tier-1"
        });

        assert!(!monitor.observe("task_batch_001", &report, &first_query));
        assert!(monitor.observe("task_batch_002", &report, &second_query));
        assert_eq!(
            monitor.collision,
            Some(("task_batch_001".to_string(), "task_batch_002".to_string()))
        );

        let other_report = json!({"workload_type": "batch_score"});
        let other_query = json!({"approval_tier": "Tier-0"});
        assert!(monitor.observe("task_batch_003", &other_report, &other_query));
        assert_eq!(
            monitor.collision,
            Some(("task_batch_001".to_string(), "task_batch_002".to_string()))
        );
        assert_eq!(monitor.authority_effect(), "None");
    }

    #[test]
    fn prefix_budget_latches_first_excursion() {
        let mut monitor = PrefixMonitor::new(2);
        assert!(!monitor.step(1));
        assert_eq!(monitor.cumulative, 1);
        assert_eq!(monitor.first_alert, None);
        assert!(monitor.step(2));
        assert_eq!(monitor.cumulative, 3);
        assert_eq!(monitor.first_alert, Some(2));
        assert!(monitor.step(-2));
        assert_eq!(monitor.first_alert, Some(2));
    }

    #[test]
    fn cochain_triangle_matches_primal_and_dual() {
        let mut monitor = CochainMonitor::default();
        let one = BigRational::from_integer(1.into());
        assert!(monitor
            .add_edge("Agent_A", "Agent_B", one.clone(), one.clone())
            .is_none());
        assert!(monitor
            .add_edge("Agent_B", "Agent_C", one.clone(), one.clone())
            .is_none());
        let cycle = monitor
            .add_edge("Agent_C", "Agent_A", one.clone(), one)
            .expect("C to A returns one cycle");
        assert_eq!(monitor.cycles.len(), 1);
        let three = BigRational::from_integer(3.into());
        assert_eq!(cycle.defect, three);
        assert_eq!(cycle.l1_distance, three.clone());
        assert_eq!(monitor.dual_value(&cycle.dual), Some(three));
        let mut invalid = cycle.dual.clone();
        invalid.insert(0, BigRational::from_integer(0.into()));
        assert!(monitor.dual_value(&invalid).is_none());
    }

    #[test]
    fn replay_arrival_masks_causal_prefix_breach() {
        let mut monitor = ReplayOrderMonitor::new(3);
        monitor.register_event("credit", -2, 2);
        monitor.register_event("spike_a", 2, 0);
        let phase1 = monitor.register_event("spike_b", 2, 1);
        assert_eq!(phase1.arrival_max_prefix, 2);
        assert_eq!(phase1.causal_max_prefix, 4);
        assert_eq!(phase1.endpoint_sum, 2);
        assert_eq!(phase1.positive_delta_mass, 4);
        assert_eq!(phase1.status(), "ARRIVAL_MASKED_CAUSAL_BREACH_LGGR");
        assert_eq!(phase1.authority_effect(), "None");
        let rendered = format!("{phase1:?}");
        assert!(!rendered.contains("phase_2"));
        assert!(!rendered.contains("phase_3"));
    }

    #[test]
    fn quorum_masks_a_product_veto() {
        let mut monitor = ThresholdGovernanceMonitor::new(3, 2);
        let vote = monitor
            .record_vote(&[1, 1, 0], 0)
            .expect("masked product veto");
        assert_eq!(vote.product_l, 0);
        assert_eq!(vote.quorum_m, 1);
        assert_eq!(vote.status(), "QUORUM_MASKED_DEFECT_LGGR");
        assert!(monitor.record_vote(&[1, 1, 1], 0).is_none());
        assert!(monitor.record_vote(&[1, 1, 0], 1).is_none());
        assert!(monitor.record_vote(&[0, 0, 0], 0).is_none());
    }
}
