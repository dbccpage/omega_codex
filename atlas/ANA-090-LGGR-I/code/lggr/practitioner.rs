//! Finite practitioner fixtures formerly presented as Python cookbooks 01–04.
//! Reuses existing derivation kernels; AuthorityEffect: None.
//! These checks concern supplied observations, not unobserved states or live authorization.

use crate::{descent, history, q, streaming};
use serde_json::{json, Value};

pub fn online_fiber_monitoring() -> streaming::FiberMonitor {
    let mut m = streaming::FiberMonitor::default();
    let report = json!({"workload_type":"distributed_etl", "target_environment":"production", "data_classification":"confidential"});
    assert!(!m.observe("task_batch_001", &report, &json!({"requires_isolated_vpc":true, "encryption_at_rest":"customer_managed_kms", "approval_tier":"Tier-3"})));
    m.observe("task_batch_002", &report, &json!({"requires_isolated_vpc":false, "encryption_at_rest":"default_cloud_kms", "approval_tier":"Tier-1"}));
    m
}

pub const BUDGET_HISTORY: [i64; 4] = [0, 1, 3, 1];

/// Stop on the first excursion; the final planned return to 1 is not executed.
pub fn streaming_budget_audit() -> streaming::PrefixMonitor {
    let mut m = streaming::PrefixMonitor::new(2);
    for pair in BUDGET_HISTORY.windows(2) {
        if m.step(pair[1] - pair[0]) {
            break;
        }
    }
    m
}

pub fn cochain_cycle_repair() -> streaming::CochainMonitor {
    let mut m = streaming::CochainMonitor::default();
    assert!(m.add_edge("Agent_A", "Agent_B", q(1), q(1)).is_none());
    assert!(m.add_edge("Agent_B", "Agent_C", q(1), q(1)).is_none());
    m.add_edge("Agent_C", "Agent_A", q(1), q(1));
    m
}

/// Enriched reports distinguish the two supplied queries. All three supplied
/// stages pass both local and prefix bounds; no external authority is inferred.
pub fn swarm_runtime_guard() -> Value {
    let mut m = streaming::FiberMonitor::default();
    for (id, peering, tier, rule) in [
        ("task_state_A", true, "Tier-3", "ALLOW_PEER_SECURE"),
        ("task_state_B", false, "Tier-1", "ALLOW_STANDARD_INGRESS"),
    ] {
        m.observe(id, &json!({"workload_type":"distributed_etl", "target_environment":"production", "data_classification":"confidential", "requires_vpc_peering":peering, "isolation_tier":tier}), &json!({"approved":true, "firewall_rule":rule}));
    }
    let h = [0, 1, 2, 3];
    let local = history::local_steps_ok(&h, 1);
    let prefixes: Vec<_> = (1..h.len())
        .map(|i| history::every_prefix_ok(&h[..=i], 3))
        .collect();
    let defects: Vec<_> = prefixes
        .iter()
        .map(|global| descent::evaluator_defect(local, local, *global))
        .collect();
    json!({"observed_fibers_constant":m.collision.is_none(), "local_steps_ok":local,
        "prefixes_ok":prefixes, "defects":defects, "authority_effect":"None"})
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cycle_fixture_has_matching_primal_and_dual() {
        let m = cochain_cycle_repair();
        assert_eq!(m.cycles.len(), 1);
        let r = &m.cycles[0];
        assert_eq!(r.defect, q(3));
        assert_eq!(r.l1_distance, q(3));
        assert_eq!(m.dual_value(&r.dual), Some(q(3)));
        // Explicit potential (0,1,2) leaves residual 3 only on C -> A.
        let x = [q(0), q(1), q(2)];
        let repaired = [&x[1] - &x[0], &x[2] - &x[1], &x[0] - &x[2]];
        use num_traits::Signed;
        let cost: crate::Q = repaired.iter().map(|v| (q(1) - v).abs()).sum();
        assert_eq!(cost, r.l1_distance);
        let mut invalid = r.dual.clone();
        invalid.insert(0, q(0));
        assert!(m.dual_value(&invalid).is_none());
    }
}
