//! S(n) tower stage checks S(0) to S(6), moved from PFP `sn_tower/sn_core.py`.
//!
//! AuthorityEffect: None.
//!
//! These are the small finite models the PFP demo runner `demo_sn_000` and the
//! `genesis_distinction` mode check read. Each check computes its predicate
//! over the fixed inputs the Python runner used; nothing here is a proof.

use std::collections::BTreeSet;

use serde_json::{json, Value};

/// S(0): the ground stage has no carrier and no active mark.
pub fn ground_inertia() -> bool {
    let s_0 = 0;
    let carrier: BTreeSet<&str> = BTreeSet::new();
    let active: BTreeSet<&str> = BTreeSet::new();
    s_0 == 0 && carrier.is_empty() && active.is_empty()
}

/// S(1): supplying one mark gives a carrier of exactly one element.
pub fn subsingleton(token: &str) -> bool {
    let carrier: BTreeSet<&str> = [token].into_iter().collect();
    carrier.len() == 1
}

/// S(2): the unordered pair forgets the order of its elements.
pub fn set_equivalence(a: &str, b: &str) -> bool {
    let left: BTreeSet<&str> = [a, b].into_iter().collect();
    let right: BTreeSet<&str> = [b, a].into_iter().collect();
    left == right
}

/// S(3): a directed edge between distinct marks differs from its reverse.
pub fn separation(u: &str, v: &str) -> bool {
    let cost_floor = 2;
    u != v && (u, v) != (v, u) && cost_floor == 2
}

/// S(4): the complete graph on the vertices has n(n-1)/2 edges.
pub fn orbit_closure(vertices: &[&str]) -> bool {
    let n = vertices.len();
    let mut edges = BTreeSet::new();
    for i in 0..n {
        for j in (i + 1)..n {
            edges.insert((vertices[i], vertices[j]));
        }
    }
    edges.len() == n * n.saturating_sub(1) / 2
}

/// S(5): the boundary of an oriented triangle has three edges.
pub fn lift_orientation(u: &str, v: &str, w: &str) -> bool {
    let boundary = [(u, v), (v, w), (w, u)];
    boundary.len() == 3
}

/// S(6): the retraction is the identity on its argument.
pub fn retraction_identity(value: i64) -> bool {
    let retract = |x: i64| x;
    retract(value) == value
}

fn row(name: &str, passed: bool) -> Value {
    json!({
        "name": name,
        "passed": passed,
        "observed": if passed { "True" } else { "False" },
        "expected": "True",
    })
}

/// The seven checks of `demo_sn_000`, in the order the runner reported them.
pub fn demo_checks() -> Vec<Value> {
    vec![
        row("stage_s0_ground_inertia", ground_inertia()),
        row("stage_s1_subsingleton", subsingleton("token_alpha")),
        row("stage_s2_collapse", set_equivalence("a", "b")),
        row("stage_s3_separation", separation("u", "v")),
        row(
            "stage_s4_orbit_closure",
            orbit_closure(&["v1", "v2", "v3", "v4"]),
        ),
        row("stage_s5_oriented_lift", lift_orientation("u", "v", "w")),
        row("stage_s6_retraction_identity", retraction_identity(42)),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_demo_checks_all_hold() {
        let checks = demo_checks();
        assert_eq!(checks.len(), 7);
        assert!(checks
            .iter()
            .all(|c| c["passed"] == true && c["observed"] == "True"));
    }

    #[test]
    fn separation_refuses_a_collapsed_pair() {
        assert!(separation("a", "b"));
        assert!(!separation("a", "a"));
    }

    #[test]
    fn orbit_closure_counts_distinct_pairs() {
        assert!(orbit_closure(&[]));
        assert!(orbit_closure(&["a", "b", "c"]));
        assert!(!orbit_closure(&["a", "a", "b"]));
    }
}
