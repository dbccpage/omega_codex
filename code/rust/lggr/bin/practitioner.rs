//! Run all four finite practitioner derivation fixtures. AuthorityEffect: None.
use lggr_derivations::practitioner;
use serde_json::json;

fn main() {
    let fiber = practitioner::online_fiber_monitoring();
    let budget = practitioner::streaming_budget_audit();
    let cycle = practitioner::cochain_cycle_repair();
    let report = &cycle.cycles[0];
    println!(
        "{}",
        json!({
            "authority_effect":"None",
            "collision":fiber.collision,
            "budget":{"first_alert":budget.first_alert,"steps":budget.steps,"cumulative":budget.cumulative},
            "cycle":{"defect":report.defect.to_string(),"distance":report.l1_distance.to_string(),"dual_value":cycle.dual_value(&report.dual).map(|q|q.to_string())},
            "guard":practitioner::swarm_runtime_guard()
        })
    );
}
