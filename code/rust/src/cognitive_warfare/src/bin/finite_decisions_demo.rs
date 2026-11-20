//! Reproduce the finite review-board demo with the native policy oracle.

use inquiry_boundary::finite_decisions::{
    check, query_sufficient, replay, sufficient, Cost, Execution, Fixture, Observation, Receipt,
    Target,
};
use serde::Serialize;
use std::error::Error;

const INSTITUTION: &str =
    include_str!("../../../../../../dag/derivations/cw_migration/source/institutional_decisions/fixtures/institution.json");
const DEMO_REPLAY: &str =
    "cargo run --locked --manifest-path code/rust/Cargo.toml -p inquiry-boundary --bin finite_decisions_demo";

#[derive(Serialize)]
struct TaskSwitch {
    today_sufficient: bool,
    tomorrow_sufficient: bool,
    retained_receipt_repairs: bool,
    individual_x_knows_parity: bool,
    individual_y_knows_parity: bool,
    joint_knows_parity: bool,
    constant_knows_parity: bool,
}

fn task_switch() -> TaskSwitch {
    let models = [(0, 0), (0, 1), (1, 0), (1, 1)];
    let routes = ["route-0", "route-1"];
    let repairs = ["repair-0", "repair-1"];
    TaskSwitch {
        today_sufficient: sufficient(models.map(|(x, _)| (x, [routes[x]]))),
        tomorrow_sufficient: sufficient(models.map(|(x, y)| (x, [repairs[y]]))),
        retained_receipt_repairs: sufficient(models.map(|(x, y)| ((x, y), [repairs[y]]))),
        individual_x_knows_parity: query_sufficient(models.map(|(x, y)| (x, x ^ y))),
        individual_y_knows_parity: query_sufficient(models.map(|(x, y)| (y, x ^ y))),
        joint_knows_parity: query_sufficient(models.map(|(x, y)| ((x, y), x ^ y))),
        constant_knows_parity: query_sufficient(models.map(|(x, y)| (0, x ^ y))),
    }
}

#[derive(Serialize)]
struct Report {
    action: Receipt,
    identity: Receipt,
    fixed_action_cost: Option<Cost>,
    fixed_identity_cost: Option<Cost>,
    conflict_hyperedges: Vec<Vec<String>>,
    no_mandate: Execution,
    task_switch: TaskSwitch,
}

fn main() -> Result<(), Box<dyn Error>> {
    let fixture: Fixture = serde_json::from_str(INSTITUTION)?;
    let action_budget = Cost::from(1);
    let identity_budget = Cost::from(11);
    let mut action = fixture.solve(action_budget.clone(), Target::Action)?;
    let mut identity = fixture.solve(identity_budget.clone(), Target::Identity)?;
    // Keep the shared receipt format used by frozen campaigns and advertise the
    // current replay command only in this demo's output.
    action.replay = DEMO_REPLAY.into();
    identity.replay = DEMO_REPLAY.into();
    check(&fixture, &action, &action_budget, Target::Action)?;
    check(&fixture, &identity, &identity_budget, Target::Identity)?;
    let journal = [Observation {
        test: "t1".into(),
        outcome: "1".into(),
        source: "synthetic-oracle-v1".into(),
        context: fixture
            .context()
            .ok_or("demo fixture lacks a context")?
            .clone(),
    }];
    let no_mandate = replay(
        &fixture,
        &action,
        &journal,
        &[],
        &action_budget,
        Target::Action,
    )?;
    let report = Report {
        action,
        identity,
        fixed_action_cost: fixture.fixed_cost(Target::Action)?,
        fixed_identity_cost: fixture.fixed_cost(Target::Identity)?,
        conflict_hyperedges: fixture.conflicts()?,
        no_mandate,
        task_switch: task_switch(),
    };
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}
