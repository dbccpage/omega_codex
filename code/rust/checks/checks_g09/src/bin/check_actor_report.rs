//! Exhaustive finite replay of the actor/report fixture in WitnessedDifference.ActorReport.

use serde_json::{json, Value};

const WORLDS: [bool; 2] = [false, true];
const REPEAT_PRICE: u32 = 1;
const INSPECT_PRICE: u32 = 3;
const SEARCH_DEPTH: u32 = 3;

fn required_action(world: bool) -> bool {
    world
}

fn public_report(_world: bool) {}

fn inspect_route(world: bool) -> bool {
    world
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Plan {
    Answer(bool),
    RepeatReport(Box<Plan>),
    Inspect(Box<Plan>, Box<Plan>),
}

impl Plan {
    fn execute(&self, world: bool) -> (bool, u32) {
        match self {
            Self::Answer(action) => (*action, 0),
            Self::RepeatReport(next) => {
                public_report(world);
                let (action, cost) = next.execute(world);
                (action, REPEAT_PRICE + cost)
            }
            Self::Inspect(if_false, if_true) => {
                let next = if inspect_route(world) {
                    if_true
                } else {
                    if_false
                };
                let (action, cost) = next.execute(world);
                (action, INSPECT_PRICE + cost)
            }
        }
    }
}

fn enumerate(depth: u32, allow_inspect: bool) -> Vec<Plan> {
    let mut plans = vec![Plan::Answer(false), Plan::Answer(true)];
    if depth == 0 {
        return plans;
    }

    let children = enumerate(depth - 1, allow_inspect);
    for child in &children {
        plans.push(Plan::RepeatReport(Box::new(child.clone())));
    }
    if allow_inspect {
        for if_false in &children {
            for if_true in &children {
                plans.push(Plan::Inspect(
                    Box::new(if_false.clone()),
                    Box::new(if_true.clone()),
                ));
            }
        }
    }
    plans
}

#[derive(Debug, PartialEq, Eq)]
struct Search {
    plans: usize,
    correct: usize,
    minimum: Option<u32>,
    minimizers: Vec<Plan>,
}

fn search(allow_inspect: bool) -> Search {
    let plans = enumerate(SEARCH_DEPTH, allow_inspect);
    let mut result = Search {
        plans: plans.len(),
        correct: 0,
        minimum: None,
        minimizers: Vec::new(),
    };
    for plan in plans {
        let [first, second] = WORLDS.map(|world| plan.execute(world));
        if [first.0, second.0] != WORLDS.map(required_action) {
            continue;
        }
        result.correct += 1;
        let worst_cost = first.1.max(second.1);
        if result.minimum.is_none_or(|min| worst_cost < min) {
            result.minimum = Some(worst_cost);
            result.minimizers.clear();
        }
        if result.minimum == Some(worst_cost) {
            result.minimizers.push(plan);
        }
    }
    result
}

fn dispatch(permit: Option<bool>, action: bool) -> Option<bool> {
    (permit == Some(true)).then_some(action)
}

fn run() -> Value {
    let baseline = search(false);
    let full = search(true);
    assert_eq!(baseline.correct, 0);
    assert_eq!(full.minimum, Some(INSPECT_PRICE));
    let inspect_once = Plan::Inspect(Box::new(Plan::Answer(false)), Box::new(Plan::Answer(true)));
    assert_eq!(full.minimizers, [inspect_once]);
    let chosen = &full.minimizers[0];

    let mut dispatch_cases = Vec::new();
    for world in WORLDS {
        let (action, cost) = chosen.execute(world);
        for permit in [None, Some(false), Some(true)] {
            dispatch_cases.push(json!({
                "world_requires_reroute": world,
                "recommended_reroute": action,
                "observation_cost": cost,
                "supplied_permission": permit,
                "dispatched_reroute": dispatch(permit, action),
            }));
        }
    }

    json!({
        "schema": "omega-codex.actor-report/1",
        "maximum_observation_depth": SEARCH_DEPTH,
        "prices": { "repeat_report": REPEAT_PRICE, "inspect_route": INSPECT_PRICE },
        "report_only": { "plans": baseline.plans, "correct_plans": baseline.correct },
        "with_inspection": {
            "plans": full.plans,
            "world_evaluations": full.plans * WORLDS.len(),
            "correct_plans": full.correct,
            "minimum_worst_case_cost": full.minimum,
            "minimum_cost_plans": full.minimizers.len(),
            "selected_plan": "inspect once, keep on false, reroute on true"
        },
        "dispatch_cases": dispatch_cases
    })
}

fn main() {
    println!(
        "{}",
        serde_json::to_string_pretty(&run()).expect("encode replay")
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausts_all_plans_through_depth_three() {
        let counts = [2, 8, 74, 5552];
        for (depth, count) in (0..).zip(counts) {
            assert_eq!(enumerate(depth, true).len(), count);
        }
        let output = run();
        assert_eq!(
            output["report_only"],
            json!({ "plans": 8, "correct_plans": 0 })
        );
        assert_eq!(output["with_inspection"]["world_evaluations"], 11104);
        assert_eq!(output["with_inspection"]["correct_plans"], 1386);
        assert_eq!(output["with_inspection"]["minimum_worst_case_cost"], 3);
    }

    #[test]
    fn an_action_needs_separate_permission() {
        let output = run();
        let cases = output["dispatch_cases"].as_array().unwrap();
        assert_eq!(cases.len(), 6);
        for (rows, expected) in cases.chunks_exact(3).zip([false, true]) {
            for row in rows {
                assert_eq!(row["recommended_reroute"], expected);
                assert_eq!(row["observation_cost"], 3);
            }
            assert_eq!(rows[0]["supplied_permission"], Value::Null);
            assert_eq!(rows[1]["supplied_permission"], false);
            assert_eq!(rows[0]["dispatched_reroute"], Value::Null);
            assert_eq!(rows[1]["dispatched_reroute"], Value::Null);
            assert_eq!(rows[2]["supplied_permission"], true);
            assert_eq!(rows[2]["dispatched_reroute"], expected);
        }
    }
}
