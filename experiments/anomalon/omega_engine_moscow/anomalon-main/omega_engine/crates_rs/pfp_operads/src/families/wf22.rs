//! WF22, certified cost ladder: escalate from cheap to expensive arms only after a host refusal.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf22:v1

use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use crate::datum::Datum;
use crate::exact::Rational;

use super::layer5::int_list_datum;
use super::layer678::parse_answer_line;
use super::wf07;
use super::{refused, Checks, Family, Run, Stop, Verdict, CERTIFIED, REFUSED, TYPED_REFUSAL};

pub const FAMILY: Family = Family {
    workflow: "WF22",
    name: "Certified cost ladder",
    host_check: "cost_ladder_refusal_escalation",
    validate,
    walk,
};

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    let items = task
        .get("items")
        .and_then(Datum::as_list)
        .filter(|xs| !xs.is_empty())
        .ok_or_else(|| "items required".to_owned())?;
    if task
        .get("arms")
        .and_then(Datum::as_list)
        .filter(|xs| !xs.is_empty())
        .is_none()
    {
        return Err("arms required".to_owned());
    }
    for item in items {
        (wf07::FAMILY.validate)(item, &Datum::Null)?;
    }
    if task.get("budget_units").and_then(Datum::as_int).is_none() {
        return Err("budget_units must be an exact int".to_owned());
    }
    Ok(())
}

fn grade_rung(item: &Datum, reply: &Datum) -> &'static str {
    let Ok(parsed) = parse_answer_line(reply) else {
        return REFUSED;
    };
    let mut local_checks = Checks::default();
    match wf07::grade(item, &parsed, &mut local_checks) {
        Ok(v) => v.verdict,
        Err(_) => REFUSED,
    }
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let items = run
        .task
        .get("items")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("items required".to_owned()))?;
    let arms = run
        .task
        .get("arms")
        .and_then(Datum::as_list)
        .ok_or_else(|| Stop::Malformed("arms required".to_owned()))?;
    let costs: Vec<BigInt> = arms
        .iter()
        .map(|a| {
            a.get("cost")
                .and_then(Datum::as_int)
                .cloned()
                .ok_or_else(|| Stop::Malformed("cost must be an exact int".to_owned()))
        })
        .collect::<Result<_, _>>()?;
    let ordered = costs[0].is_positive() && costs.windows(2).all(|w| w[0] < w[1]);
    let costs_datum = int_list_datum(&costs);
    if !checks.record("arms_strictly_cost_ordered", ordered, &costs_datum) {
        return Ok(refused(
            "LADDER_NOT_COST_ORDERED",
            Datum::map([("costs", costs_datum)]),
        ));
    }

    let cap = run
        .task
        .get("budget_units")
        .and_then(Datum::as_int)
        .cloned()
        .ok_or_else(|| Stop::Malformed("budget_units must be an exact int".to_owned()))?;
    let mut spent = BigInt::zero();
    let mut rows: Vec<Datum> = Vec::with_capacity(items.len());
    let mut certified_items: usize = 0;

    for (k, item) in items.iter().enumerate() {
        let mut rungs: Vec<Datum> = Vec::new();
        let mut row_verdict: &'static str = REFUSED;
        for (arm, cost) in arms.iter().zip(&costs) {
            let arm_name = arm
                .get("arm")
                .and_then(Datum::as_text)
                .ok_or_else(|| Stop::Malformed("arm name must be text".to_owned()))?;
            if &spent + cost > cap {
                checks.record(
                    "one_budget_covers_ladder",
                    false,
                    &Datum::text(format!("{spent}+{cost}>{cap}")),
                );
                return Ok(refused(
                    "BUDGET_EXHAUSTED",
                    Datum::map([
                        ("spent", Datum::Int(spent)),
                        ("cap", Datum::Int(cap)),
                        ("rows", Datum::List(rows)),
                    ]),
                ));
            }
            spent += cost;
            let prompt = format!("{}\nArm: {arm_name}", run.prompt_for(item));
            let reply = run.ask(&format!("{k}:{arm_name}"), prompt)?;
            let verdict = match reply {
                Some(r) => grade_rung(item, r),
                None => REFUSED,
            };
            rungs.push(Datum::text(arm_name));
            if matches!(verdict, CERTIFIED | TYPED_REFUSAL) {
                row_verdict = verdict;
                certified_items += 1;
                break;
            }
        }
        rows.push(Datum::map([
            ("item", Datum::from(k)),
            ("rungs", Datum::List(rungs)),
            ("verdict", Datum::text(row_verdict)),
        ]));
    }

    checks.record(
        "one_budget_covers_ladder",
        spent <= cap,
        &Datum::text(format!("{spent}/{cap}")),
    );
    let rows_datum = Datum::List(rows.clone());
    checks.record(
        "every_item_certified",
        certified_items == rows.len(),
        &rows_datum,
    );
    let cost_to_certified = if certified_items > 0 {
        Datum::text(Rational::new(spent.clone(), BigInt::from(certified_items)).to_string())
    } else {
        Datum::Null
    };
    Ok(checks.judge(
        "LADDER_CERTIFIED",
        Datum::map([
            ("spent", Datum::Int(spent)),
            ("rows", rows_datum),
            ("cost_to_certified", cost_to_certified),
        ]),
    ))
}
