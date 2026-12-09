//! WF19, failure-derived rule transfer: rules extracted from training failures are accepted
//! only if they survive thymic screening and transfer with positive gain to held-out tasks.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf19:v1

use std::collections::{BTreeMap, BTreeSet};

use num_traits::{One, Zero};

use crate::datum::Datum;
use crate::exact::{rational, Rational};

use super::immune_port::{FamilyImmunePort, Fate, LocalImmuneScreenPort, Rule};
use super::monic::{classify, CLEAN};
use super::pattern::Pattern;
use super::reading::object;
use super::wf14::{failures, panel, rules, seal, status, Failure, ADMITTED, KILLED};
use super::{no_reply, refused, sha256_hex, Checks, Family, Run, Stop, Verdict};

pub const FAMILY: Family = Family {
    workflow: "WF19",
    name: "Failure-derived rule transfer",
    host_check: "held_out_transfer_gain",
    validate,
    walk,
};

const STAGES: [&str; 2] = ["extract", "refine"];

fn vieta_checker(text: &str, roots: &[Rational]) -> bool {
    let Ok(parsed) = Datum::parse(text) else {
        return false;
    };
    let Some(coeffs) = parsed
        .get("coefficients")
        .and_then(Datum::as_list)
        .filter(|items| !items.is_empty())
    else {
        return false;
    };
    let mut values = Vec::with_capacity(coeffs.len());
    for item in coeffs {
        match item {
            Datum::Int(_) => {
                let Some(q) = rational(item) else {
                    return false;
                };
                values.push(q);
            }
            Datum::Text(raw) => {
                let Some(q) = rational(item) else {
                    return false;
                };
                if q.denom().is_one() || format!("{}/{}", q.numer(), q.denom()) != *raw {
                    return false;
                }
                values.push(q);
            }
            _ => return false,
        }
    }
    if values.first() != Some(&Rational::one()) || values.len() != roots.len() + 1 {
        return false;
    }
    roots.iter().all(|root| {
        let mut acc = Rational::zero();
        for coeff in &values {
            acc = acc * root + coeff;
        }
        acc.is_zero()
    })
}

fn predict<'a>(port: &dyn FamilyImmunePort, rules: &'a [(Rule, Pattern)], text: &str) -> &'a str {
    for (rule, compiled) in rules {
        if port.signal1_match(text, rule, compiled).is_some() {
            return rule.epitope.as_str();
        }
    }
    CLEAN
}

fn train_items(task: &Datum) -> Result<Vec<Failure<'_>>, String> {
    let listed = task
        .get("train")
        .and_then(Datum::as_list)
        .filter(|items| !items.is_empty())
        .ok_or("train required")?;
    listed
        .iter()
        .enumerate()
        .map(|(place, entry)| super::wf14::failure(place, entry))
        .collect()
}

fn held_out_items(sealed: &Datum) -> Result<Vec<Failure<'_>>, String> {
    let listed = sealed
        .get("held_out")
        .and_then(Datum::as_list)
        .filter(|items| !items.is_empty())
        .ok_or("held_out required")?;
    listed
        .iter()
        .enumerate()
        .map(|(place, entry)| super::wf14::failure(place, entry))
        .collect()
}

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    if task.get("train").and_then(Datum::as_list).is_none_or(|l| l.is_empty()) {
        if task.get("failures").and_then(Datum::as_list).is_none() {
            return Err("train required".to_owned());
        }
        failures(task)?;
    } else {
        train_items(task)?;
    }
    let _ = seal(task);
    Ok(())
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let train = train_items(run.task).map_err(Stop::Malformed)?;
    let wanted = seal(run.task).map_err(Stop::Malformed)?;
    let held = held_out_items(run.sealed).map_err(Stop::Malformed)?;
    let (listed, clean) = panel(run.sealed).map_err(Stop::Malformed)?;

    let digest = sha256_hex(&listed.canonical());
    if !checks.record("self_panel_sealed", digest == wanted, &Datum::text(digest)) {
        return Ok(refused("SELF_PANEL_SEAL_BROKEN", Datum::map([])));
    }

    let train_ids: BTreeSet<&str> = train.iter().map(|item| item.id.as_str()).collect();
    let held_ids: BTreeSet<&str> = held.iter().map(|item| item.id.as_str()).collect();
    let overlap: Vec<Datum> = train_ids
        .intersection(&held_ids)
        .map(|id| Datum::from(*id))
        .collect();
    if !checks.record(
        "splits_disjoint",
        overlap.is_empty(),
        &Datum::List(overlap.clone()),
    ) {
        return Ok(refused(
            "SPLIT_OVERLAP",
            Datum::map([("overlap", Datum::List(overlap))]),
        ));
    }

    let mut split: Vec<Datum> = Vec::new();
    for item in train.iter().chain(held.iter()) {
        let exact_clean = classify(item.case.text, &item.case.expected) == CLEAN;
        let vieta_clean = vieta_checker(item.case.text, &item.case.roots);
        if exact_clean != vieta_clean {
            split.push(Datum::text(item.id.clone()));
        }
    }
    if !checks.record("checkers_agree", split.is_empty(), &Datum::List(split.clone())) {
        return Ok(refused(
            "CHECKER_DISAGREEMENT",
            Datum::map([("items", Datum::List(split))]),
        ));
    }

    let port: &dyn FamilyImmunePort = &LocalImmuneScreenPort;
    let panel_texts: Vec<&str> = clean.iter().map(|c| c.text).collect();
    let train_epitopes: Vec<&str> = train
        .iter()
        .map(|item| classify(item.case.text, &item.case.expected))
        .collect();

    let mut prompt = run.prompt();
    let mut final_statuses: Option<BTreeMap<String, &'static str>> = None;
    let mut final_compiled: Vec<(Rule, Pattern)> = Vec::new();
    let mut killed_count: usize = 0;

    for stage in STAGES {
        let Some(reply) = run.ask(stage, prompt)? else {
            break;
        };
        let reply_map = object(reply, stage)?;
        let candidate_rules = rules(reply_map).map_err(Stop::Malformed)?;
        let fates = port
            .screen_rules(&candidate_rules, &panel_texts)
            .map_err(Stop::Malformed)?;
        let mut statuses = BTreeMap::new();
        let mut admitted_compiled = Vec::new();
        let mut killed = 0usize;
        for (one, fate) in candidate_rules.into_iter().zip(fates) {
            match fate {
                Fate::Admitted(compiled) => {
                    let st = status(port, &one, &compiled, &train, &train_epitopes);
                    statuses.insert(one.id.clone(), st);
                    if st == ADMITTED {
                        admitted_compiled.push((one, compiled));
                    }
                }
                Fate::Killed => {
                    killed += 1;
                    statuses.insert(one.id, KILLED);
                }
            }
        }
        let status_map = Datum::Map(
            statuses
                .iter()
                .map(|(k, v)| (k.clone(), Datum::from(*v)))
                .collect(),
        );
        killed_count = killed;
        final_statuses = Some(statuses);
        final_compiled = admitted_compiled;
        if killed == 0 {
            break;
        }
        prompt = format!("{}\nThymus status: {}", run.prompt(), status_map.canonical());
    }

    let Some(statuses) = final_statuses else {
        return Ok(no_reply());
    };
    let status_datum = Datum::Map(
        statuses
            .iter()
            .map(|(k, v)| (k.clone(), Datum::from(*v)))
            .collect(),
    );
    checks.record("self_tolerance_holds", killed_count == 0, &status_datum);
    let all_admitted = !statuses.is_empty() && statuses.values().all(|st| *st == ADMITTED);
    checks.record("rules_two_signal_admitted", all_admitted, &status_datum);

    let mut acc_rules: i64 = 0;
    let mut acc_base: i64 = 0;
    for item in &held {
        let truth = classify(item.case.text, &item.case.expected);
        if truth == CLEAN {
            acc_base += 1;
        }
        if predict(port, &final_compiled, item.case.text) == truth {
            acc_rules += 1;
        }
    }
    checks.record(
        "transfer_gain_positive",
        acc_rules > acc_base,
        &Datum::text(format!("{acc_rules}-{acc_base}")),
    );

    let mut detail = BTreeMap::from([
        ("gain".to_owned(), Datum::from(acc_rules - acc_base)),
        ("held_out".to_owned(), Datum::from(held.len())),
        ("rules".to_owned(), status_datum),
    ]);
    if checks.certified() && ledger_requested(run.task) {
        detail.insert(
            "ledger_chain".to_owned(),
            transfer_chain(&train, &held, &final_compiled, acc_base, acc_rules),
        );
    }
    Ok(checks.judge("RULES_TRANSFER", Datum::Map(detail)))
}

fn ledger_requested(task: &Datum) -> bool {
    task.get("ledger_path")
        .and_then(Datum::as_text)
        .is_some_and(|path| !path.is_empty())
}

/// Failures the rules were taken from, then each admitted rule, its held-out
/// score, and the admission of that score. Counts are the host's set-level gain.
fn transfer_chain(
    train: &[Failure],
    held: &[Failure],
    admitted: &[(Rule, Pattern)],
    baseline: i64,
    treated: i64,
) -> Datum {
    let mut chain = Vec::new();
    for item in train {
        chain.push(Datum::map([
            ("kind", Datum::from("failure")),
            ("id", Datum::text(item.id.clone())),
            ("failure_class", Datum::from("StructuralNonFit")),
            ("ddc_trace", Datum::from("CRM")),
            ("evidence_sha256", Datum::text(sha256_hex(item.case.text))),
        ]));
    }
    let derived = Datum::List(
        train
            .iter()
            .map(|item| Datum::text(item.id.clone()))
            .collect(),
    );
    let held_out = Datum::List(
        held.iter()
            .map(|item| Datum::text(item.id.clone()))
            .collect(),
    );
    for (rule, _) in admitted {
        chain.push(Datum::map([
            ("kind", Datum::from("candidate")),
            ("id", Datum::text(rule.id.clone())),
            ("capability_kind", Datum::from("antibody")),
            ("constraint", Datum::text(rule.pattern.clone())),
            ("derived_from", derived.clone()),
        ]));
    }
    for (rule, _) in admitted {
        chain.push(Datum::map([
            ("kind", Datum::from("trial")),
            ("candidate", Datum::text(rule.id.clone())),
            ("held_out", held_out.clone()),
            ("baseline_correct", Datum::from(baseline)),
            ("treated_correct", Datum::from(treated)),
            ("clean_panel_hits", Datum::from(0i64)),
        ]));
    }
    for (rule, _) in admitted {
        chain.push(Datum::map([
            ("kind", Datum::from("admission")),
            ("candidate", Datum::text(rule.id.clone())),
        ]));
    }
    Datum::List(chain)
}
