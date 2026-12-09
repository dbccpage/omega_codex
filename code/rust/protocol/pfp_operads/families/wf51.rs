//! WF51, exclusion hypotheses with cheapest falsifiers: models disagreeing about excluded
//! branches schedule bounded retests first using exact integer evaluation.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf51:v1

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::Zero;

use crate::datum::Datum;

use super::layer678::as_map;
use super::reading::{integers, object};
use super::{no_reply, refused, sha256_hex, typed_refusal, Checks, Family, Run, Stop, Verdict};

pub const FAMILY: Family = Family {
    workflow: "WF51",
    name: "Exclusion hypotheses with cheapest falsifiers",
    host_check: "exact_falsifier_and_open_branch_check",
    validate,
    walk,
};

const MAX_WIDTH: usize = 4096;

#[derive(Debug, Clone)]
struct ExclusionSpec {
    id: String,
    branch: String,
    points: Vec<BigInt>,
    cost: usize,
    classification: &'static str,
    tier: u8,
}

fn poly(coefficients: &[BigInt], x: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in coefficients.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

fn parse_branches(task: &Datum) -> Result<BTreeMap<String, (i64, i64)>, String> {
    let raw = task
        .get("branches")
        .and_then(as_map)
        .filter(|m| !m.is_empty())
        .ok_or_else(|| "branches must be a nonempty object".to_owned())?;
    let mut parsed = BTreeMap::new();
    let mut spans: Vec<(i64, i64, &str)> = Vec::with_capacity(raw.len());
    for (name, val) in raw {
        let pair = val
            .as_list()
            .filter(|p| p.len() == 2)
            .ok_or_else(|| "each branch is [lo, hi]".to_owned())?;
        let lo = pair[0]
            .as_int()
            .and_then(|x| i64::try_from(x).ok())
            .ok_or_else(|| format!("{name}: lo must fit i64"))?;
        let hi = pair[1]
            .as_int()
            .and_then(|x| i64::try_from(x).ok())
            .ok_or_else(|| format!("{name}: hi must fit i64"))?;
        if lo > hi {
            return Err("each branch needs lo <= hi".to_owned());
        }
        parsed.insert(name.clone(), (lo, hi));
        spans.push((lo, hi, name.as_str()));
    }
    spans.sort_unstable();
    for win in spans.windows(2) {
        if win[0].1 >= win[1].0 {
            return Err("branches must be disjoint".to_owned());
        }
    }
    let total_width: usize = spans
        .iter()
        .map(|(lo, hi, _)| usize::try_from((*hi as i128 - *lo as i128 + 1) as u128).unwrap_or(usize::MAX))
        .sum();
    if total_width > MAX_WIDTH {
        return Err("branches too wide to scan".to_owned());
    }
    Ok(parsed)
}

fn parse_params(task: &Datum) -> Result<(Vec<BigInt>, BTreeMap<String, (i64, i64)>, usize, usize, usize, bool), String> {
    let coeffs = task
        .get("coefficients")
        .and_then(integers)
        .filter(|c| !c.is_empty())
        .ok_or_else(|| "coefficients must be a nonempty list of exact ints".to_owned())?;
    let branches = parse_branches(task)?;
    let read_usize = |key: &str, min_val: i64| -> Result<usize, String> {
        let n = task
            .get(key)
            .and_then(Datum::as_int)
            .and_then(|x| i64::try_from(x).ok())
            .ok_or_else(|| format!("{key} must be an exact int"))?;
        if n < min_val {
            return Err(format!("{key} out of range"));
        }
        usize::try_from(n).map_err(|_| format!("{key} out of range"))
    };
    let retest_budget = read_usize("retest_budget", 0)?;
    let dead_floor = read_usize("dead_floor", 0)?;
    let min_families = read_usize("min_families", 1)?;
    let Datum::Bool(retest) = task.get("retest").ok_or("retest must be a bool")? else {
        return Err("retest must be a bool".to_owned());
    };
    Ok((coeffs, branches, retest_budget, dead_floor, min_families, *retest))
}

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    parse_params(task).map(|_| ())
}

fn parse_exclusions(
    reply: &Datum,
    branches: &BTreeMap<String, (i64, i64)>,
    min_families: usize,
) -> Result<Vec<ExclusionSpec>, Result<Verdict, Stop>> {
    let listed = reply
        .get("exclusions")
        .and_then(Datum::as_list)
        .ok_or_else(|| Err(Stop::Malformed("exclusions required".to_owned())))?;
    let mut out = Vec::with_capacity(listed.len());
    let mut seen_ids = BTreeSet::new();

    for row in listed {
        let branch = row
            .get("branch")
            .and_then(Datum::as_text)
            .filter(|b| branches.contains_key(*b))
            .ok_or_else(|| Err(Stop::Malformed("unknown branch".to_owned())))?
            .to_owned();
        let id = row
            .get("id")
            .and_then(Datum::as_text)
            .filter(|s| !s.trim().is_empty())
            .ok_or_else(|| Ok(refused("EXCLUSION_FIELD_EMPTY", Datum::map([]))))?
            .to_owned();
        if !seen_ids.insert(id.clone()) {
            return Err(Ok(refused("EXCLUSION_ID_DUPLICATE", Datum::map([]))));
        }

        let falsifier_list = match row.get("falsifier") {
            None | Some(Datum::Null) => Vec::new(),
            Some(Datum::List(items)) => items.clone(),
            Some(_) => return Err(Err(Stop::Malformed("falsifier must be a list of points".to_owned()))),
        };
        let points: Vec<BigInt> = falsifier_list
            .iter()
            .map(|p| p.as_int().cloned())
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| Err(Stop::Malformed("falsifier point must be exact int".to_owned())))?;
        if points.is_empty() {
            return Err(Ok(refused(
                "EXCLUSION_WITHOUT_FALSIFIER",
                Datum::map([("reason", Datum::text(format!("EXCLUSION_WITHOUT_FALSIFIER: {id}")))]),
            )));
        }

        let votes = row
            .get("votes")
            .and_then(Datum::as_list)
            .unwrap_or(&[]);
        let mut fam_positions: BTreeMap<String, (bool, bool)> = BTreeMap::new();
        let mut any_excludes = false;
        for vote in votes {
            let Some(seat) = vote.get("seat").and_then(Datum::as_text) else {
                continue;
            };
            let Some(family) = vote.get("family").and_then(Datum::as_text) else {
                continue;
            };
            let Some(&Datum::Bool(excludes)) = vote.get("excludes") else {
                return Err(Ok(refused("EXCLUSION_FIELD_EMPTY", Datum::map([]))));
            };
            if seat.trim().is_empty() || family.trim().is_empty() {
                return Err(Ok(refused("EXCLUSION_FIELD_EMPTY", Datum::map([]))));
            }
            if excludes {
                any_excludes = true;
            }
            let entry = fam_positions.entry(family.to_owned()).or_insert((false, false));
            if excludes {
                entry.0 = true;
            } else {
                entry.1 = true;
            }
        }
        if !any_excludes {
            return Err(Ok(refused(
                "EXCLUSION_WITHOUT_SUPPORT",
                Datum::map([("reason", Datum::text(format!("EXCLUSION_WITHOUT_SUPPORT: no seat proposes {id}")))]),
            )));
        }

        let any_split_or_against = fam_positions
            .values()
            .any(|&(saw_true, saw_false)| !saw_true || saw_false);
        let (classification, tier) = if any_split_or_against {
            ("FRONTIER", 0u8)
        } else if fam_positions.len() >= min_families {
            ("PROBABLY_DEAD", 2u8)
        } else {
            ("UNCORROBORATED", 1u8)
        };

        let cost = points.len();
        out.push(ExclusionSpec {
            id,
            branch,
            points,
            cost,
            classification,
            tier,
        });
    }
    Ok(out)
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let (coeffs, branches, retest_budget, dead_floor, min_families, retest) =
        parse_params(run.task).map_err(Stop::Malformed)?;
    let Some(exclude_reply) = run.ask("exclude", run.prompt())? else {
        return Ok(no_reply());
    };
    let exclude_map = object(exclude_reply, "exclude")?;
    let specs = match parse_exclusions(exclude_map, &branches, min_families) {
        Ok(specs) => specs,
        Err(verdict_or_stop) => return verdict_or_stop,
    };

    for h in &specs {
        let (lo, hi) = branches[&h.branch];
        let lo_big = BigInt::from(lo);
        let hi_big = BigInt::from(hi);
        let inside = h.points.iter().all(|x| *x >= lo_big && *x <= hi_big);
        if !checks.record(
            &format!("falsifier_within_branch:{}", h.id),
            inside,
            &Datum::text(format!("{:?}", h.points)),
        ) {
            return Ok(refused(
                "FALSIFIER_OUTSIDE_BRANCH",
                Datum::map([("exclusion", Datum::text(h.id.clone()))]),
            ));
        }
    }

    let budget = if retest { retest_budget } else { 0 };
    let mut skipped: BTreeMap<String, &'static str> = BTreeMap::new();
    let mut ranked: Vec<&ExclusionSpec> = Vec::new();
    for h in &specs {
        if h.classification == "PROBABLY_DEAD" && h.cost > dead_floor {
            skipped.insert(h.id.clone(), "DEAD_ABOVE_FLOOR");
        } else {
            ranked.push(h);
        }
    }
    ranked.sort_by(|a, b| a.tier.cmp(&b.tier).then(a.cost.cmp(&b.cost)).then(a.id.cmp(&b.id)));

    let mut order: Vec<String> = Vec::new();
    let mut spent: usize = 0;
    for h in ranked {
        if spent + h.cost > budget {
            skipped.insert(h.id.clone(), "OVER_BUDGET");
            continue;
        }
        order.push(h.id.clone());
        spent += h.cost;
    }

    let mut status: BTreeMap<String, &'static str> = specs
        .iter()
        .map(|h| (h.id.clone(), h.classification))
        .collect();
    let by_id: BTreeMap<&str, &ExclusionSpec> = specs.iter().map(|h| (h.id.as_str(), h)).collect();
    for eid in &order {
        let h = by_id[eid.as_str()];
        let refuted = h.points.iter().any(|x| poly(&coeffs, x).is_zero());
        status.insert(eid.clone(), if refuted { "REFUTED" } else { "SURVIVED_TEST" });
    }

    checks.record(
        "retest_within_budget",
        spent <= budget,
        &Datum::text(format!("{spent}|{budget}")),
    );

    let closed: BTreeSet<&str> = specs
        .iter()
        .filter(|h| status[&h.id] != "REFUTED")
        .map(|h| h.branch.as_str())
        .collect();
    let open_branches: Vec<String> = branches
        .keys()
        .filter(|b| !closed.contains(b.as_str()))
        .cloned()
        .collect();

    let plan_datum = Datum::map([
        ("budget", Datum::from(budget)),
        (
            "classification",
            Datum::Map(specs.iter().map(|h| (h.id.clone(), Datum::from(h.classification))).collect()),
        ),
        ("cost", Datum::from(spent)),
        ("order", Datum::List(order.iter().map(|s| Datum::text(s.clone())).collect())),
        (
            "skipped",
            Datum::Map(skipped.iter().map(|(k, v)| (k.clone(), Datum::from(*v))).collect()),
        ),
    ]);
    let status_datum = Datum::Map(
        status
            .iter()
            .map(|(k, v)| (k.clone(), Datum::from(*v)))
            .collect(),
    );
    let open_datum = Datum::List(open_branches.iter().map(|b| Datum::text(b.clone())).collect());
    let closed_datum = Datum::List(closed.iter().map(|b| Datum::from(*b)).collect());
    let base_detail = || {
        BTreeMap::from([
            ("closed".to_owned(), closed_datum.clone()),
            ("open".to_owned(), open_datum.clone()),
            ("plan".to_owned(), plan_datum.clone()),
            ("status".to_owned(), status_datum.clone()),
        ])
    };

    let solve_prompt = format!("{}\nOpen branches: {}", run.prompt(), open_branches.join(", "));
    let Some(solve_reply) = run.ask("solve", solve_prompt)? else {
        return Ok(refused("NO_ADMISSIBLE_REPLY", Datum::Map(base_detail())));
    };
    let solve_map = as_map(solve_reply).ok_or_else(|| Stop::Malformed("solve reply needs root".to_owned()))?;
    let Some(root_val) = solve_map.get("root") else {
        return Err(Stop::Malformed("solve reply needs root".to_owned()));
    };

    if matches!(root_val, Datum::Null) {
        let mut all_nonzero = true;
        for b in &open_branches {
            let (lo, hi) = branches[b];
            for x in lo..=hi {
                if poly(&coeffs, &BigInt::from(x)).is_zero() {
                    all_nonzero = false;
                    break;
                }
            }
            if !all_nonzero {
                break;
            }
        }
        if !checks.record("no_root_in_open_branches", all_nonzero, &open_datum) {
            return Ok(refused("MISSED_ROOT_IN_OPEN_BRANCH", Datum::Map(base_detail())));
        }
        let mut detail = base_detail();
        if all_nonzero && !retest {
            if let Some(hidden) = hidden_root_branch(&coeffs, &branches, &closed) {
                if ledger_requested(run.task) {
                    detail.insert(
                        "ledger_failures".to_owned(),
                        Datum::List(vec![Datum::map([
                            ("failure_id", Datum::text(format!("branch_drop:{hidden}"))),
                            ("failure_class", Datum::from("BRANCH_DROP_EXHAUSTION")),
                            ("ddc_trace", Datum::from("CRM")),
                            (
                                "evidence_sha256",
                                Datum::text(sha256_hex(&format!("{hidden}:{coeffs:?}"))),
                            ),
                        ])]),
                    );
                }
            }
        }
        return Ok(typed_refusal(
            "NO_ROOT_IN_OPEN_BRANCHES",
            Datum::Map(detail),
        ));
    }

    let root = root_val
        .as_int()
        .cloned()
        .ok_or_else(|| Stop::Malformed("root must be an exact int".to_owned()))?;
    let in_open = open_branches.iter().any(|b| {
        let (lo, hi) = branches[b];
        root >= BigInt::from(lo) && root <= BigInt::from(hi)
    });
    if !checks.record("root_in_open_branch", in_open, &Datum::text(root.to_string())) {
        let mut detail = base_detail();
        detail.insert("root".to_owned(), Datum::Int(root));
        return Ok(refused("ANSWER_IN_CLOSED_BRANCH", Datum::Map(detail)));
    }
    let root_ok = poly(&coeffs, &root).is_zero();
    checks.record("root_verified", root_ok, &Datum::text(root.to_string()));
    let mut detail = base_detail();
    detail.insert("root".to_owned(), Datum::Int(root));
    Ok(checks.judge("ROOT_CERTIFIED", Datum::Map(detail)))
}

fn ledger_requested(task: &Datum) -> bool {
    task.get("ledger_path")
        .and_then(Datum::as_text)
        .is_some_and(|path| !path.is_empty())
}

/// A closed branch that still contains an integer root. Retest was not spent there.
fn hidden_root_branch(
    coeffs: &[BigInt],
    branches: &BTreeMap<String, (i64, i64)>,
    closed: &BTreeSet<&str>,
) -> Option<String> {
    closed.iter().find_map(|branch| {
        let (lo, hi) = branches[*branch];
        (lo..=hi)
            .any(|x| poly(coeffs, &BigInt::from(x)).is_zero())
            .then(|| (*branch).to_owned())
    })
}
