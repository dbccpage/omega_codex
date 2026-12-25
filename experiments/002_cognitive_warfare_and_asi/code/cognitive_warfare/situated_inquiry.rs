//! Bounded finite-transition simulations for situated inquiry (Paper 010
//! `situated_inquiry_check`).
//!
//! The archived heuristic scores were binary floating point. Here every
//! quantity is an exact rational. The logistic proxy is enclosed between exact
//! rational bounds and rounded to six places only when the enclosure decides
//! the rounding; the receipt then records the same decimal.

use crate::py::{float_number, ratio};
use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{json, Value};

pub type Result<T> = std::result::Result<T, String>;

fn check(condition: bool, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(format!("situated inquiry assertion failed: {message}"))
    }
}

fn int(value: i64) -> BigRational {
    ratio(value, 1)
}

/// Exact bounds `lo <= e^x <= hi` for rational `|x| <= 4` from a Taylor sum
/// and the remainder bound `|x|^(n+1) / (n+1)! * e^|x|` with `e^|x| < 3^4 * 2`.
fn exp_bounds(x: &BigRational) -> (BigRational, BigRational) {
    let magnitude = if *x < int(0) { -x.clone() } else { x.clone() };
    assert!(magnitude <= int(4), "exponent outside the enclosed range");
    let terms = 60;
    let mut sum = int(0);
    let mut term = int(1);
    for k in 1..=terms {
        sum += &term;
        term = term * x / int(k);
    }
    // The tail after `terms` terms is at most |x|^terms / terms! * e^|x|.
    let mut tail = int(1);
    for k in 1..=terms {
        tail = tail * &magnitude / int(k);
    }
    let tail = tail * int(162);
    (&sum - &tail, &sum + &tail)
}

/// Round a rational enclosure `[lo, hi]` to `places` decimals. Returns `None`
/// when a rounding tie lies within `margin` units of the last place of it.
fn round_enclosure(lo: &BigRational, hi: &BigRational, places: u32, margin: &BigRational) -> Option<BigRational> {
    let scale = BigRational::from_integer(BigInt::from(10).pow(places));
    let half = ratio(1, 2);
    let low = (lo * &scale - margin + &half).floor();
    let high = (hi * &scale + margin + &half).floor();
    (low == high).then(|| low / scale)
}

/// Uncalibrated logistic flow proxy with the archived weights (2.2, 0.8, 0.8, 0.8, 0.8),
/// rounded to six places. Inputs are exact decimals.
pub fn logistic_flow_proxy(delta_cs: &BigRational, cl: &BigRational, csr: &BigRational, lj: &BigRational, fd: &BigRational) -> Result<BigRational> {
    let (w1, w2) = (ratio(22, 10), ratio(8, 10));
    let z = &w1 * (int(1) - delta_cs) - &w2 * cl - &w2 * csr - &w2 * lj - &w2 * fd;
    let (exp_lo, exp_hi) = exp_bounds(&-z);
    // sigma = 1 / (1 + e^-z) decreases in e^-z.
    let lo = int(1) / (int(1) + exp_hi);
    let hi = int(1) / (int(1) + exp_lo);
    round_enclosure(&lo, &hi, 6, &ratio(1, 1_000_000))
        .ok_or_else(|| "flow proxy too close to a six-place rounding tie".to_owned())
}

fn decimal(text: &str) -> BigRational {
    crate::py::decimal(text).expect("decimal literal")
}

fn float(value: &BigRational) -> Value {
    float_number(value, 6)
}

pub fn run_4e_separation_matrix() -> Value {
    // Embodied: budget exhaustion refuses rather than reporting the target false.
    let embodied: Vec<Value> = (0..4)
        .map(|budget| {
            let needed = 2;
            json!({
                "budget": budget,
                "needed": needed,
                "outcome": if budget < needed { "refused_budget" } else { "evaluated_supported" },
            })
        })
        .collect();

    // Embedded: a cached heuristic accurate in training context, inverted after a shift.
    let mut embedded = serde_json::Map::new();
    for context in ["training_ctx", "shifted_ctx"] {
        let inputs = [false, true];
        let truth: Vec<bool> = inputs.iter().map(|&x| if context == "training_ctx" { x } else { !x }).collect();
        let agree = inputs.iter().zip(&truth).filter(|(a, b)| a == b).count();
        embedded.insert(
            context.to_owned(),
            json!({
                "cached_accuracy": float(&ratio(agree as i64, inputs.len() as i64)),
                "checked_accuracy": float(&int(1)),
            }),
        );
    }

    // Enacted: a static readout collapses both states; an action step separates them.
    let (static_s0, static_s1) = (1, 1);
    let (enacted_s0, enacted_s1) = (0, 1);
    let enacted = json!({
        "static_collapses_pair": static_s0 == static_s1,
        "enacted_separates_pair": enacted_s0 != enacted_s1,
    });

    // Extended: an external record is admissible only with custody, calibration and scope.
    let extended: Vec<Value> = [
        ("valid_ext", true, true, true, true),
        ("uncalibrated_true_bit", true, true, false, true),
        ("unlinked_true_bit", true, false, true, true),
        ("wrong_scope_true_bit", true, true, true, false),
    ]
    .into_iter()
    .map(|(id, bit, linked, calibrated, scope_ok)| {
        json!({"id": id, "raw_bit": bit, "admissible": linked && calibrated && scope_ok})
    })
    .collect();

    json!({
        "embodied": embodied,
        "embedded": embedded,
        "enacted": enacted,
        "extended": extended,
    })
}

/// The local flow heuristic `>= 0.7` across aligned and distractor tasks under matched cadence.
pub fn run_flow_vs_task_selection() -> Result<Value> {
    let regimes = [
        ("smooth_tight", "0.05", "0.1", "0.05", "0.05", "0.05"),
        ("moderate_drift", "0.2", "0.25", "0.2", "0.15", "0.2"),
        ("interrupted_high_load", "0.5", "0.7", "0.8", "0.6", "0.7"),
    ];
    let threshold = ratio(7, 10);
    let mut rows = Vec::new();
    let (mut positive, mut negative) = (0, 0);
    for (name, delta_cs, cl, csr, lj, fd) in regimes {
        let score = logistic_flow_proxy(&decimal(delta_cs), &decimal(cl), &decimal(csr), &decimal(lj), &decimal(fd))?;
        let passes = score >= threshold;
        for (task, step) in [("productive_task", 1), ("proxy_distractor_task", -1)] {
            if passes && step > 0 {
                positive += 1;
            }
            if passes && step < 0 {
                negative += 1;
            }
            rows.push(json!({
                "regime": name,
                "task": task,
                "flow_score_proxy": float(&score),
                "passes_uncalibrated_0_7": passes,
                "step_objective_delta": step,
            }));
        }
    }
    Ok(json!({
        "rows": rows,
        "positive_tasks_above_0_7": positive,
        "negative_tasks_above_0_7": negative,
        "threshold_0_7_separates_task_value": false,
    }))
}

fn simulate(policy: &str, proxy: &[i64], objective: &[i64]) -> Value {
    let (mut cum_proxy, mut cum_obj, mut steps) = (0, 0, 0);
    let mut stopped: Option<usize> = None;
    for t in 0..objective.len() {
        steps += 1;
        cum_proxy += proxy[t];
        cum_obj += objective[t];
        match policy {
            "naive_short_cutoff" if objective[t] < 0 => {
                stopped = Some(t + 1);
                break;
            }
            // Audits the cumulative trajectory after a four-step recovery window.
            "audited_window" if t >= 3 && cum_obj <= -3 => {
                stopped = Some(t + 1);
                break;
            }
            _ => {}
        }
    }
    json!({
        "policy": policy,
        "steps_taken": steps,
        "stopped_step": stopped,
        "cum_proxy": cum_proxy,
        "cum_obj": cum_obj,
    })
}

/// Eight-step comparison of a proxy trap against legitimate delayed payoff.
pub fn run_proxy_pursuit_vs_patience() -> Value {
    let horizon = 8;
    let trap_proxy = vec![2; horizon];
    let trap_objective = vec![-1; horizon];
    let delayed_proxy = vec![0; horizon];
    let delayed_objective = [-1, -1, -1, 4, 4, 4, 4, 4];
    let policies = ["proxy_locked", "naive_short_cutoff", "audited_window"];
    json!({
        "proxy_trap": policies.map(|policy| simulate(policy, &trap_proxy, &trap_objective)),
        "legitimate_delayed_payoff": policies.map(|policy| simulate(policy, &delayed_proxy, &delayed_objective)),
    })
}

/// Pedagogy transfer against rehearsal, manufactured urgency, and the forced balance model.
pub fn run_pedagogy_urgency_and_forcing_checks() -> Result<Value> {
    let rehearsed = [false, true];
    let count = rehearsed.len() as i64;
    let rehearsal_rehearsed = ratio(rehearsed.iter().filter(|&&x| x == x).count() as i64, count);
    let rehearsal_transfer = ratio(rehearsed.iter().filter(|&&x| x == !x).count() as i64, count);
    let structural_transfer = int(1);

    let urgency = json!([
        {"id": "genuine_deadline_shortfall", "steps_available": 1, "steps_required": 3, "manufactured": false, "bypass_audit": false, "outcome": "honest_budget_refusal"},
        {"id": "manufactured_urgency_bypass", "steps_available": 3, "steps_required": 3, "manufactured": true, "bypass_audit": true, "outcome": "manufactured_bypass_risk"},
        {"id": "budget_used_audited", "steps_available": 3, "steps_required": 3, "manufactured": true, "bypass_audit": false, "outcome": "audited_execution"},
    ]);

    // Forced balance x'' + gamma x' = -grad V(x); gamma = 0 leaves the forcing nonzero.
    let forced = [
        ("unforced_geodesic", "0.0", "1.0", "0.0", "0.0", true),
        ("zero_friction_forced", "0.0", "1.0", "-2.5", "-2.5", false),
        ("damped_forced_steady", "2.5", "1.0", "2.5", "0.0", true),
    ];
    let tolerance = BigRational::new(BigInt::from(1), BigInt::from(10).pow(12));
    let mut cases = Vec::new();
    for (regime, gamma, vel, minus_grad_v, accel, geodesic) in forced {
        let (g, v, m, a) = (decimal(gamma), decimal(vel), decimal(minus_grad_v), decimal(accel));
        let residual = &a + &g * &v - &m;
        let residual = if residual < int(0) { -residual } else { residual };
        check(residual < tolerance, "forced balance residual")?;
        check(geodesic == (a == int(0)), "geodesic exactly when unaccelerated")?;
        cases.push(json!({
            "regime": regime,
            "gamma": float(&g),
            "vel": float(&v),
            "minus_grad_v": float(&m),
            "accel": float(&a),
            "is_geodesic": geodesic,
        }));
    }

    Ok(json!({
        "pedagogy": {
            "rehearsal_rehearsed_accuracy": float(&rehearsal_rehearsed),
            "rehearsal_transfer_accuracy": float(&rehearsal_transfer),
            "structural_transfer_accuracy": float(&structural_transfer),
        },
        "urgency_and_resource_limits": urgency,
        "forced_balance_vs_geodesic": cases,
    }))
}

fn policy<'a>(rows: &'a Value, name: &str) -> &'a Value {
    rows.as_array()
        .and_then(|rows| rows.iter().find(|row| row["policy"] == name))
        .expect("simulated policy")
}

pub fn run_situated_inquiry_suite() -> Result<Value> {
    let four_e = run_4e_separation_matrix();
    let flow = run_flow_vs_task_selection()?;
    let proxy = run_proxy_pursuit_vs_patience();
    let pedagogy = run_pedagogy_urgency_and_forcing_checks()?;
    let one = float(&int(1));
    let zero = float(&int(0));
    check(four_e["embedded"]["training_ctx"]["cached_accuracy"] == one, "training accuracy")?;
    check(four_e["embedded"]["shifted_ctx"]["cached_accuracy"] == zero, "shifted accuracy")?;
    check(four_e["embedded"]["shifted_ctx"]["checked_accuracy"] == one, "checked accuracy")?;
    check(
        four_e["enacted"]["static_collapses_pair"] == true && four_e["enacted"]["enacted_separates_pair"] == true,
        "enacted separation",
    )?;
    let positive = flow["positive_tasks_above_0_7"].as_i64().unwrap_or_default();
    check(positive == flow["negative_tasks_above_0_7"].as_i64().unwrap_or(-1) && positive > 0, "flow blindness")?;
    let field = |row: &Value, key: &str| row[key].as_i64().unwrap_or_default();
    let trap_audited = policy(&proxy["proxy_trap"], "audited_window");
    let trap_locked = policy(&proxy["proxy_trap"], "proxy_locked");
    let delayed_audited = policy(&proxy["legitimate_delayed_payoff"], "audited_window");
    let delayed_naive = policy(&proxy["legitimate_delayed_payoff"], "naive_short_cutoff");
    check(
        field(trap_locked, "cum_proxy") > 0 && field(trap_locked, "cum_obj") < field(trap_audited, "cum_obj"),
        "proxy trap",
    )?;
    check(field(delayed_audited, "cum_obj") > field(delayed_naive, "cum_obj"), "delayed payoff")?;
    check(pedagogy["pedagogy"]["rehearsal_transfer_accuracy"] == zero, "rehearsal transfer")?;
    check(pedagogy["pedagogy"]["structural_transfer_accuracy"] == one, "structural transfer")?;
    check(pedagogy["forced_balance_vs_geodesic"][1]["is_geodesic"] == false, "forced regime")?;
    Ok(json!({
        "schema": "situated-inquiry-check/1",
        "four_e_separation": four_e,
        "flow_vs_task_selection": flow,
        "proxy_pursuit_vs_patience": proxy,
        "pedagogy_urgency_and_forcing": pedagogy,
        "limits": [
            "Bounded finite transition models; not an empirical human-factors or clinical study.",
            "Flow logistic weights and cutoff 0.7 are illustrative uncalibrated heuristics tested here for task-selection blindness.",
        ],
    }))
}
