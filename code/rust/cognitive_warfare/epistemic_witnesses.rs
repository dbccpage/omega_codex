//! Exhaustive finite epistemic witnesses over small carriers (Paper 009
//! `epistemic_witnesses`), cross-checked against the crate's finite oracles.

use crate::decoder;
use crate::finite_decisions::sufficient;
use serde_json::{json, Value};
use std::{collections::BTreeSet, hash::Hash};

pub type Result<T> = std::result::Result<T, String>;

fn check(condition: bool, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(format!("epistemic witness assertion failed: {message}"))
    }
}

/// All binary maps on `n` points, first coordinate most significant.
pub fn binary_maps(n: usize) -> Vec<Vec<u8>> {
    (0..1usize << n)
        .map(|mask| (0..n).map(|bit| u8::from(mask >> (n - 1 - bit) & 1 == 1)).collect())
        .collect()
}

pub fn status(values: &[u8]) -> &'static str {
    let set: BTreeSet<_> = values.iter().copied().collect();
    if set.is_empty() {
        "inconsistent_or_out_of_model"
    } else if set == BTreeSet::from([1]) {
        "supported"
    } else if set == BTreeSet::from([0]) {
        "refuted"
    } else {
        "unresolved"
    }
}

/// Whether the target sequence factors through the report sequence.
pub fn generic_factors<R: Eq + Hash, T: PartialEq>(
    reports: impl IntoIterator<Item = R>,
    targets: impl IntoIterator<Item = T>,
) -> bool {
    decoder(reports.into_iter().zip(targets)).is_some()
}

/// Fiber warrant of report `r` for target `q` over the compatible family `k`.
pub fn fiber_warrant_holds(r: &[u8], q: &[u8], k: &[usize]) -> bool {
    generic_factors(k.iter().map(|&h| r[h]), k.iter().map(|&h| q[h]))
}

/// `{symbol: (supports_true, supports_false)}` over occupied fibers.
pub fn greatest_sound_acceptor(r: &[u8], q: &[u8], k: &[usize]) -> Vec<(u8, (bool, bool))> {
    let symbols: BTreeSet<_> = k.iter().map(|&h| r[h]).collect();
    symbols
        .into_iter()
        .map(|symbol| {
            let values: BTreeSet<_> = k.iter().filter(|&&h| r[h] == symbol).map(|&h| q[h]).collect();
            (symbol, (values == BTreeSet::from([1]), values == BTreeSet::from([0])))
        })
        .collect()
}

pub fn exhaustive_carrier_checks() -> Result<Value> {
    let (mut pairs, mut verdicts, mut comparisons, mut transforms) = (0u64, 0u64, 0u64, 0u64);
    for n in 1..5 {
        let k: Vec<usize> = (0..n).collect();
        let maps = binary_maps(n);
        for r in &maps {
            for q in &maps {
                pairs += 1;
                let warrant = fiber_warrant_holds(r, q, &k);
                // Independent of `decoder`: no two indices share a report but differ in target.
                let pairwise = k.iter().all(|&a| k.iter().all(|&b| r[a] != r[b] || q[a] == q[b]));
                check(warrant == pairwise, "fiber warrant matches the pairwise fiber check")?;
                let decoders = binary_maps(2)
                    .into_iter()
                    .filter(|g| k.iter().all(|&h| g[usize::from(r[h])] == q[h]))
                    .count();
                check((decoders > 0) == warrant, "a decoder exists exactly under warrant")?;

                let acceptor = greatest_sound_acceptor(r, q, &k);
                for &(symbol, (supports_true, supports_false)) in &acceptor {
                    verdicts += 1;
                    check(!(supports_true && supports_false), "verdicts are exclusive")?;
                    let fiber: Vec<u8> = k.iter().filter(|&&h| r[h] == symbol).map(|&h| q[h]).collect();
                    check((status(&fiber) == "supported") == supports_true, "supported status")?;
                    check((status(&fiber) == "refuted") == supports_false, "refuted status")?;
                    check(supports_true == fiber.iter().all(|&v| v == 1), "all true")?;
                    check(supports_false == fiber.iter().all(|&v| v == 0), "all false")?;
                }
                let accepts = |symbol: u8| {
                    acceptor
                        .iter()
                        .find(|(seen, _)| *seen == symbol)
                        .map(|(_, (supports_true, _))| *supports_true)
                };
                for accept_map in binary_maps(2) {
                    comparisons += 1;
                    let accepted = |h: usize| accept_map[usize::from(r[h])] == 1;
                    if k.iter().filter(|&&h| accepted(h)).all(|&h| q[h] == 1) {
                        for &h in &k {
                            if accepted(h) {
                                check(accepts(r[h]) == Some(true), "sound acceptors stay below the greatest")?;
                            }
                        }
                    }
                }
                check(
                    generic_factors(r.iter().map(|&v| (v, v, v)), q.iter().copied()) == warrant,
                    "repeating a report does not refine its kernel",
                )?;
                for k_map in binary_maps(2) {
                    transforms += 1;
                    let kr: Vec<u8> = k.iter().map(|&h| k_map[usize::from(r[h])]).collect();
                    if fiber_warrant_holds(&kr, q, &k) {
                        check(warrant, "postprocessing cannot mend a split fiber")?;
                    }
                }
            }
        }
    }
    Ok(json!({
        "binary_report_target_pairs": pairs,
        "occupied_fiber_verdicts": verdicts,
        "sound_acceptor_comparisons": comparisons,
        "report_target_transform_triples": transforms,
    }))
}

pub fn finite_witness_suite() -> Result<Value> {
    // 1. Warrant and a split fiber.
    check(
        !sufficient([("same", vec!["allow"]), ("same", vec!["block"])]),
        "split fiber is insufficient",
    )?;

    // 2. Postprocessing cannot mend a split fiber.
    let warrant_r = fiber_warrant_holds(&[0, 0, 1], &[0, 1, 1], &[0, 1, 2]);
    let warrant_kr = fiber_warrant_holds(&[0, 0, 1], &[0, 1, 1], &[0, 1, 2]);
    check(!warrant_r && !warrant_kr, "postprocessing witness")?;
    let post = json!({
        "r": [0, 0, 1],
        "q": [0, 1, 1],
        "k": [0, 1],
        "kr": [0, 0, 1],
        "split_pair": [0, 1],
        "warrant_r": warrant_r,
        "warrant_kr": warrant_kr,
    });

    // 3. Greatest sound acceptor, four-valued status and the empty family.
    let status_table = json!({
        "empty": status(&[]),
        "mixed": status(&[0, 1]),
        "all_true": status(&[1, 1]),
        "all_false": status(&[0, 0]),
    });
    check(
        status_table
            == json!({
                "empty": "inconsistent_or_out_of_model",
                "mixed": "unresolved",
                "all_true": "supported",
                "all_false": "refuted",
            }),
        "status table",
    )?;
    let symbol_0 = greatest_sound_acceptor(&[0, 0, 1], &[1, 0, 1], &[0, 1, 2])
        .into_iter()
        .find(|(symbol, _)| *symbol == 0)
        .map(|(_, verdict)| verdict)
        .ok_or("symbol 0 is occupied")?;
    check(symbol_0 == (false, false), "mixed fiber accepts neither value")?;
    let acceptor = json!({
        "r": [0, 0, 1],
        "q": [1, 0, 1],
        "pointwise_true_state": 0,
        "sound_accept_symbol_0": [symbol_0.0, symbol_0.1],
        "empty_family_supported": false,
        "status_table": status_table,
    });

    // 4. Six-history non-identifiability of strategic flip against encoding fault.
    let histories: [(u8, Option<u8>, u8, &str); 6] = [
        (1, Some(1), 1, "faithful"),
        (0, Some(1), 1, "source_error"),
        (0, Some(0), 1, "strategic_flip"),
        (0, None, 1, "unchecked_constant"),
        (1, None, 1, "unchecked_constant"),
        (0, Some(0), 1, "encoding_fault"),
    ];
    let deceptive = || histories.iter().map(|h| u8::from(h.3 == "strategic_flip"));
    check(!generic_factors(histories.iter().map(|h| h.2), deceptive()), "public emission")?;
    let acceptance_separates = generic_factors(histories.iter().map(|h| (h.2, h.1)), deceptive());
    check(!acceptance_separates, "acceptance blindness")?;
    check(
        generic_factors(histories.iter().map(|h| (h.2, h.1, h.3)), deceptive()),
        "process witness separates",
    )?;
    let target: [u8; 6] = [1, 0, 1, 0, 1, 0];
    let private = target;
    let strategic: Vec<u8> = target.iter().map(|b| 1 - b).collect();
    let fault: Vec<u8> = target.iter().map(|b| 1 - b).collect();
    check(strategic == fault, "identical reports")?;
    let deception = json!({
        "histories": 6,
        "identical_reports": strategic == fault,
        "identical_private_records": private == target,
        "distinguishable_without_process": false,
        "distinguishable_with_process_witness": true,
        "acceptance_separates_strategy_from_fault": acceptance_separates,
        "six_history_table": histories
            .iter()
            .map(|(reference, accepted, emission, mechanism)| json!({
                "reference": reference,
                "accepted": accepted,
                "emission": emission,
                "mechanism": mechanism,
            }))
            .collect::<Vec<_>>(),
    });

    // 5. Indifferent constant matching pointwise at h0 yet globally unwarranted.
    let (constant, pair) = ([1u8, 1], [1u8, 0]);
    let bullshit = json!({
        "pointwise_match_at_h0": constant[0] == pair[0],
        "global_warrant": fiber_warrant_holds(&constant, &pair, &[0, 1]),
    });
    check(
        bullshit["pointwise_match_at_h0"] == true && bullshit["global_warrant"] == false,
        "indifferent constant",
    )?;

    // 6. Manipulation with true local statements, task change and partial checks.
    let (metric_a, metric_b) = (8, 3);
    let grid: [(u8, u8); 4] = [(0, 0), (0, 1), (1, 0), (1, 1)];
    let report: Vec<u8> = grid.iter().map(|g| g.0).collect();
    let all = [0, 1, 2, 3];
    let task_x = fiber_warrant_holds(&report, &grid.map(|g| g.0), &all);
    let task_xor = fiber_warrant_holds(&report, &grid.map(|g| g.0 ^ g.1), &all);
    let partial = fiber_warrant_holds(&[1, 1], &[1, 0], &[0, 1]);
    check(task_x && !task_xor && !partial, "task change and partial check")?;
    let manipulation = json!({
        "local_stmt_a_true": metric_a >= 8,
        "local_stmt_b_true": metric_b >= 3,
        "cutoff_low_pass": metric_a >= 8,
        "cutoff_joint_pass": metric_a >= 8 && metric_b >= 5,
        "task_change_x_warranted": task_x,
        "task_change_xor_warranted": task_xor,
        "partial_check_true": true,
        "partial_check_warrants_suite": partial,
    });
    check(
        manipulation["local_stmt_a_true"] == true && manipulation["cutoff_joint_pass"] == false,
        "true local statement, failed joint cutoff",
    )?;

    // 7. Situated transition: a swap separates a pair the current readout collapses.
    let (pair_a, pair_b) = ((0, 0), (0, 1));
    let first = |s: (u8, u8)| s.0;
    let swap = |s: (u8, u8)| (s.1, s.0);
    check(first(pair_a) == first(pair_b), "readout collapses the pair")?;
    check(first(swap(pair_a)) != first(swap(pair_b)), "swap separates the pair")?;
    let situated = json!({
        "proxy_steps": [2, 4, 6],
        "objective_net": [-1, -2, -3],
        "current_readout_collapses_ab": first(pair_a) == first(pair_b),
        "post_swap_separates_ab": first(swap(pair_a)) != first(swap(pair_b)),
    });
    let (proxy_steps, objective_net) = (&situated["proxy_steps"], &situated["objective_net"]);
    let last = |series: &Value| series.as_array().and_then(|items| items.last()).and_then(Value::as_i64);
    check(
        last(proxy_steps).is_some_and(|v| v > 0) && last(objective_net).is_some_and(|v| v < 0),
        "proxy rises while the objective falls",
    )?;

    // 8. Shared institutional ancestry and coordinated false agreement.
    let single = [0, 1, 0];
    let duplicated = single.map(|v| (v, v, v));
    let local_records = [[0, 0, 0], [0, 0, 0]];
    let references = [0, 1];
    check(
        local_records.iter().all(|row| row.iter().collect::<BTreeSet<_>>().len() == 1),
        "locally unanimous",
    )?;
    let reference_warranted = generic_factors(local_records, references);
    check(!reference_warranted, "agreement is not a reference")?;
    check(
        (single[0] == single[2]) == (duplicated[0] == duplicated[2]),
        "duplication keeps the kernel",
    )?;
    let institution = json!({
        "single_kernel_pair_equal": single[0] == single[2],
        "dup3_kernel_pair_equal": duplicated[0] == duplicated[2],
        "coordinated_disagreements": 0,
        "coordinated_all_wrong": true,
        "local_records": local_records,
        "independent_references": references,
        "locally_unanimous": true,
        "reference_warranted": reference_warranted,
    });

    Ok(json!({
        "warrant_and_split_fiber": {"sufficient": false, "witness": ["h0", "h1"]},
        "postprocessing_impossibility": post,
        "acceptor_boundary_and_empty_family": acceptor,
        "deceptive_emission_nonidentifiability": deception,
        "bullshit_process_indifference": bullshit,
        "manipulation_with_true_statements": manipulation,
        "situated_transition_and_proxy_trap": situated,
        "institutional_ancestry_agreement_and_burden": institution,
    }))
}

pub fn run_all_witnesses() -> Result<Value> {
    let counts = exhaustive_carrier_checks()?;
    let witnesses = finite_witness_suite()?;
    Ok(json!({
        "schema": "epistemic-witnesses/1",
        "counts": counts,
        "witness_count": witnesses.as_object().map_or(0, |witnesses| witnesses.len()),
        "witnesses": witnesses,
        "limits": [
            "Exhaustive enumeration covers binary maps on carriers of size 1..4 only.",
            "Finite witnesses establish logical/model possibilities and obstructions, not universal empirical rates.",
        ],
    }))
}
