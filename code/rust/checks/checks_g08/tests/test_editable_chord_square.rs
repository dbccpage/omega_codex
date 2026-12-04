//! Exact finite check for authorized edge edits on the binary DER-133 chord square.

use checks_g08::chord_square::{all_assignments, face_sums, has_section_search, ARROWS, W};

const VERTICES: usize = 4;
const ALL_EDGES: u8 = (1 << ARROWS.len()) - 1;
const FACE_1: usize = 1;
const FACE_2: usize = 2;
const CHORD: u8 = 1 << 4;
const FACE_1_OUTER: u8 = 0b00011;
const FACE_2_OUTER: u8 = 0b01100;

fn defect(assignment: &W) -> usize {
    let (first, second) = face_sums(assignment, 2);
    first | (second << 1)
}

fn apply_edits(assignment: &W, edits: u8) -> W {
    std::array::from_fn(|edge| assignment[edge] ^ usize::from((edits >> edge) & 1))
}

fn edge_defects() -> [usize; ARROWS.len()] {
    std::array::from_fn(|edge| defect(&apply_edits(&[0; ARROWS.len()], 1 << edge)))
}

fn parity_repair(
    target: usize,
    editable: u8,
    columns: &[usize; ARROWS.len()],
    comparisons: &mut usize,
) -> Option<u8> {
    *comparisons += 1;
    if target == 0 {
        return Some(0);
    }
    let allowed: Vec<_> = (0..ARROWS.len())
        .filter(|&edge| editable & (1 << edge) != 0)
        .collect();
    for &edge in &allowed {
        *comparisons += 1;
        if columns[edge] == target {
            return Some(1 << edge);
        }
    }
    // Over F₂², a shortest representation uses at most two independent columns.
    for (index, &first) in allowed.iter().enumerate() {
        for &second in &allowed[index + 1..] {
            *comparisons += 1;
            if columns[first] ^ columns[second] == target {
                return Some((1 << first) | (1 << second));
            }
        }
    }
    None
}

fn local_repairs_exist(target: usize, editable: u8, columns: &[usize; ARROWS.len()]) -> bool {
    [FACE_1, FACE_2].into_iter().all(|face| {
        target & face == 0
            || columns
                .iter()
                .enumerate()
                .any(|(edge, column)| editable & (1 << edge) != 0 && column & face != 0)
    })
}

fn changed_edges(assignment: &W, labels: &[usize; VERTICES]) -> u8 {
    ARROWS
        .iter()
        .enumerate()
        .filter(|&(edge, &(tail, head))| labels[tail] ^ labels[head] != assignment[edge])
        .fold(0, |mask, (edge, _)| mask | (1 << edge))
}

fn exhaustive_minimum(assignment: &W, editable: u8) -> Option<u32> {
    edit_masks(direct_repairs(assignment, editable))
        .map(u8::count_ones)
        .min()
}

// Bit n in an edit set records the five-bit edge mask n.
fn edit_masks(set: u64) -> impl Iterator<Item = u8> {
    (0..=ALL_EDGES).filter(move |&mask| set & (1u64 << mask) != 0)
}

fn minimum_edits(set: u64) -> (Option<u32>, u64) {
    let cost = edit_masks(set).map(u8::count_ones).min();
    let minima = edit_masks(set)
        .filter(|mask| Some(mask.count_ones()) == cost)
        .fold(0, |set, mask| set | (1u64 << mask));
    (cost, minima)
}

fn direct_repairs(assignment: &W, editable: u8) -> u64 {
    // A global flip preserves every edge difference, so fix the label at v0 to zero.
    (0..(1 << VERTICES))
        .step_by(2)
        .map(|bits| std::array::from_fn(|vertex| (bits >> vertex) & 1))
        .map(|labels| changed_edges(assignment, &labels))
        .filter(|&edits| edits & !editable == 0)
        .fold(0, |set, mask| set | (1u64 << mask))
}

fn parity_repairs(target: usize, editable: u8, columns: &[usize; ARROWS.len()]) -> u64 {
    (0..=ALL_EDGES)
        .filter(|&mask| mask & !editable == 0)
        .filter(|&mask| {
            let effect = columns
                .iter()
                .enumerate()
                .filter(|&(edge, _)| mask & (1 << edge) != 0)
                .fold(0, |sum, (_, column)| sum ^ column);
            effect == target
        })
        .fold(0, |set, mask| set | (1u64 << mask))
}

fn hidden_chord_completions(visible: u8) -> [W; 2] {
    let empty = [0; ARROWS.len()];
    [
        apply_edits(&empty, visible),
        apply_edits(&empty, visible | CHORD),
    ]
}

#[derive(Default)]
struct DirectWork {
    locked_edge_visits: usize,
    labelings_scored: usize,
}

fn propagation_minimum(assignment: &W, editable: u8, work: &mut DirectWork) -> Option<u32> {
    // Each entry holds a component number and a label relative to its root.
    let mut relative = [None; VERTICES];
    let mut components = 0;
    for root in 0..VERTICES {
        if relative[root].is_some() {
            continue;
        }
        relative[root] = Some((components, 0));
        let mut pending = vec![(root, 0)];
        while let Some((vertex, label)) = pending.pop() {
            for (edge, &(tail, head)) in ARROWS.iter().enumerate() {
                if editable & (1 << edge) != 0 || (tail != vertex && head != vertex) {
                    continue;
                }
                work.locked_edge_visits += 1;
                let next = if tail == vertex { head } else { tail };
                let required = label ^ assignment[edge];
                if let Some(seen) = relative[next] {
                    if seen != (components, required) {
                        return None;
                    }
                } else {
                    relative[next] = Some((components, required));
                    pending.push((next, required));
                }
            }
        }
        components += 1;
    }

    let relative = relative.map(|entry| entry.expect("every vertex has a component"));
    // Each consistent component has one free root bit. Fix the component of v0.
    (0..(1 << components))
        .step_by(2)
        .map(|root_bits| {
            work.labelings_scored += 1;
            let labels = relative.map(|(component, base)| base ^ ((root_bits >> component) & 1));
            let edits = changed_edges(assignment, &labels);
            assert_eq!(edits & !editable, 0);
            edits.count_ones()
        })
        .min()
}

#[test]
fn all_assignments_and_authorities() {
    let columns = edge_defects();
    assert_eq!(columns, [FACE_1, FACE_1, FACE_2, FACE_2, FACE_1 | FACE_2]);
    let mut histogram = [0; 4];
    let mut local_only = 0;
    let mut comparisons = 0;
    let mut direct_work = DirectWork::default();
    let mut witness_labelings_tried = 0;
    for assignment in all_assignments(2) {
        let target = defect(&assignment);
        for editable in 0..=ALL_EDGES {
            let repair = parity_repair(target, editable, &columns, &mut comparisons);
            let parity_cost = repair.map(u8::count_ones);
            let exhaustive_cost = exhaustive_minimum(&assignment, editable);
            let propagation_cost = propagation_minimum(&assignment, editable, &mut direct_work);
            let case = || format!("assignment={assignment:?}, editable={editable:05b}");
            assert_eq!(parity_cost, exhaustive_cost, "{}", case());
            assert_eq!(propagation_cost, exhaustive_cost, "{}", case());
            match repair {
                Some(edits) => {
                    assert_eq!(edits & !editable, 0, "{}", case());
                    let repaired = apply_edits(&assignment, edits);
                    assert!(has_section_search(
                        &repaired,
                        2,
                        &mut witness_labelings_tried
                    ));
                    histogram[edits.count_ones() as usize] += 1;
                }
                None => {
                    histogram[3] += 1;
                    let local = local_repairs_exist(target, editable, &columns);
                    // Free the edges outside each face to test its locked constraints alone.
                    let local_search = [FACE_1_OUTER, FACE_2_OUTER].into_iter().all(|outside| {
                        exhaustive_minimum(&assignment, editable | outside).is_some()
                    });
                    assert_eq!(local, local_search, "{}", case());
                    assert_eq!(
                        local,
                        editable == CHORD && (target == FACE_1 || target == FACE_2),
                        "{}",
                        case()
                    );
                    local_only += usize::from(local);
                }
            }
        }
    }

    assert_eq!(histogram, [256, 512, 120, 136]);
    assert_eq!(local_only, 16);
    assert_eq!(direct_work.labelings_scored, 1944);
    println!("1,024 assignment–mask pairs. Minimum-cost counts (0, 1, 2, infeasible): {histogram:?}. Local-only: {local_only}.");
    println!("Parity candidate comparisons: {comparisons}. Locked-edge visits: {}. Propagated labelings scored: {}. Exhaustive labelings scored: 8192.", direct_work.locked_edge_visits, direct_work.labelings_scored);
    println!("Independent witness verification labelings tried: {witness_labelings_tried}.");
}

#[test]
#[ignore = "requires the scoped Lean build and lake on PATH"]
fn lean_classifier_matches_direct_baseline() {
    let text = run_lean_census("fm/lean/ProofChecks/EditableChordSquareCensus.lean");
    let mut rows = text.lines();
    for assignment_bits in 0..=ALL_EDGES {
        let assignment = apply_edits(&[0; ARROWS.len()], assignment_bits);
        for editable in 0..=ALL_EDGES {
            let cost = exhaustive_minimum(&assignment, editable)
                .map_or_else(|| "infeasible".to_owned(), |n| n.to_string());
            let expected = format!("{assignment_bits} {editable} {cost}");
            assert_eq!(rows.next(), Some(expected.as_str()));
        }
    }
    assert_eq!(rows.next(), None, "unexpected extra Lean census output");
}

fn run_lean_census(script: &str) -> String {
    let output = std::process::Command::new("lake")
        .current_dir(codex_check_common::repo_root())
        .args(["env", "lean", "--run", script])
        .output()
        .unwrap_or_else(|error| panic!("run Lean census {script}: {error}"));
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("UTF-8 from Lean")
}

#[test]
#[ignore = "requires the scoped Lean build and lake on PATH"]
fn lean_hidden_chord_minima_match_direct_baseline() {
    let text = run_lean_census("fm/lean/ProofChecks/HiddenChordSquareCensus.lean");
    let mut rows = text.lines();
    for visible in 0..CHORD {
        for editable in 0..=ALL_EDGES {
            for (chord, assignment) in hidden_chord_completions(visible).into_iter().enumerate() {
                let (_, minima) = minimum_edits(direct_repairs(&assignment, editable));
                let expected = format!("{visible} {editable} {chord} {minima}");
                assert_eq!(rows.next(), Some(expected.as_str()));
            }
        }
    }
    assert_eq!(rows.next(), None, "unexpected extra Lean census output");
}

#[test]
fn hidden_chord_census() {
    let columns = edge_defects();
    let mut feasible_counts = [0; 3];
    let mut equal_finite_cost = 0;
    let mut reports_supporting_optimal_choice = [0; 5];
    for visible in 0..CHORD {
        let assignments = hidden_chord_completions(visible);
        for editable in 0..=ALL_EDGES {
            let case = || format!("visible={visible:04b}, editable={editable:05b}");
            let repairs = assignments.map(|assignment| {
                let direct = direct_repairs(&assignment, editable);
                let parity = parity_repairs(defect(&assignment), editable, &columns);
                assert_eq!(direct, parity, "{}", case());
                direct
            });
            assert_eq!(repairs[0] & repairs[1], 0, "{}", case());
            let feasible = repairs.iter().filter(|&&set| set != 0).count();
            feasible_counts[feasible] += 1;
            if feasible != 2 {
                continue;
            }
            let [(cost_0, minima_0), (cost_1, minima_1)] = repairs.map(minimum_edits);
            assert_ne!(minima_0, 0);
            assert_ne!(minima_1, 0);
            if cost_0 == cost_1 {
                assert_eq!(cost_0, Some(1), "{}", case());
                equal_finite_cost += 1;
            }

            // Reports in order: constant, chord, first face, second face, outer cycle.
            let reports = assignments.map(|assignment| {
                let (first, second) = face_sums(&assignment, 2);
                [0, assignment[4], first, second, first ^ second]
            });
            for (index, (left, right)) in reports[0].into_iter().zip(reports[1]).enumerate() {
                let separates = left != right;
                let has_optimal_choice = separates || minima_0 & minima_1 != 0;
                assert_eq!(has_optimal_choice, separates, "{}", case());
                reports_supporting_optimal_choice[index] += usize::from(has_optimal_choice);
            }
        }
    }
    assert_eq!(feasible_counts, [16, 104, 392]);
    assert_eq!(equal_finite_cost, 144);
    assert_eq!(reports_supporting_optimal_choice, [0, 392, 392, 392, 0]);
    println!("512 hidden-chord pairs. Feasibility counts (neither, exactly one, both): {feasible_counts:?}. Equal finite cost 1: {equal_finite_cost}.");
    println!("Both-feasible pairs with an optimal policy by report (constant, chord, face 1, face 2, outer): {reports_supporting_optimal_choice:?}.");
}

#[test]
fn equal_cost_hidden_completions_can_require_different_edits() {
    let [chord_0, chord_1] = hidden_chord_completions(1);
    let face_1_outer = 1 << 0;
    let face_2_outer = 1 << 2;
    let editable = face_1_outer | face_2_outer;
    assert_eq!(defect(&chord_0), FACE_1);
    assert_eq!(defect(&chord_1), FACE_2);
    assert_eq!(
        minimum_edits(direct_repairs(&chord_0, editable)),
        (Some(1), 1 << face_1_outer)
    );
    assert_eq!(
        minimum_edits(direct_repairs(&chord_1, editable)),
        (Some(1), 1 << face_2_outer)
    );

    let all_outer_editable = FACE_1_OUTER | FACE_2_OUTER;
    let min_0 = (1 << (1 << 0)) | (1 << (1 << 1));
    let min_1 = (1 << (1 << 2)) | (1 << (1 << 3));
    assert_eq!(
        minimum_edits(direct_repairs(&chord_0, all_outer_editable)),
        (Some(1), min_0)
    );
    assert_eq!(
        minimum_edits(direct_repairs(&chord_1, all_outer_editable)),
        (Some(1), min_1)
    );
}

#[derive(Clone, Copy)]
struct PricedRead {
    answers: [usize; 2],
    price: u32,
}

#[derive(Debug, PartialEq, Eq)]
struct PolicyOptimum {
    worst_case_price: u32,
    first_reads: u8,
}

const BOTH_COMPLETIONS: u8 = 0b11;
const ALL_PRICED_READS: u8 = 0b111;

fn common_minimum_edits(minima: [u64; 2], belief: u8) -> u64 {
    minima
        .into_iter()
        .enumerate()
        .filter(|&(completion, _)| belief & (1 << completion) != 0)
        .fold(u64::MAX, |shared, (_, edits)| shared & edits)
}

fn read_branches(read: PricedRead, belief: u8) -> [u8; 2] {
    let mut branches = [0; 2];
    for (completion, answer) in read.answers.into_iter().enumerate() {
        branches[answer] |= belief & (1 << completion);
    }
    branches
}

fn adaptive_policy_search(
    minima: [u64; 2],
    reads: &[PricedRead],
    belief: u8,
    remaining: u8,
) -> Option<PolicyOptimum> {
    // An empty branch is unreachable and costs zero. A nonempty branch may stop iff its
    // completions share a minimum edit. Further positively priced reads cannot improve it.
    if common_minimum_edits(minima, belief) != 0 {
        return Some(PolicyOptimum {
            worst_case_price: 0,
            first_reads: 0,
        });
    }
    let mut best: Option<PolicyOptimum> = None;
    for (index, &read) in reads.iter().enumerate() {
        let chosen = 1 << index;
        if remaining & chosen == 0 {
            continue;
        }
        // A repeated deterministic read has a known answer along the current path. Deleting
        // it preserves the leaf and strictly reduces cost along each path that reached it.
        let [low, high] = read_branches(read, belief)
            .map(|branch| adaptive_policy_search(minima, reads, branch, remaining & !chosen));
        if let (Some(low), Some(high)) = (low, high) {
            let cost = read.price + low.worst_case_price.max(high.worst_case_price);
            match &mut best {
                Some(optimum) if optimum.worst_case_price == cost => optimum.first_reads |= chosen,
                Some(optimum) if optimum.worst_case_price < cost => (),
                _ => {
                    best = Some(PolicyOptimum {
                        worst_case_price: cost,
                        first_reads: chosen,
                    });
                }
            }
        }
    }
    best
}

fn priced_reads(assignments: [W; 2], prices: [u32; 3]) -> [PricedRead; 3] {
    let answers = assignments.map(|assignment| {
        let (first, second) = face_sums(&assignment, 2);
        [assignment[4], first, second]
    });
    std::array::from_fn(|read| PricedRead {
        answers: answers.map(|completion| completion[read]),
        price: prices[read],
    })
}

fn positive_price_triples() -> impl Iterator<Item = [u32; 3]> {
    (1..=3).flat_map(|chord| {
        (1..=3).flat_map(move |first| (1..=3).map(move |second| [chord, first, second]))
    })
}

#[test]
fn priced_hidden_chord_adaptive_policy_census() {
    let mut applicable = 0;
    let mut infeasible = 0;
    let mut by_price = [0; 3];
    let mut by_number_of_cheapest_reads = [0; 3];
    let mut outcome_edit_costs = [0; 3];
    for visible in 0..CHORD {
        let assignments = hidden_chord_completions(visible);
        for editable in 0..=ALL_EDGES {
            let outcomes =
                assignments.map(|assignment| minimum_edits(direct_repairs(&assignment, editable)));
            let minima = outcomes.map(|(_, edits)| edits);
            if minima.contains(&0) {
                infeasible += 1;
                let reads = priced_reads(assignments, [1, 1, 1]);
                assert_eq!(
                    adaptive_policy_search(minima, &reads, BOTH_COMPLETIONS, ALL_PRICED_READS),
                    None
                );
                continue;
            }
            for (cost, _) in outcomes {
                outcome_edit_costs[cost.expect("feasible completion") as usize] += 1;
            }
            assert_eq!(common_minimum_edits(minima, BOTH_COMPLETIONS), 0);
            for prices in positive_price_triples() {
                applicable += 1;
                let reads = priced_reads(assignments, prices);
                let optimum =
                    adaptive_policy_search(minima, &reads, BOTH_COMPLETIONS, ALL_PRICED_READS)
                        .expect("both completions admit a minimum edit and can be distinguished");
                let cheapest = *prices.iter().min().unwrap();
                let cheapest_reads = prices
                    .iter()
                    .enumerate()
                    .filter(|&(_, &price)| price == cheapest)
                    .fold(0, |mask, (read, _)| mask | (1 << read));
                assert_eq!(
                    optimum,
                    PolicyOptimum {
                        worst_case_price: cheapest,
                        first_reads: cheapest_reads
                    },
                    "visible={visible:04b}, editable={editable:05b}, prices={prices:?}"
                );
                for (index, &read) in reads.iter().enumerate() {
                    if optimum.first_reads & (1 << index) != 0 {
                        let branches = read_branches(read, BOTH_COMPLETIONS);
                        assert!(branches.iter().all(|branch| branch.count_ones() == 1));
                        for branch in branches {
                            let completion = branch.trailing_zeros() as usize;
                            assert_eq!(
                                common_minimum_edits(minima, branch),
                                outcomes[completion].1
                            );
                            assert_eq!(
                                adaptive_policy_search(
                                    minima,
                                    &reads,
                                    branch,
                                    ALL_PRICED_READS & !(1 << index)
                                ),
                                Some(PolicyOptimum {
                                    worst_case_price: 0,
                                    first_reads: 0,
                                })
                            );
                        }
                    }
                }
                by_price[cheapest as usize - 1] += 1;
                by_number_of_cheapest_reads[optimum.first_reads.count_ones() as usize - 1] += 1;
            }
        }
    }
    assert_eq!(applicable, 10_584);
    assert_eq!(infeasible, 120);
    assert_eq!(by_price, [7448, 2744, 392]);
    assert_eq!(by_number_of_cheapest_reads, [5880, 3528, 1176]);
    println!("10,584 applicable priced pairs; 120 pairs outside the policy domain. Optimum price counts (1, 2, 3): {by_price:?}. Cheapest-read tie counts (1, 2, 3 reads): {by_number_of_cheapest_reads:?}.");
    println!(
        "Outcome edit-cost counts (0, 1, 2) among both-feasible pairs: {outcome_edit_costs:?}."
    );
}

#[test]
fn priced_policy_ignores_cheaper_nonseparating_read() {
    let assignments = hidden_chord_completions(1);
    let editable = 0b00101;
    let minima =
        assignments.map(|assignment| minimum_edits(direct_repairs(&assignment, editable)).1);
    let [chord, first, second] = priced_reads(assignments, [3, 2, 2]);
    // Add a constant-answer read as a negative control for the policy search.
    let reads = [
        chord,
        first,
        second,
        PricedRead {
            answers: [0, 0],
            price: 1,
        },
    ];
    assert_eq!(
        adaptive_policy_search(minima, &reads, BOTH_COMPLETIONS, 0b1111),
        Some(PolicyOptimum {
            worst_case_price: 2,
            first_reads: 0b0110,
        })
    );
    assert_eq!(
        adaptive_policy_search(minima, &reads, BOTH_COMPLETIONS, 0b1000),
        None
    );
}

#[test]
#[ignore = "requires the scoped Lean build and lake on PATH"]
fn lean_priced_hidden_chord_matches_adaptive_search() {
    let text = run_lean_census("fm/lean/ProofChecks/PricedHiddenChordSquareCensus.lean");
    let mut rows = text.lines();
    let assignments = hidden_chord_completions(1);
    let minima =
        assignments.map(|assignment| minimum_edits(direct_repairs(&assignment, 0b00101)).1);
    for prices @ [chord, first, second] in positive_price_triples() {
        let reads = priced_reads(assignments, prices);
        let optimum =
            adaptive_policy_search(minima, &reads, BOTH_COMPLETIONS, ALL_PRICED_READS).unwrap();
        let expected = format!("{chord} {first} {second} {}", optimum.worst_case_price);
        assert_eq!(rows.next(), Some(expected.as_str()));
    }
    assert_eq!(rows.next(), None, "unexpected extra Lean census output");
}

#[test]
fn separate_face_repairs_can_conflict() {
    let assignment = [1, 0, 0, 0, 0];
    let target = defect(&assignment);
    assert_eq!(target, FACE_1);
    assert!(local_repairs_exist(target, CHORD, &edge_defects()));
    assert_eq!(defect(&apply_edits(&assignment, CHORD)), FACE_2);
    assert_eq!(exhaustive_minimum(&assignment, CHORD), None);
}

#[test]
fn a_minimum_repair_can_require_breaking_an_initially_flat_face() {
    let assignment = [1, 0, 0, 0, 0];
    let face_2_outer_edge = 1 << 2;
    let editable = CHORD | face_2_outer_edge;
    assert_eq!(defect(&assignment), FACE_1);
    assert_eq!(defect(&apply_edits(&assignment, CHORD)), FACE_2);
    assert_eq!(
        defect(&apply_edits(&assignment, face_2_outer_edge)),
        FACE_1 | FACE_2
    );
    assert_eq!(defect(&apply_edits(&assignment, editable)), 0);
    assert_eq!(exhaustive_minimum(&assignment, editable), Some(2));
}
