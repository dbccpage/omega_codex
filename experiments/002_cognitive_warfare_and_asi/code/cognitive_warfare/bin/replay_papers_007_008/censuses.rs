use super::Result;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, HashMap, HashSet},
    hash::Hash,
};

fn partitions(size: usize) -> Vec<Vec<usize>> {
    fn extend(size: usize, next_label: usize, labels: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if labels.len() == size {
            out.push(labels.clone());
            return;
        }
        for label in 0..=next_label {
            labels.push(label);
            extend(size, next_label.max(label + 1), labels, out);
            labels.pop();
        }
    }

    let mut out = Vec::new();
    extend(size, 0, &mut Vec::with_capacity(size), &mut out);
    out
}

fn permutations(size: usize) -> Vec<Vec<usize>> {
    fn extend(position: usize, labels: &mut [usize], out: &mut Vec<Vec<usize>>) {
        if position == labels.len() {
            out.push(labels.to_vec());
            return;
        }
        for other in position..labels.len() {
            labels.swap(position, other);
            extend(position + 1, labels, out);
            labels.swap(position, other);
        }
    }

    let mut labels: Vec<_> = (0..size).collect();
    let mut out = Vec::new();
    extend(0, &mut labels, &mut out);
    out
}

fn canonical<T: Eq + Hash>(labels: impl IntoIterator<Item = T>) -> Vec<usize> {
    let mut blocks = HashMap::new();
    labels
        .into_iter()
        .map(|label| {
            let next = blocks.len();
            *blocks.entry(label).or_insert(next)
        })
        .collect()
}

fn refines<A: Eq, B: Eq>(left: &[A], right: &[B]) -> bool {
    (0..left.len()).all(|s| (0..s).all(|t| left[s] != left[t] || right[s] == right[t]))
}

fn translation_exists(left: &[usize], right: &[usize]) -> bool {
    let mut table = HashMap::new();
    left.iter()
        .zip(right)
        .all(|(&a, &b)| table.insert(a, b).is_none_or(|prior| prior == b))
}

fn blocks<T: Eq + Hash>(values: &[T]) -> usize {
    values.iter().collect::<HashSet<_>>().len()
}

fn representative(parent: &mut [usize], mut state: usize) -> usize {
    while parent[state] != state {
        parent[state] = parent[parent[state]];
        state = parent[state];
    }
    state
}

fn join_blocks<A: Eq, B: Eq>(left: &[A], right: &[B]) -> usize {
    let mut parent: Vec<_> = (0..left.len()).collect();
    for s in 0..left.len() {
        for t in 0..s {
            if left[s] == left[t] || right[s] == right[t] {
                let a = representative(&mut parent, s);
                let b = representative(&mut parent, t);
                parent[a] = b;
            }
        }
    }
    (0..left.len())
        .map(|state| representative(&mut parent, state))
        .collect::<HashSet<_>>()
        .len()
}

fn relabel(labels: &[usize], permutation: &[usize]) -> Vec<usize> {
    canonical(permutation.iter().map(|&state| labels[state]))
}

fn extra_bits(left: &[usize], right: &[usize]) -> Result<usize> {
    let size = left.len();
    for bits in 0..=size {
        let mask = (1 << bits) - 1;
        // One packed digit per state enumerates all simultaneous binary observations.
        for packed in 0..1usize << (size * bits) {
            let observed: Vec<_> = left
                .iter()
                .enumerate()
                .map(|(state, &label)| (label, (packed >> (state * bits)) & mask))
                .collect();
            if refines(&observed, right) {
                return Ok(bits);
            }
        }
    }
    Err("no finite binary refinement found".into())
}

pub(super) fn observation_factors() -> Result<Value> {
    let mut report = json!({});
    for size in [2, 3, 4] {
        let partitions = partitions(size);
        let permutations = permutations(size);
        let mut nonconstant_pairs = 0;
        let mut no_common = 0;
        let mut example_no_common = None;
        let mut mutual_loss = 0;
        let mut joint_injective = 0;
        let mut example_joint_injective = None;
        let mut histogram = BTreeMap::<usize, usize>::new();

        for left in &partitions {
            for right in &partitions {
                let factors = refines(left, right);
                if factors != translation_exists(left, right) {
                    return Err(
                        format!("factorization criterion failed for {left:?}, {right:?}").into(),
                    );
                }
                if permutations
                    .iter()
                    .any(|perm| factors != refines(&relabel(left, perm), &relabel(right, perm)))
                {
                    return Err(
                        format!("relabeling criterion failed for {left:?}, {right:?}").into(),
                    );
                }
                let total_join = join_blocks(left, right) == 1;
                let common = partitions.iter().any(|candidate| {
                    blocks(candidate) > 1 && refines(left, candidate) && refines(right, candidate)
                });
                if common == total_join {
                    return Err(format!("join criterion failed for {left:?}, {right:?}").into());
                }
                if blocks(left) == 1 || blocks(right) == 1 {
                    continue;
                }
                nonconstant_pairs += 1;
                if total_join {
                    no_common += 1;
                    example_no_common.get_or_insert((left, right));
                }
                if !factors && !refines(right, left) {
                    mutual_loss += 1;
                    if left.iter().zip(right).collect::<HashSet<_>>().len() == size {
                        joint_injective += 1;
                        example_joint_injective.get_or_insert((left, right));
                    }
                }
                *histogram.entry(extra_bits(left, right)?).or_default() += 1;
            }
        }
        report[size.to_string()] = json!({
            "partitions": partitions.len(),
            "nonconstant_pairs": nonconstant_pairs,
            "pairs_with_no_nonconstant_common_invariant": no_common,
            "example_no_common": example_no_common,
            "mutual_information_loss_pairs": mutual_loss,
            "mutual_loss_but_joint_injective": joint_injective,
            "example_mutual_loss_joint_injective": example_joint_injective,
            "min_extra_bits_histogram": histogram,
        });
    }
    let mirror: BTreeMap<_, _> = [2, 3]
        .into_iter()
        .map(|size| {
            let referents = partitions(size).len();
            // The table is defined on presentations, independently of their referents.
            (
                size.to_string(),
                json!({
                    "referent_assignments": referents,
                    "compatible_with_xor_presentation_table": referents,
                }),
            )
        })
        .collect();
    report["join_characterization_check"] = json!(
        "nonconstant common invariant exists <=> join of kernels not total: OK for |S| = 2,3,4"
    );
    report["mirror_underdetermination"] = json!({
        "note": "every referent partition is compatible with the presentation-level table",
        "by_carrier_size": mirror,
    });
    Ok(report)
}

const EDGES: [(usize, usize); 3] = [(0, 1), (0, 2), (1, 2)];

fn relabel_graph(graph: u8, permutation: &[usize]) -> u8 {
    let mut relabeled = 0;
    for (bit, (a, b)) in EDGES.into_iter().enumerate() {
        if graph & (1 << bit) != 0 {
            let (a, b) = (permutation[a], permutation[b]);
            let edge = (a.min(b), a.max(b));
            let position = EDGES
                .iter()
                .position(|&candidate| candidate == edge)
                .expect("relabeled edge is in the admitted graph");
            relabeled |= 1 << position;
        }
    }
    relabeled
}

pub(super) fn architectures() -> Value {
    let world: Vec<u8> = (0..1 << EDGES.len()).collect();
    let vertex_permutations = permutations(3);
    let observers: [(&str, Vec<u32>); 5] = [
        // All worlds have the same vertex count.
        (
            "A_count_objects_and_edges",
            world.iter().map(|graph| graph.count_ones()).collect(),
        ),
        (
            "B_relations_only",
            world
                .iter()
                .map(|&graph| {
                    vertex_permutations
                        .iter()
                        .map(|perm| u32::from(relabel_graph(graph, perm)))
                        .min()
                        .expect("vertex permutations include the identity")
                })
                .collect(),
        ),
        (
            "D_equivalence_class_only",
            world
                .iter()
                .map(|graph| u32::from(graph.count_ones() >= 2))
                .collect(),
        ),
        (
            "E_labelled_edge_witness",
            world.iter().map(|&graph| u32::from(graph & 1)).collect(),
        ),
        (
            "A2_edge_parity",
            world.iter().map(|graph| graph.count_ones() % 2).collect(),
        ),
    ];
    let block_counts: BTreeMap<_, _> = observers
        .iter()
        .map(|(name, values)| (*name, blocks(values)))
        .collect();
    let mut factors = BTreeMap::new();
    let mut common = BTreeMap::new();
    for (left_name, left) in &observers {
        for (right_name, right) in &observers {
            if left_name != right_name {
                factors.insert(format!("{right_name} <= {left_name}"), refines(left, right));
                common.insert(
                    format!("{left_name} & {right_name}"),
                    join_blocks(left, right),
                );
            }
        }
    }
    let mut change = Vec::new();
    let mut signed = Vec::new();
    let mut parity = Vec::new();
    for &before in &world {
        for &after in &world {
            if before != after {
                let delta = (after.count_ones() as i32) - (before.count_ones() as i32);
                change.push((before ^ after).count_ones());
                signed.push(delta);
                parity.push(delta.rem_euclid(2));
            }
        }
    }
    json!({
        "world_size": world.len(),
        "blocks": block_counts,
        "factors_through": factors,
        "common_invariant_blocks": common,
        "C_change_observer_blocks_on_changes": blocks(&change),
        "C_recovers_signed_edge_change": refines(&change, &signed),
        "C_recovers_unsigned_edge_change_parity": refines(&change, &parity),
    })
}
