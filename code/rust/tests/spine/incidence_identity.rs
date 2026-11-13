//! Independent finite checks for IncidenceIdentity.lean.
//! Run with cargo test --offline --test incidence_identity.

type Link = (usize, usize);

/// Restricted growth strings represent equality partitions without duplicate
/// choices of occupant names. The first new block always gets the next name.
fn partitions(pole_count: usize) -> Vec<Vec<usize>> {
    fn extend(
        pole_count: usize,
        block_count: usize,
        prefix: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        if prefix.len() == pole_count {
            out.push(prefix.clone());
            return;
        }
        for block in 0..=block_count {
            prefix.push(block);
            extend(pole_count, block_count.max(block + 1), prefix, out);
            prefix.pop();
        }
    }

    let mut out = Vec::new();
    extend(pole_count, 0, &mut Vec::new(), &mut out);
    out
}

fn locally_distinct(partition: &[usize]) -> bool {
    partition.chunks_exact(2).all(|poles| poles[0] != poles[1])
}

fn respects(partition: &[usize], links: &[Link]) -> bool {
    links.iter().all(|&(p, q)| partition[p] == partition[q])
}

fn cross_incidence_links(pole_count: usize) -> Vec<Link> {
    let mut links = Vec::new();
    for p in 0..pole_count {
        for q in p + 1..pole_count {
            if p / 2 != q / 2 {
                links.push((p, q));
            }
        }
    }
    links
}

fn generated_identity(pole_count: usize, links: &[Link]) -> Vec<Vec<bool>> {
    let mut connected = vec![vec![false; pole_count]; pole_count];
    for (p, row) in connected.iter_mut().enumerate() {
        row[p] = true;
    }
    for &(p, q) in links {
        connected[p][q] = true;
        connected[q][p] = true;
    }
    for via in 0..pole_count {
        for p in 0..pole_count {
            if connected[p][via] {
                for q in 0..pole_count {
                    connected[p][q] |= connected[via][q];
                }
            }
        }
    }
    connected
}

fn preserves_local_distinction(connected: &[Vec<bool>]) -> bool {
    (0..connected.len())
        .step_by(2)
        .all(|p| !connected[p][p + 1])
}

#[test]
fn two_incidence_census() {
    let all_partitions = partitions(4);
    assert_eq!(all_partitions.len(), 15);
    let cross_links = cross_incidence_links(4);
    let mut realized_masks = Vec::new();
    let mut by_shared_occupants = [0; 3];
    for partition in all_partitions.iter().filter(|p| locally_distinct(p)) {
        let mask = cross_links
            .iter()
            .enumerate()
            .fold(0u8, |mask, (bit, &(p, q))| {
                mask | (u8::from(partition[p] == partition[q]) << bit)
            });
        realized_masks.push(mask);
        by_shared_occupants[mask.count_ones() as usize] += 1;
    }

    let matching_masks: Vec<_> = (0u8..16)
        .filter(|&mask| {
            // The four bits encode the rows of a 2 by 2 Boolean matrix.
            [0b0011, 0b1100, 0b0101, 0b1010]
                .into_iter()
                .all(|row_or_column| (mask & row_or_column).count_ones() <= 1)
        })
        .collect();
    realized_masks.sort_unstable();
    assert_eq!(realized_masks, matching_masks);
    assert_eq!(realized_masks, [0, 1, 2, 4, 6, 8, 9]);
    assert_eq!(by_shared_occupants, [1, 4, 2]);
    println!(
        "Two incidences: {} equality partitions, {} locally distinct completions.",
        all_partitions.len(),
        realized_masks.len()
    );
    println!("Completions with zero, one, and two shared occupants: {by_shared_occupants:?}.");
}

#[test]
fn three_incidence_census() {
    let all_partitions = partitions(6);
    assert_eq!(all_partitions.len(), 203);
    let admissible: Vec<_> = all_partitions
        .iter()
        .filter(|p| locally_distinct(p))
        .collect();
    assert_eq!(admissible.len(), 87);

    let cross_links = cross_incidence_links(6);
    assert_eq!(cross_links.len(), 12);
    let case_count = 1 << cross_links.len();
    let mut consistent = 0;
    let mut forced_checks = 0;
    let mut possible_checks = 0;

    for mask in 0..case_count {
        let links: Vec<_> = cross_links
            .iter()
            .enumerate()
            .filter_map(|(bit, &link)| (mask & (1 << bit) != 0).then_some(link))
            .collect();
        let models: Vec<_> = admissible
            .iter()
            .copied()
            .filter(|partition| respects(partition, &links))
            .collect();
        let closure = generated_identity(6, &links);
        assert_eq!(
            preserves_local_distinction(&closure),
            !models.is_empty(),
            "links {links:?}"
        );
        if !models.is_empty() {
            consistent += 1;
        }

        for &(p, q) in &cross_links {
            if !models.is_empty() {
                assert_eq!(
                    closure[p][q],
                    models.iter().all(|partition| partition[p] == partition[q]),
                    "forced identity for {p} and {q} with {links:?}"
                );
                forced_checks += 1;
            }
            let mut extended = links.clone();
            extended.push((p, q));
            assert_eq!(
                preserves_local_distinction(&generated_identity(6, &extended)),
                models.iter().any(|partition| partition[p] == partition[q]),
                "possible identity for {p} and {q} with {links:?}"
            );
            possible_checks += 1;
        }
    }

    println!(
        "Three incidences: {} equality partitions, {} locally distinct completions.",
        all_partitions.len(),
        admissible.len()
    );
    println!(
        "All {case_count} declared link sets agree with partition enumeration. {consistent} admit completion and {} force collapse.",
        case_count - consistent
    );
    println!(
        "Checked {forced_checks} forced identity and {possible_checks} possible identity queries."
    );
}

#[test]
fn three_link_obstruction() {
    let links = [(0, 2), (2, 4), (4, 1)];
    let admissible: Vec<_> = partitions(6)
        .into_iter()
        .filter(|p| locally_distinct(p))
        .collect();
    for mask in 0..8 {
        let subset: Vec<_> = links
            .iter()
            .enumerate()
            .filter_map(|(bit, &link)| (mask & (1 << bit) != 0).then_some(link))
            .collect();
        let exists = admissible.iter().any(|p| respects(p, &subset));
        assert_eq!(exists, mask != 7, "three-link subset {subset:?}");
    }
    println!(
        "The full three-link example forces collapse. All seven proper subsets admit completion."
    );
}
