use inquiry_boundary::archived_born_support::{ARCHIVED_ENDPOINTS, ARCHIVED_VECTORS as VECTORS};
use inquiry_boundary::one_click_gluing::{
    choose_from_matching, minimum_supported_one_click_defect, one_click_defect, OneClickError,
};
use std::collections::HashSet;

// Ray order is first appearance in the later archived table, §1.4.
const LATER_BASES: [[usize; 4]; 9] = [
    [0, 1, 2, 3],
    [4, 1, 5, 6],
    [4, 0, 7, 8],
    [2, 9, 10, 11],
    [3, 9, 12, 13],
    [5, 14, 11, 15],
    [6, 14, 12, 16],
    [7, 17, 10, 15],
    [8, 17, 13, 16],
];
// Earlier archived table, §2.2, with the same ray indices.
const EARLIER_BASES: [[usize; 4]; 9] = [
    [1, 0, 2, 3],
    [1, 4, 5, 6],
    [11, 10, 2, 9],
    [11, 15, 5, 14],
    [0, 4, 7, 8],
    [10, 15, 7, 17],
    [3, 9, 12, 13],
    [6, 14, 12, 16],
    [8, 17, 13, 16],
];
const EARLIER_TO_LATER: [usize; 9] = [0, 1, 3, 5, 2, 7, 4, 6, 8];

#[test]
fn maximum_matching_replays_the_archived_full_and_restricted_supports() {
    let rays = incidence(&LATER_BASES);
    assert_eq!(rays, ARCHIVED_ENDPOINTS);
    let full = minimum_supported_one_click_defect(9, &rays, &[(true, true); 18]).unwrap();
    assert_eq!(full.defect.mutual_rays.len(), 4);
    assert_eq!(full.defect.mismatched_rays.len(), 1);
    let restricted = std::array::from_fn::<_, 18, _>(|id| (id < 9, id < 9));
    let reduced = minimum_supported_one_click_defect(9, &rays, &restricted).unwrap();
    assert!(reduced.choices.iter().all(|&ray| ray < 9));
    assert_eq!(reduced.defect.mutual_rays.len(), 3);
    assert_eq!(reduced.defect.mismatched_rays.len(), 3);
}

#[test]
fn exact_matching_checks_every_endpoint_support_on_four_contexts() {
    let rays = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let mut feasible_count = 0;
    for mask in 0..(1 << (2 * rays.len())) {
        let permits: [(bool, bool); 6] =
            std::array::from_fn(|i| (mask & (1 << (2 * i)) != 0, mask & (1 << (2 * i + 1)) != 0));
        let mut choices: [Vec<usize>; 4] = Default::default();
        for (i, (&(a, b), &(left, right))) in rays.iter().zip(&permits).enumerate() {
            if left {
                choices[a].push(i);
            }
            if right {
                choices[b].push(i);
            }
        }
        let exact = minimum_supported_one_click_defect(4, &rays, &permits);
        if let Some(context) = choices.iter().position(Vec::is_empty) {
            assert_eq!(exact, Err(OneClickError::IsolatedContext { context }));
            continue;
        }
        feasible_count += 1;
        let mut brute = usize::MAX;
        for &r0 in &choices[0] {
            for &r1 in &choices[1] {
                for &r2 in &choices[2] {
                    for &r3 in &choices[3] {
                        let assignment = [r0, r1, r2, r3];
                        let count = rays
                            .iter()
                            .enumerate()
                            .filter(|&(i, &(a, b))| (assignment[a] == i) ^ (assignment[b] == i))
                            .count();
                        brute = brute.min(count);
                    }
                }
            }
        }
        let exact = exact.unwrap();
        assert!(exact
            .choices
            .iter()
            .enumerate()
            .all(|(context, ray)| choices[context].contains(ray)));
        assert_eq!(exact.defect.mismatched_rays.len(), brute);
        assert_eq!(2 * exact.defect.mutual_rays.len() + brute, 4);
    }
    assert_eq!(feasible_count, 7_usize.pow(4));
}

#[test]
fn maximum_search_handles_greedy_traps_parallel_rays_and_infeasibility() {
    let path = [(0, 2), (0, 1), (2, 3)];
    let optimum = minimum_supported_one_click_defect(4, &path, &[(true, true); 3]).unwrap();
    assert_eq!(optimum.defect.mutual_rays, [1, 2]);
    assert!(optimum.defect.mismatched_rays.is_empty());
    let parallel = [(0, 1), (0, 1)];
    let directed =
        minimum_supported_one_click_defect(2, &parallel, &[(true, false), (false, true)]).unwrap();
    assert_eq!(directed.choices, [0, 1]);
    assert_eq!(directed.defect.mismatched_rays, [0, 1]);
    assert!(directed.defect.mutual_rays.is_empty());
    assert_eq!(
        minimum_supported_one_click_defect(2, &parallel, &[(true, true)]),
        Err(OneClickError::SupportCount {
            expected: 2,
            actual: 1
        })
    );
    assert_eq!(
        minimum_supported_one_click_defect(2, &parallel, &[(true, false); 2]),
        Err(OneClickError::IsolatedContext { context: 1 })
    );
    assert!(minimum_supported_one_click_defect(0, &[], &[])
        .unwrap()
        .choices
        .is_empty());
}

fn incidence(bases: &[[usize; 4]; 9]) -> Vec<(usize, usize)> {
    (0..VECTORS.len())
        .map(|ray| {
            let contexts: Vec<_> = (0..bases.len())
                .filter(|&context| bases[context].contains(&ray))
                .collect();
            assert_eq!(contexts.len(), 2);
            (contexts[0], contexts[1])
        })
        .collect()
}

#[test]
fn archived_basis_geometry_and_context_relabeling_replay_exactly() {
    let mut unique = HashSet::new();
    for vector in VECTORS {
        assert!(unique.insert(vector));
        assert!(vector
            .iter()
            .all(|&component| (-1..=1).contains(&component)));
        assert_eq!(vector.iter().find(|&&component| component != 0), Some(&1));
    }
    let mut inner_products = 0;
    for (old, new) in EARLIER_BASES.into_iter().zip(EARLIER_TO_LATER) {
        let mut sorted_old = old;
        let mut sorted_new = LATER_BASES[new];
        sorted_old.sort_unstable();
        sorted_new.sort_unstable();
        assert_eq!(sorted_old, sorted_new);
        for (i, &left) in old.iter().enumerate() {
            for &right in &old[i + 1..] {
                let dot: i32 = VECTORS[left]
                    .iter()
                    .zip(VECTORS[right])
                    .map(|(a, b)| a * b)
                    .sum();
                assert_eq!(dot, 0);
                inner_products += 1;
            }
        }
    }
    assert_eq!(inner_products, 54);
    assert_eq!(
        incidence(&LATER_BASES)
            .into_iter()
            .collect::<HashSet<_>>()
            .len(),
        18
    );
}

#[test]
fn both_archived_matchings_attain_a_single_disagreement() {
    for (bases, matching, mismatch) in [
        (&EARLIER_BASES, [1, 11, 7, 12], 16),
        (&LATER_BASES, [1, 7, 9, 14], 17),
    ] {
        let rays = incidence(bases);
        let mut choices = choose_from_matching(bases.len(), &rays, &matching).unwrap();
        // Each draft gives an explicit choice for its unmatched last context.
        choices[8] = mismatch;
        let defect = one_click_defect(bases.len(), &rays, &choices).unwrap();
        assert_eq!(defect.mutual_rays.len(), 4);
        assert!(matching.iter().all(|ray| defect.mutual_rays.contains(ray)));
        assert_eq!(defect.mismatched_rays, vec![mismatch]);
    }
}

#[test]
fn every_local_selection_has_odd_defect() {
    let rays = incidence(&LATER_BASES);
    let mut minimum = usize::MAX;
    for mut encoding in 0..4_usize.pow(9) {
        let choices = LATER_BASES.map(|basis| {
            let chosen = basis[encoding % 4];
            encoding /= 4;
            chosen
        });
        let defect = one_click_defect(LATER_BASES.len(), &rays, &choices).unwrap();
        let count = defect.mismatched_rays.len();
        assert_eq!(2 * defect.mutual_rays.len() + count, LATER_BASES.len());
        assert_eq!(count % 2, 1);
        minimum = minimum.min(count);
    }
    assert_eq!(minimum, 1);
}

#[test]
fn one_click_rules_validate_contexts_and_matching_incidence() {
    let rays = [(0, 1), (1, 2), (2, 3)];
    let choices = choose_from_matching(4, &rays, &[0, 2]).unwrap();
    assert!(one_click_defect(4, &rays, &choices)
        .unwrap()
        .mismatched_rays
        .is_empty());
    assert_eq!(
        choose_from_matching(4, &rays, &[0, 1]),
        Err(OneClickError::OverlappingMatching { context: 1, ray: 1 })
    );
    assert_eq!(
        choose_from_matching(5, &rays, &[0, 2]),
        Err(OneClickError::IsolatedContext { context: 4 })
    );
    assert_eq!(
        one_click_defect(4, &rays, &[0, 0, 2, 0]),
        Err(OneClickError::RayOutsideContext { context: 3, ray: 0 })
    );
    assert_eq!(
        one_click_defect(2, &[(1, 1)], &[0, 0]),
        Err(OneClickError::RepeatedContext { ray: 0 })
    );
}
