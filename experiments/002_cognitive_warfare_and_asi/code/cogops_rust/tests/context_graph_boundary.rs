use inquiry_boundary::context_graph_boundary::{boundary, nearest_boundary, BoundaryError};
use inquiry_boundary::one_click_gluing::one_click_defect;

fn bits(count: usize, mask: usize) -> Vec<bool> {
    (0..count).map(|bit| mask & (1 << bit) != 0).collect()
}

fn differences(target: &[bool], realized: &[bool]) -> Vec<usize> {
    target
        .iter()
        .zip(realized)
        .enumerate()
        .filter_map(|(vertex, (requested, actual))| (requested != actual).then_some(vertex))
        .collect()
}

#[test]
fn exhaustive_simple_graphs_through_five_vertices() {
    let mut cases = 0;
    for size in 0..=5 {
        let possible: Vec<_> = (0..size)
            .flat_map(|a| (a + 1..size).map(move |b| (a, b)))
            .collect();
        for mask in 0..(1 << possible.len()) {
            let edges: Vec<_> = possible
                .iter()
                .copied()
                .enumerate()
                .filter_map(|(i, edge)| (mask & (1 << i) != 0).then_some(edge))
                .collect();
            // Independent subset enumeration over the full edge set.
            let reference: Vec<_> = (0..(1 << edges.len()))
                .map(|selected| {
                    edges
                        .iter()
                        .enumerate()
                        .fold(0_usize, |value, (i, &(a, b))| {
                            if selected & (1 << i) == 0 {
                                value
                            } else {
                                value ^ (1 << a) ^ (1 << b)
                            }
                        })
                })
                .collect();
            let null_probes: Vec<_> = (0..(1 << size))
                .filter(|probe| {
                    edges
                        .iter()
                        .all(|&(a, b)| ((probe >> a) ^ (probe >> b)) & 1 == 0)
                })
                .collect();
            for target_mask in 0..(1 << size) {
                let target = bits(size, target_mask);
                let candidate = nearest_boundary(&edges, &target).unwrap();
                let result = boundary(size, &edges, &candidate.selected_edges).unwrap();
                let minimum = reference
                    .iter()
                    .map(|value| (value ^ target_mask).count_ones())
                    .min()
                    .unwrap() as usize;
                assert_eq!(differences(&target, &result), candidate.odd_roots);
                assert_eq!(candidate.odd_roots.len(), minimum);
                assert_eq!(
                    candidate.odd_roots.is_empty(),
                    null_probes
                        .iter()
                        .all(|probe| (probe & target_mask).count_ones() % 2 == 0)
                );
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 33_867);
}

#[test]
fn archive_graph_has_one_component_and_all_even_boundaries() {
    // Later draft context numbers are converted to zero-based indices.
    let graph = [
        (0, 2),
        (0, 1),
        (0, 3),
        (0, 4),
        (1, 2),
        (1, 5),
        (1, 6),
        (2, 7),
        (2, 8),
        (3, 4),
        (3, 7),
        (3, 5),
        (4, 6),
        (4, 8),
        (5, 6),
        (5, 7),
        (6, 8),
        (7, 8),
    ];
    for mask in 0_usize..512 {
        let target = bits(9, mask);
        let result = nearest_boundary(&graph, &target).unwrap();
        let realized = boundary(9, &graph, &result.selected_edges).unwrap();
        assert_eq!(differences(&target, &realized), result.odd_roots);
        assert_eq!(
            result.odd_roots,
            if mask.count_ones() % 2 == 0 {
                vec![]
            } else {
                vec![0]
            }
        );
    }
}

#[test]
fn parity_relaxation_and_one_click_have_different_minima_on_the_even_star() {
    let star = [(0, 1), (0, 2), (0, 3)];
    let target = [true; 4];
    let certificate = nearest_boundary(&star, &target).unwrap();
    assert!(certificate.odd_roots.is_empty());
    assert_eq!(
        boundary(4, &star, &certificate.selected_edges).unwrap(),
        target
    );
    for center in 0..3 {
        let clicks = one_click_defect(4, &star, &[center, 0, 1, 2]).unwrap();
        assert_eq!(clicks.mismatched_rays.len(), 2);
    }
}

#[test]
fn parallel_edges_loops_and_isolated_vertices_follow_binary_parity() {
    let edges = [(0, 0), (0, 1), (1, 0)];
    assert_eq!(boundary(3, &edges, &[0, 1, 2]).unwrap(), [false; 3]);
    assert_eq!(boundary(3, &edges, &[1, 1]).unwrap(), [false; 3]);
    let target = [false, true, true];
    let result = nearest_boundary(&edges, &target).unwrap();
    assert_eq!(result.odd_roots, [0, 2]);
    assert_eq!(
        differences(
            &target,
            &boundary(3, &edges, &result.selected_edges).unwrap()
        ),
        result.odd_roots
    );
}

#[test]
fn checks_input_indices() {
    assert_eq!(
        nearest_boundary(&[(0, 2)], &[false, false]),
        Err(BoundaryError::EndpointOutsideCarrier { edge: 0, vertex: 2 })
    );
    assert_eq!(
        boundary(2, &[(0, 1)], &[1]),
        Err(BoundaryError::UnknownSelectedEdge { edge: 1 })
    );
}
