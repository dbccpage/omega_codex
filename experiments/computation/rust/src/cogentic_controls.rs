// Local finite controls for the Cogentic review. Run with rustc --test.
// The fractions on page 14 are positive, so compare their denominators exactly.
#[test]
fn lemma_eight_endpoints() {
    const SCALE: u128 = 10u128.pow(24);
    for k in 2u128..=6 {
        let least_dimension = 2 * SCALE * k.pow(16);
        let next_least = 2 * SCALE * (k + 1).pow(16);
        let gap_denominator = 131_072 * (k + 1).pow(2) * (2 * k + 1);
        let printed_denominator = 3 * SCALE * (k + 1).pow(16);
        for d in [least_dimension, least_dimension + 1, next_least - 2, next_least - 1] {
            assert!(SCALE * k.pow(16) <= d / 2 && d / 2 < SCALE * (k + 1).pow(16));
            assert!(printed_denominator > d, "printed reciprocal is smaller at k={k}, d={d}");
            assert!(gap_denominator < d, "required reciprocal is larger at k={k}, d={d}");
        }
    }
}

// With exactly two edges on four vertices, degrees [0,1,1,2] identify P3 plus
// one isolated vertex: the edges meet at the degree-two vertex.
fn degrees(edges: &[(usize, usize)]) -> [usize; 4] {
    let mut counts = [0; 4];
    for &(a, b) in edges {
        counts[a] += 1;
        counts[b] += 1;
    }
    counts.sort();
    counts
}

#[test]
fn sparse_graphs_share_an_unlabelled_deck() {
    let claw = [(0, 1), (0, 2), (0, 3)];
    let triangle = [(0, 1), (1, 2), (0, 2)];
    assert_eq!(degrees(&claw), [1, 1, 1, 3]);
    assert_eq!(degrees(&triangle), [0, 2, 2, 2]);
    for graph in [claw, triangle] {
        for deleted in 0..graph.len() {
            let mut card = graph.to_vec();
            card.remove(deleted);
            assert_eq!(degrees(&card), [0, 1, 1, 2]);
        }
    }
}
