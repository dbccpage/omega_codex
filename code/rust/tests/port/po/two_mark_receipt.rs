//! Exhaustive TFQ-0319 fixture for the separate receipt and map fields.

use std::collections::{BTreeMap, BTreeSet};

use omega_codex_kernels::wdp::chapters::ch16_spatial_curvature::function_descends_obstruction;

#[test]
fn sealed_receipt_and_two_mark_coboundaries() {
    let nibbles = [3_u8, 1, 0, 0, 12, 4, 14];
    let prefix = nibbles
        .iter()
        .fold(0_u32, |n, &digit| n * 16 + u32::from(digit));
    assert_eq!(format!("{prefix:07x}"), "3100c4e");
    let receipt = (nibbles, true);
    let states = [0_i64, 1, 2, 3];
    let mut edge_bits = BTreeMap::new();
    let mut images = BTreeSet::new();
    for i in states {
        let image = [(i >> 1) & 1, i & 1];
        images.insert(image);
        // In Z/2Z subtraction and XOR agree.
        for u in 0..2 {
            for v in 0..2 {
                assert_eq!(image[u] ^ image[v], (image[v] - image[u]).rem_euclid(2));
            }
        }
        edge_bits.insert(i, image[0] ^ image[1]);
    }
    assert_eq!(images, BTreeSet::from([[0, 0], [0, 1], [1, 0], [1, 1]]));
    assert_eq!(
        edge_bits.values().copied().collect::<Vec<_>>(),
        [0, 1, 1, 0]
    );

    let reports = states.map(|i| (i, receipt)).into_iter().collect();
    let (descends, collisions) =
        function_descends_obstruction(&states, &reports, &edge_bits).unwrap();
    assert!(!descends);
    assert_eq!(collisions, BTreeSet::from([(0, 1), (0, 2), (1, 3), (2, 3)]));

    let indexed = states.map(|i| (i, (receipt, i))).into_iter().collect();
    assert_eq!(
        function_descends_obstruction(&states, &indexed, &edge_bits).unwrap(),
        (true, BTreeSet::new())
    );
}
