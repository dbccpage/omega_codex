use checks_g02::box_regge_action::{
    action, hinges, open_block, stationary, tesseract_boundary, three_torus, zone_count,
    zone_totals, Hinge, Lcg,
};

#[test]
fn four_cube_boundary_matches_the_lean_fixture() {
    let hs = hinges(&tesseract_boundary());
    assert_eq!(hs.len(), 32);
    assert!(hs.iter().all(|h| h.cells == 3));
    // Zones are computed from the cells, not supplied: they come out as the four axes.
    assert_eq!(zone_count(&hs), 4);
    assert_eq!(zone_totals(&hs), vec![8, 8, 8, 8]);
    assert!(!stationary(&hs, &[false; 4]));
    // Fixing three zones as boundary data still leaves one free zone with total 8.
    assert!(!stationary(&hs, &[true, true, true, false]));
    assert!(stationary(&hs, &[true; 4]));
    let l = [2, 3, 5, 7];
    assert_eq!(action(&hs, &l), Some(8 * (2 + 3 + 5 + 7)));
}

#[test]
fn three_torus_is_flat_and_fixes_no_length() {
    for n in 3..=5 {
        let hs = hinges(&three_torus(n));
        assert_eq!(hs.len() as i64, 3 * n * n * n);
        assert!(hs.iter().all(|h| h.cells == 4));
        // One zone per slab and axis: a rectilinear grid with free spacings.
        assert_eq!(zone_count(&hs) as i64, 3 * n);
        let mut rng = Lcg(n as u64);
        let l: Vec<i64> = (0..zone_count(&hs)).map(|_| rng.next_in(1, 1000)).collect();
        assert_eq!(action(&hs, &l), Some(0));
        assert!(stationary(&hs, &vec![false; zone_count(&hs)]));
    }
}

#[test]
fn open_block_zone_totals_come_from_the_surface() {
    // Every slab zone meets the surface: 4 corner edges (deficit 3) and 4 (n - 1) side edges
    // (deficit 2), so the total is 8 n + 4; without a boundary term the equation is not met.
    for n in 1..=5 {
        let hs = hinges(&open_block(n));
        assert_eq!(zone_count(&hs) as i64, 3 * n);
        assert!(zone_totals(&hs).iter().all(|&t| t == 8 * n + 4));
        let zc = zone_count(&hs);
        assert!(!stationary(&hs, &vec![false; zc]));
        assert!(stationary(&hs, &vec![true; zc]));
    }
}

/// The exact step of `action_add` and `first_variation`, on sampled lengths and moves:
/// no remainder of second order.
#[test]
fn step_is_exact_on_sampled_geometries() {
    let complexes = [tesseract_boundary(), three_torus(3), open_block(3), open_block(4)];
    let mut rng = Lcg(12700);
    for c in &complexes {
        let hs = hinges(c);
        let zc = zone_count(&hs);
        let totals = zone_totals(&hs);
        for _ in 0..50 {
            let l: Vec<i64> = (0..zc).map(|_| rng.next_in(1, 10_000)).collect();
            let d: Vec<i64> = (0..zc).map(|_| rng.next_in(-500, 500)).collect();
            let ld: Vec<i64> = l.iter().zip(&d).map(|(a, b)| a + b).collect();
            let lhs = action(&hs, &ld).unwrap();
            assert_eq!(lhs, action(&hs, &l).unwrap() + action(&hs, &d).unwrap());
            let regrouped: i64 = d.iter().zip(&totals).map(|(a, b)| a * b).sum();
            assert_eq!(action(&hs, &d), Some(regrouped));
            let z = rng.next_in(0, zc as i64 - 1) as usize;
            let e = rng.next_in(-50, 50);
            let mut lz = l.clone();
            lz[z] += e;
            assert_eq!(action(&hs, &lz).unwrap() - action(&hs, &l).unwrap(), e * totals[z]);
        }
    }
}

#[test]
fn per_zone_equation_is_weaker_than_per_hinge_flatness() {
    let table = [Hinge { cells: 5, zone: 0 }, Hinge { cells: 3, zone: 0 }];
    assert!(stationary(&table, &[false]));
    assert!(table.iter().all(|h| h.cells != 4));
}

#[test]
fn a_mutated_complex_is_detected() {
    // Drop one facet of the four-cube boundary: the complex is no longer closed, the hinge
    // counts change, and the zone totals move off 8.
    let mut c = tesseract_boundary();
    c.cells.pop();
    let hs = hinges(&c);
    assert_ne!(zone_totals(&hs), vec![8, 8, 8, 8]);
    assert!(hs.iter().any(|h| h.cells == 2));
}
