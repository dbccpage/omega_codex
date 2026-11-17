use checks_g02::shift_sum_phi_one::{phi1_complete, potentials, shift_sum, table, unmoved_part};

#[test]
fn antisymmetric_tables_shift_sum_is_twice_phi1_at_every_potential() {
    for n in 1..=4usize {
        for seed in 0..12u64 {
            let e = table(n, seed, true);
            for g in potentials(n, 2) {
                assert_eq!(shift_sum(&e, &g), phi1_complete(&e, &g).map(|p| 2 * p));
            }
        }
    }
}

#[test]
fn antisymmetric_tables_least_values_agree() {
    for n in 2..=4usize {
        for seed in 0..12u64 {
            let e = table(n, seed, true);
            let gs = potentials(n, 3);
            let s = gs.iter().map(|g| shift_sum(&e, g).unwrap()).min().unwrap();
            let p = gs.iter().map(|g| phi1_complete(&e, g).unwrap()).min().unwrap();
            assert_eq!(s, 2 * p);
        }
    }
}

#[test]
fn every_table_shift_sum_is_loops_plus_phi1_of_e_plus_phi1_of_minus_e_transposed() {
    for n in 1..=4usize {
        for seed in 0..12u64 {
            let e = table(n, seed, false);
            let loops = (0..n).try_fold(0u64, |acc, x| acc.checked_add(e[x][x].unsigned_abs())).unwrap();
            let et: Vec<Vec<i64>> = (0..n).map(|x| (0..n).map(|y| -e[y][x]).collect()).collect();
            for g in potentials(n, 2) {
                let rhs = phi1_complete(&e, &g)
                    .and_then(|a| phi1_complete(&et, &g).and_then(|b| a.checked_add(b)))
                    .and_then(|ab| ab.checked_add(loops));
                assert_eq!(shift_sum(&e, &g), rhs);
            }
        }
    }
}

#[test]
fn swap_table_least_shift_sum_is_not_the_sum_of_least_phi1() {
    let e = vec![vec![0, 1], vec![1, 0]];
    let et = vec![vec![0, -1], vec![-1, 0]];
    let gs = potentials(2, 3);
    let s = gs.iter().map(|g| shift_sum(&e, g).unwrap()).min().unwrap();
    let p = gs.iter().map(|g| phi1_complete(&e, g).unwrap()).min().unwrap();
    let q = gs.iter().map(|g| phi1_complete(&et, g).unwrap()).min().unwrap();
    assert_eq!((s, p, q), (2, 0, 0));
}

#[test]
fn every_table_shift_sum_is_at_least_the_unmoved_part() {
    for n in 1..=4usize {
        for seed in 0..12u64 {
            let e = table(n, seed, false);
            let floor = unmoved_part(&e).unwrap();
            for g in potentials(n, 2) {
                assert!(shift_sum(&e, &g).unwrap() >= floor);
            }
        }
    }
}

#[test]
fn path_repairs_at_zero_but_complete_graph_needs_one() {
    let e = vec![vec![0, 1, 0], vec![-1, 0, 0], vec![0, 0, 0]];
    // Path 0 - 1 - 2 with t = (0, 1, 1): both links repaired exactly.
    let t = [0i64, 1, 1];
    let path = (e[0][1] - (t[1] - t[0])).abs() + (e[1][2] - (t[2] - t[1])).abs();
    assert_eq!(path, 0);
    let least = potentials(3, 3).iter().map(|g| phi1_complete(&e, g).unwrap()).min().unwrap();
    assert_eq!(least, 1);
    let least_shift = potentials(3, 3).iter().map(|g| shift_sum(&e, g).unwrap()).min().unwrap();
    assert_eq!(least_shift, 2);
}

#[test]
fn overflow_is_refused() {
    let e = vec![vec![0, i64::MAX], vec![0, 0]];
    assert_eq!(shift_sum(&e, &[1, 0]), None);
}
