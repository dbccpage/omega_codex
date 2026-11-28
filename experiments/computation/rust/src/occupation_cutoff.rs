// Dense integer matrices use output rows and input columns in the monomial basis.
type Matrix = Vec<Vec<i64>>;

fn operators(cap: usize, scale: i64) -> (Matrix, Matrix) {
    let mut create = vec![vec![0; cap + 1]; cap + 1];
    let mut lower = create.clone();
    for degree in 1..=cap {
        create[degree][degree - 1] = 1;
        lower[degree - 1][degree] = scale * degree as i64;
    }
    (lower, create)
}

fn product_at(left: &Matrix, right: &Matrix, row: usize, col: usize) -> i64 {
    left[row].iter().enumerate().map(|(i, a)| a * right[i][col]).sum()
}

fn commutator_at(lower: &Matrix, create: &Matrix, row: usize, col: usize) -> i64 {
    product_at(lower, create, row, col) - product_at(create, lower, row, col)
}

#[test]
fn intermediate_cutoff_changes_exactly_the_top_diagonal_for_nonzero_scale() {
    for cap in 0..=12 {
        for scale in -4..=4 {
            let (d, c) = operators(cap, scale);
            let (larger_d, larger_c) = operators(cap + 1, scale);
            for row in 0..=cap {
                for col in 0..=cap {
                    let full = commutator_at(&larger_d, &larger_c, row, col);
                    let bounded = commutator_at(&d, &c, row, col);
                    assert_eq!(full, if row == col { scale } else { 0 });
                    let lost = if row == cap && col == cap { scale * (cap as i64 + 1) } else { 0 };
                    assert_eq!(full - bounded, lost);
                }
            }
        }
    }
}

#[test]
fn two_particles_in_mode_two_lose_the_intermediate_third_particle() {
    let (d, c) = operators(2, 2);
    assert_eq!(product_at(&d, &c, 2, 2), 0);
    assert_eq!(product_at(&c, &d, 2, 2), 4);
    let (larger_d, larger_c) = operators(3, 2);
    assert_eq!(product_at(&larger_d, &larger_c, 2, 2), 6);
    assert_eq!(product_at(&larger_c, &larger_d, 2, 2), 4);
}
