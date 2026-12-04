use linear_algebra::{backend::basic_matrix::BasicMatrix, exact_field::elimination::rank};
use num_rational::BigRational;

type Tensor = fn(usize, usize, usize) -> bool;

fn matrix_product(a: usize, b: usize, c: usize) -> bool {
    // Coefficients of tr(A B C), with (row, column) packed as 2*row + column.
    a % 2 == b / 2 && b % 2 == c / 2 && c % 2 == a / 2
}

fn diagonal(a: usize, b: usize, c: usize) -> bool {
    a == b && b == c
}

fn entry(t: Tensor, mode: usize, i: usize, j: usize, k: usize) -> BigRational {
    let value = match mode {
        0 => t(i, j, k),
        1 => t(k, i, j),
        2 => t(j, k, i),
        _ => unreachable!("a three-index tensor has three modes"),
    };
    BigRational::from_integer(i32::from(value).into())
}

fn ranks(t: Tensor, fixed: usize) -> ([usize; 3], [usize; 3]) {
    let mut cuts = [0; 3];
    let mut slices = [0; 3];
    for mode in 0..3 {
        let cut = BasicMatrix::try_from_fn(4, 16, |i, pair| {
            entry(t, mode, i, pair / 4, pair % 4)
        })
        .unwrap();
        let slice = BasicMatrix::try_from_fn(4, 4, |j, k| entry(t, mode, fixed, j, k)).unwrap();
        cuts[mode] = rank(&cut).unwrap();
        slices[mode] = rank(&slice).unwrap();
    }
    (cuts, slices)
}

#[test]
fn equal_cut_ranks_separate_on_a_coordinate_slice() {
    assert_eq!(ranks(matrix_product, 0), ([4, 4, 4], [2, 2, 2]));
    assert_eq!(ranks(diagonal, 0), ([4, 4, 4], [1, 1, 1]));
}

#[test]
fn cut_and_slice_use_the_requested_axis_and_coordinate() {
    // A matrix supported on the a=2 plane. The a=0 slice is empty.
    let plane: Tensor = |a, b, c| a == 2 && b == c;
    assert_eq!(ranks(plane, 0), ([1, 4, 4], [0, 1, 1]));
    assert_eq!(ranks(plane, 2), ([1, 4, 4], [4, 1, 1]));
    let rotated: Tensor = |a, b, c| b == 2 && c == a;
    assert_eq!(ranks(rotated, 0), ([4, 1, 4], [1, 0, 1]));
}
