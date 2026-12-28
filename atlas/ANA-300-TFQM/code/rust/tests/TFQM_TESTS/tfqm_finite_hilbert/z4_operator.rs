//! TFQ-0313 on the 16 vectors of (Z/4Z)^2.

type Vector = [u8; 2];
type Matrix = [Vector; 2];

const A: Matrix = [[0, 1], [0, 0]];
const B: Matrix = [[0, 0], [1, 0]];

fn dot([a, b]: Vector, [x, y]: Vector) -> u8 {
    (a * x + b * y) % 4
}

fn apply(matrix: Matrix, vector: Vector) -> Vector {
    matrix.map(|row| dot(row, vector))
}

fn multiply(left: Matrix, right: Matrix) -> Matrix {
    left.map(|row| std::array::from_fn(|j| dot(row, [right[0][j], right[1][j]])))
}

fn add(left: Vector, right: Vector) -> Vector {
    std::array::from_fn(|j| (left[j] + right[j]) % 4)
}

fn subtract(left: Vector, right: Vector) -> Vector {
    std::array::from_fn(|j| (left[j] + 4 - right[j]) % 4)
}

fn scale(scalar: u8, vector: Vector) -> Vector {
    vector.map(|x| (scalar * x) % 4)
}

#[test]
fn products_and_actions_on_the_first_basis_vector() {
    let ab = multiply(A, B);
    let ba = multiply(B, A);
    assert_eq!(ab, [[1, 0], [0, 0]]);
    assert_eq!(ba, [[0, 0], [0, 1]]);
    assert_eq!(
        [subtract(ab[0], ba[0]), subtract(ab[1], ba[1])],
        [[1, 0], [0, 3]]
    );
    assert_ne!(ab, ba);

    let d = [[1, 0], [0, 2]];
    let e = [[3, 0], [0, 1]];
    assert_eq!(multiply(d, e), [[3, 0], [0, 2]]);
    assert_eq!(multiply(e, d), [[3, 0], [0, 2]]);
    assert_eq!(multiply(d, e), multiply(e, d));
    let one = [1, 0];
    assert_eq!(
        (add(add(one, one), add(one, one)), one != [0, 0]),
        ([0, 0], true)
    );
    for s in 0..4 {
        assert_ne!(A, [[s, 0], [0, s]]);
    }
    let left = apply(A, apply(B, one));
    let right = apply(B, apply(A, one));
    assert_eq!(left, one);
    assert_eq!(right, [0, 0]);
    assert_ne!(left, right);
    assert_eq!(subtract(left, right), one);
}

#[test]
fn actions_are_linear_and_agree_with_composition_on_the_whole_carrier() {
    let vectors: Vec<Vector> = (0..4).flat_map(|x| (0..4).map(move |y| [x, y])).collect();
    assert_eq!(vectors.len(), 16);
    assert_eq!(
        vectors
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        16
    );
    for &v in &vectors {
        assert_eq!(apply(A, v), [v[1], 0]);
        assert_eq!(apply(B, v), [0, v[0]]);
        assert_eq!(apply(multiply(A, B), v), apply(A, apply(B, v)));
        assert_eq!(apply(multiply(B, A), v), apply(B, apply(A, v)));
        for m in [A, B] {
            for &w in &vectors {
                assert_eq!(apply(m, add(v, w)), add(apply(m, v), apply(m, w)));
            }
            for s in 0..4 {
                assert_eq!(apply(m, scale(s, v)), scale(s, apply(m, v)));
            }
        }
    }
}
