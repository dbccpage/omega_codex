# Exact replay of the direct-product construction

For each pair of tetrahedral qubit axes and each pair of qutrit columns, this test computes the squared overlap of the corresponding product columns. It checks all 36 entries on each of the six basis pairs, including their multiplicities. The Gram-matrix proof supplies the lower bound for arbitrary direct product bases in a common factorization. [Proof](../../notes/what_remains.md#a-sharp-benchmark-for-four-direct-tensor-product-bases)

Run from the repository root with `rustdoc --test --edition=2021 atlas/papers/006_quantum_mechanics_and_gravity/006_mub/research/quantitative-gap/direct-product-replay.md`.

```rust
// Each nonzero coordinate is a power of ω before column normalization.
fn qutrit_column(basis: usize, column: usize) -> [Option<usize>; 3] {
    std::array::from_fn(|x| {
        if basis == 0 {
            (x == column).then_some(0)
        } else {
            Some(((basis - 1) * x * x + column * x) % 3)
        }
    })
}

fn qutrit_probability(left: [Option<usize>; 3], right: [Option<usize>; 3]) -> (i32, i32) {
    let denominator = left.iter().flatten().count() * right.iter().flatten().count();
    let mut counts = [0; 3];
    for (x, y) in left.into_iter().zip(right) {
        if let (Some(x), Some(y)) = (x, y) {
            counts[(y + 3 - x) % 3] += 1;
        }
    }
    // 1 + ω + ω² = 0. The squared norm of a + bω is a² − ab + b².
    let a = counts[0] - counts[2];
    let b = counts[1] - counts[2];
    (a * a - a * b + b * b, denominator as i32)
}

let axes = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]];
let mut totals = [0; 2];
for r in 0..4 {
    for i in 0..3 {
        for j in 0..3 {
            let (n, d) = qutrit_probability(qutrit_column(r, i), qutrit_column(r, j));
            assert_eq!(n, if i == j { d } else { 0 });
        }
    }
    for s in (r + 1)..4 {
        let dot: i32 = (0..3).map(|k| axes[r][k] * axes[s][k]).sum();
        assert_eq!(dot, -1);
        let mut counts = [0; 2];
        for i in 0..6 {
            for j in 0..6 {
                // Order each basis by qubit sign, then qutrit column.
                let sign_product = if i / 3 == j / 3 { 1 } else { -1 };
                let (n, d) = qutrit_probability(qutrit_column(r, i % 3), qutrit_column(s, j % 3));
                assert_eq!(3 * n, d);
                // Normalized Bloch dot product is dot/3. Multiply the two probabilities.
                let numerator = (3 + sign_product * dot) * n;
                let denominator = 6 * d;
                if 9 * numerator == denominator {
                    counts[0] += 1;
                } else {
                    assert_eq!(9 * numerator, 2 * denominator);
                    counts[1] += 1;
                }
            }
        }
        assert_eq!(counts, [18, 18]);
        totals[0] += counts[0];
        totals[1] += counts[1];
    }
}
assert_eq!(totals, [108, 108]);
```
