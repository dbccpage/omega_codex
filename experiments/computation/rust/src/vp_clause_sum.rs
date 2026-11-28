#![cfg(test)]

// Literal slots are (variable, value that makes the literal true).
type Clause = Vec<(usize, bool)>;

fn assignment_bit(bits: usize, variable: usize) -> bool {
    (bits >> variable) & 1 == 1
}

fn is_model(bits: usize, clauses: &[Clause]) -> bool {
    clauses
        .iter()
        .all(|c| c.iter().any(|&(v, b)| assignment_bit(bits, v) == b))
}

// Expand the grid sum literally. A selected clause contributes -1 exactly
// when all its complemented incidences match. The first incidence carries the sign.
fn grid_count(n: usize, clauses: &[Clause]) -> i64 {
    assert!(clauses.iter().all(|c| !c.is_empty()));
    let mut total = 0;
    for bits in 0..1 << n {
        for selection in 0..1 << clauses.len() {
            let mut product = 1;
            for (k, c) in clauses.iter().enumerate() {
                if !assignment_bit(selection, k) {
                    continue;
                }
                for (j, &(v, b)) in c.iter().enumerate() {
                    if assignment_bit(bits, v) == b {
                        product = 0;
                    } else if j == 0 {
                        product = -product;
                    }
                }
            }
            total += product;
        }
    }
    total
}

#[test]
fn complemented_grid_weights_count_boolean_models() {
    let literals = [(0, false), (0, true), (1, false), (1, true)];
    let mut clauses = vec![];
    for a in literals {
        clauses.push(vec![a]);
        for b in literals {
            clauses.push(vec![a, b]);
        }
    }
    let mut checked = 0;
    for fst in &clauses {
        for snd in &clauses {
            let f = [fst.clone(), snd.clone()];
            let integer = grid_count(2, &f);
            let count = (0..4).filter(|&bits| is_model(bits, &f)).count() as i64;
            assert_eq!(integer, count);
            for prime in [2, 3, 5] {
                assert_eq!(integer.rem_euclid(prime), count % prime);
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 400);
    let yes = [vec![(0, true), (0, false)]];
    let no = [vec![(0, true)], vec![(0, false)]];
    assert_eq!((grid_count(1, &yes), grid_count(1, &no)), (2, 0));
}

fn ryser(m: &[[i64; 3]; 3]) -> i64 {
    (0_u32..8)
        .map(|subset| {
            let sign = if (3 - subset.count_ones()) % 2 == 0 {
                1
            } else {
                -1
            };
            let product = m
                .iter()
                .map(|row| {
                    row.iter()
                        .enumerate()
                        .filter(|(j, _)| subset & (1 << j) != 0)
                        .map(|(_, v)| *v)
                        .sum::<i64>()
                })
                .product::<i64>();
            sign * product
        })
        .sum()
}

#[test]
fn squarefree_coefficient_and_ryser_agree_on_three_by_three_inputs() {
    for entries in 0..3_i64.pow(9) {
        let mut code = entries;
        let m: [[i64; 3]; 3] = std::array::from_fn(|_| {
            std::array::from_fn(|_| {
                let value = code % 3 - 1;
                code /= 3;
                value
            })
        });
        // Multiply the row linear forms modulo each variable squared.
        let mut coeffs = [0_i64; 8];
        coeffs[0] = 1;
        for row in m {
            let mut next = [0_i64; 8];
            for (mask, weight) in coeffs.iter().enumerate() {
                for (j, v) in row.iter().enumerate() {
                    if mask & (1 << j) == 0 {
                        next[mask | (1 << j)] += weight * v;
                    }
                }
            }
            coeffs = next;
        }
        let permutations = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        let permanent = permutations
            .iter()
            .map(|p| m[0][p[0]] * m[1][p[1]] * m[2][p[2]])
            .sum::<i64>();
        assert_eq!(coeffs[7], permanent);
        assert_eq!(ryser(&m), permanent);
    }
}
