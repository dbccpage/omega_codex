// Integer path weights. Each unnormalised Hadamard contributes a common scale.
fn walsh(mut entries: Vec<i64>) -> Vec<i64> {
    assert!(entries.len().is_power_of_two());
    let mut stride = 1;
    while stride < entries.len() {
        for block in entries.chunks_exact_mut(2 * stride) {
            let (left, right) = block.split_at_mut(stride);
            for (a, b) in left.iter_mut().zip(right) {
                (*a, *b) = (*a + *b, *a - *b);
            }
        }
        stride *= 2;
    }
    entries
}

fn phase_rows(signs: &[i64]) -> Vec<i64> {
    walsh(signs.to_vec())
}

// Keep the work coordinate and apply the final Hadamard only to the probe.
fn probe_weights(signs: &[i64]) -> [i64; 2] {
    let mut weights = [0; 2];
    for &active in signs {
        let probe = walsh(vec![1, active]);
        for (total, value) in weights.iter_mut().zip(probe) {
            *total += value * value;
        }
    }
    weights
}

#[test]
fn phase_flip_preserves_every_squared_output_but_the_probe_reads_zeros() {
    for bits in 0..=3 {
        let size = 1usize << bits;
        for table in 0usize..(1 << size) {
            let signs: Vec<i64> = (0..size)
                .map(|x| if (table >> x) & 1 == 0 { 1 } else { -1 })
                .collect();
            let flipped: Vec<_> = signs.iter().map(|s| -s).collect();
            let zeros = size as i64 - i64::from(table.count_ones());
            let minus = size as i64 - zeros;
            let original = phase_rows(&signs);
            assert_eq!(original[0], zeros - minus);
            assert_eq!(original.iter().map(|v| v * v).sum::<i64>(), (size * size) as i64);
            for (amplitude, other) in original.iter().zip(phase_rows(&flipped)) {
                assert_eq!(-amplitude, other);
                assert_eq!(amplitude * amplitude, other * other);
            }
            assert_eq!(probe_weights(&signs), [4 * zeros, 4 * minus]);
            assert_eq!(probe_weights(&flipped), [4 * minus, 4 * zeros]);
        }
    }
}

type Literal = (usize, bool);
type Formula = Vec<Vec<Literal>>;

fn zero_formula(n: usize, terms: &[Vec<usize>]) -> Formula {
    let mut clauses = Vec::new();
    for (j, term) in terms.iter().enumerate() {
        let y = n + j;
        for &v in term {
            assert!(v < n);
            clauses.push(vec![(y, false), (v, true)]);
        }
        let mut converse = vec![(y, true)];
        converse.extend(term.iter().map(|&v| (v, false)));
        clauses.push(converse);
        let z = n + terms.len() + j;
        if j == 0 {
            clauses.extend([vec![(z, false), (y, true)], vec![(z, true), (y, false)]]);
        } else {
            // Block precisely each wrong triple for previous XOR term = next.
            for prev in [false, true] {
                for val in [false, true] {
                    clauses.push(vec![(z - 1, !prev), (y, !val), (z, prev ^ val)]);
                }
            }
        }
    }
    if !terms.is_empty() {
        clauses.push(vec![(n + 2 * terms.len() - 1, false)]);
    }
    clauses
}

#[test]
fn cnf_rows_and_input_zeros_round_trip_with_empty_and_repeated_terms() {
    let terms = [vec![], vec![0], vec![1], vec![0, 0], vec![0, 1]];
    let mut polys = vec![Vec::new()];
    for term in &terms {
        polys.push(vec![term.clone()]);
        for second in &terms {
            polys.push(vec![term.clone(), second.clone()]);
        }
    }
    let n = 2;
    for p in polys {
        let cnf = zero_formula(n, &p);
        let models: Vec<_> = (0usize..1 << (n + 2 * p.len())).filter(|&row| {
            cnf.iter().all(|c| c.iter().any(|&(v, positive)| ((row >> v) & 1 == 1) == positive))
        }).collect();
        for x in 0usize..1 << n {
            let mut extension = x;
            let mut parity = false;
            for (j, term) in p.iter().enumerate() {
                let value = term.iter().all(|v| (x >> v) & 1 == 1);
                parity ^= value;
                extension |= usize::from(value) << (n + j);
                extension |= usize::from(parity) << (n + p.len() + j);
            }
            let fiber: Vec<_> = models.iter().copied().filter(|r| r % (1 << n) == x).collect();
            if parity { assert!(fiber.is_empty()); } else { assert_eq!(fiber, [extension]); }
        }
    }
}

#[test]
fn unique_auxiliary_bits_preserve_count_and_dilute_a_uniform_probe() {
    let formula = zero_formula(3, &[vec![0, 1, 2]]);
    let input: Vec<_> = (0..8).map(|x| if x == 7 { -1 } else { 1 }).collect();
    let encoded: Vec<_> = (0usize..32).map(|row| {
        let accepts = formula.iter().all(|clause| {
            clause.iter().any(|&(v, positive)| ((row >> v) & 1 == 1) == positive)
        });
        if accepts { 1 } else { -1 }
    }).collect();
    assert_eq!(probe_weights(&input), [28, 4]);
    assert_eq!(probe_weights(&encoded), [28, 100]);
    assert_eq!(phase_rows(&input)[0], 6);
    assert_eq!(phase_rows(&encoded)[0], -18);

    let pinned: Vec<_> = (0..128).map(|row| {
        if row >> 3 == 15 { input[row & 7] } else { -1 }
    }).collect();
    let free: Vec<_> = (0..128).map(|row| input[row & 7]).collect();
    assert_eq!(probe_weights(&pinned), [28, 484]);
    assert_eq!(probe_weights(&free), [448, 64]);
}

// Direct cube parity and rank use different enumerations of the tensor.
fn third_difference(values: &[bool; 8], x: usize, directions: [usize; 3]) -> bool {
    (0..8).fold(false, |parity, subset| {
        let mut at = x;
        for (i, &v) in directions.iter().enumerate() {
            if subset & (1 << i) != 0 {
                at ^= v;
            }
        }
        parity ^ values[at]
    })
}

#[test]
fn equal_cubic_differences_allow_distinct_zero_counts() {
    let cubic = std::array::from_fn(|i| i == 7);
    let shifted = std::array::from_fn(|i| cubic[i] ^ (i & 1 != 0));
    assert_eq!(cubic.iter().filter(|&&x| !x).count(), 7);
    assert_eq!(shifted.iter().filter(|&&x| !x).count(), 5);
    for u in 0..8 {
        for v in 0..8 {
            for w in 0..8 {
                let independent = u != 0 && v != 0 && v != u && ![0,u,v,u^v].contains(&w);
                for x in 0..8 {
                    assert_eq!(third_difference(&cubic, x, [u,v,w]), independent);
                    assert_eq!(third_difference(&shifted, x, [u,v,w]), independent);
                }
            }
        }
    }
}

#[test]
fn all_three_bit_tables_with_the_cubic_report_have_sharp_count_radius_three() {
    let mut by_zeros = [0; 9];
    for mask in 0u16..256 {
        let table = std::array::from_fn(|x| mask & (1 << x) != 0);
        let mut has_cubic_report = true;
        for u in 0..8 {
            for v in 0..8 {
                for w in 0..8 {
                    let independent = u != 0 && v != 0 && v != u && ![0, u, v, u ^ v].contains(&w);
                    for x in 0..8 {
                        if third_difference(&table, x, [u, v, w]) != independent {
                            has_cubic_report = false;
                        }
                    }
                }
            }
        }
        if has_cubic_report {
            let zeros = table.iter().filter(|&&value| !value).count();
            by_zeros[zeros] += 1;
        }
    }
    assert_eq!(by_zeros, [0, 8, 0, 56, 0, 56, 0, 8, 0]);
    let counts: Vec<_> = (0usize..=8).filter(|&k| by_zeros[k] > 0).collect();
    let worst_error = |prediction: usize| counts.iter().map(|&k| prediction.abs_diff(k)).max().unwrap();
    assert_eq!(worst_error(4), 3);
    assert_eq!((0..=8).filter(|&k| worst_error(k) <= 3).collect::<Vec<_>>(), [4]);
}

#[test]
fn five_modular_faces_have_three_extensions_after_each_deletion() {
    let mut repairs = [0; 5];
    let mut count = [0; 6];
    for mut row in 0..3usize.pow(5) {
        let mut x = [0; 5];
        for v in &mut x {
            *v = row % 3;
            row /= 3;
        }
        let failures: Vec<_> = (0..5).filter(|&i| {
            let rhs = usize::from(i == 4);
            (x[i] + 3 - x[(i + 1) % 5]) % 3 != rhs
        }).collect();
        count[failures.len()] += 1;
        if let [f] = failures.as_slice() {
            repairs[*f] += 1;
        }
    }
    assert_eq!(count[0], 0);
    assert_eq!(count[1], 15);
    assert_eq!(repairs, [3; 5]);
}
