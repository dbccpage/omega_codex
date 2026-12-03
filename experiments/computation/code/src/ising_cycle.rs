// Coordinates in Gaussian integers. All density and expectation sums have denominator 2^sites.
type Phase = (i32, i32);

fn ising_state(sites: usize) -> Vec<Phase> {
    let mut amplitudes = vec![(1, 0); 1 << sites];
    for edge in 0..sites {
        let neighbor = (edge + 1) % sites;
        for (basis, phase) in amplitudes.iter_mut().enumerate() {
            if ((basis >> edge) ^ (basis >> neighbor)) & 1 == 1 {
                // Remove the common phase per edge. Antialigned sites pick up i.
                *phase = (-phase.1, phase.0);
            }
        }
    }
    amplitudes
}

fn product_with_conjugate((a, b): Phase, (c, d): Phase) -> Phase {
    (a * c + b * d, b * c - a * d)
}

fn reduced_pair(amplitudes: &[Phase], i: usize, j: usize) -> [[Phase; 4]; 4] {
    let mut matrix = [[(0, 0); 4]; 4];
    let mask = (1 << i) | (1 << j);
    let index = |s: usize| ((s >> i) & 1) + 2 * ((s >> j) & 1);
    for (x, &ax) in amplitudes.iter().enumerate() {
        for (y, &ay) in amplitudes.iter().enumerate() {
            if (x ^ y) & !mask == 0 {
                let (a, b) = product_with_conjugate(ax, ay);
                let entry = &mut matrix[index(x)][index(y)];
                entry.0 += a;
                entry.1 += b;
            }
        }
    }
    matrix
}

#[test]
fn all_pair_marginals_and_stars_on_five_sites() {
    let state = ising_state(5);
    for i in 0..5 {
        for j in i + 1..5 {
            let pair = reduced_pair(&state, i, j);
            for (row, entries) in pair.iter().enumerate() {
                for (col, &value) in entries.iter().enumerate() {
                    assert_eq!(value, (if row == col { 8 } else { 0 }, 0));
                }
            }
        }
        assert_eq!(star_numerator(&state, i), (-32, 0));
    }
}

fn star_numerator(state: &[Phase], i: usize) -> Phase {
    let mut expectation = (0, 0);
    for (x, &ax) in state.iter().enumerate() {
        let left = (i + 4) % 5;
        let right = (i + 1) % 5;
        let sign = if ((x >> left) ^ (x >> right)) & 1 == 0 {
            1
        } else {
            -1
        };
        let (real, imag) = product_with_conjugate(ax, state[x ^ (1 << i)]);
        expectation.0 += sign * real;
        expectation.1 += sign * imag;
    }
    expectation
}

#[test]
fn pulse_changes_star_and_preserves_all_pairs() {
    let state = ising_state(5);
    let mut pulsed = state.clone();
    for (word, amp) in pulsed.iter_mut().enumerate() {
        if word & 1 != 0 {
            *amp = (-amp.0, -amp.1);
        }
    }
    for i in 0..5 {
        for j in i + 1..5 {
            assert_eq!(reduced_pair(&state, i, j), reduced_pair(&pulsed, i, j));
        }
    }
    assert_eq!(star_numerator(&state, 0), (-32, 0));
    assert_eq!(star_numerator(&pulsed, 0), (32, 0));
}

#[test]
fn opposite_sites_of_a_square_keep_coherence() {
    let state = ising_state(4);
    let neighbors = reduced_pair(&state, 0, 1);
    let opposite = reduced_pair(&state, 0, 2);
    assert!(neighbors.iter().enumerate().all(|(i, row)| row
        .iter()
        .enumerate()
        .all(|(j, &value)| value == (if i == j { 4 } else { 0 }, 0))));
    assert!(opposite.iter().enumerate().any(|(i, row)| row
        .iter()
        .enumerate()
        .any(|(j, &value)| i != j && value != (0, 0))));
}
