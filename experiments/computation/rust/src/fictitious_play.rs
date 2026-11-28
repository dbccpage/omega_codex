// Numerators of the d=1 game with common denominator 99.
const GAME: [[i128; 4]; 4] = [
    [0, -99, -50, -73],
    [99, 0, -12, 12],
    [50, 12, 0, -12],
    [73, -12, 12, 0],
];

fn utilities(counts: [u128; 4]) -> [i128; 4] {
    GAME.map(|row| row.iter().zip(counts).map(|(a, n)| a * i128::try_from(n).unwrap()).sum())
}

// Counts in the zero-started three-strategy game after the given round.
fn core_counts(t: u128) -> [u128; 3] {
    let k = (t / 9).isqrt();
    let square = 3 * k * k;
    let mut counts = [square - 2 * k, square, square + 2 * k];
    let mut remaining = t - 9 * k * k;
    for (count, length) in counts.iter_mut().zip([6*k+1, 6*k+3, 6*k+5]) {
        let used = remaining.min(length);
        *count += used;
        remaining -= used;
    }
    assert_eq!(remaining, 0);
    counts
}

fn augmented_counts(t: u64) -> [u128; 4] {
    if t == 0 {
        return [0; 4];
    }
    let [a, b, c] = core_counts(u128::from(t) + 10);
    // Round 1 starts the core at its old round 11, with counts (3,3,5).
    [1, a-3, b-3, c-5]
}

#[test]
fn direct_simultaneous_play_matches_every_readout_through_100000() {
    let mut row = [0; 4];
    let mut col = [0; 4];
    for t in 0..=100000 {
        assert_eq!(row, augmented_counts(t));
        assert_eq!(col, row);
        let u = utilities(col);
        let v: [i128; 4] = std::array::from_fn(|j| (0..4)
            .map(|i| GAME[i][j] * i128::try_from(row[i]).unwrap()).sum());
        let top = *u.iter().max().unwrap();
        let bottom = *v.iter().min().unwrap();
        let i = u.iter().position(|&x| x == top).unwrap();
        let j = v.iter().position(|&x| x == bottom).unwrap();
        assert_eq!(top, -bottom);
        assert_eq!(u.iter().filter(|&&x| x == top).count(), if t == 0 { 4 } else { 1 });
        assert_eq!(v.iter().filter(|&&x| x == bottom).count(), if t == 0 { 4 } else { 1 });
        row[i] += 1;
        col[j] += 1;
    }
}

#[test]
fn macro_gap_and_uniform_equilibrium_have_different_answers() {
    assert_eq!(utilities([0, 1, 1, 1]), [-222, 0, 0, 0]);
    for k in [1u64, 2, 7, 100, 123456789, 1431655765] {
        let t = 9*k*k-8;
        let u = utilities(augmented_counts(t));
        assert_eq!(*u.iter().max().unwrap(), 24*i128::from(k)+75);
        assert_eq!(augmented_counts(t).iter().sum::<u128>(), u128::from(t));
    }
    for t in [u64::MAX-1, u64::MAX] {
        let counts = augmented_counts(t);
        assert_eq!(counts.iter().sum::<u128>(), u128::from(t));
        let before = augmented_counts(t-1);
        let u = utilities(before);
        let index = u.iter().position(|x| x == u.iter().max().unwrap()).unwrap();
        let mut after = before;
        after[index] += 1;
        assert_eq!(counts, after);
    }
}
