fn factorial(n: usize) -> usize {
    (1..=n).product()
}

fn maps_commuting_with(flip: &[usize]) -> (usize, usize) {
    let n = flip.len();
    let mut equivariant = 0;
    let mut bijective = 0;
    for encoding in 0..n.pow(n as u32) {
        let mut digits = encoding;
        let map: Vec<usize> = (0..n).map(|_| {
            let value = digits % n;
            digits /= n;
            value
        }).collect();
        if (0..n).all(|x| map[flip[x]] == flip[map[x]]) {
            equivariant += 1;
            if (0..n).all(|y| map.contains(&y)) {
                bijective += 1;
            }
        }
    }
    (equivariant, bijective)
}

#[test]
fn counts_by_orbits() {
    for n in 1_usize..=6 {
        for pairs in 0..=n / 2 {
            let fixed = n - 2 * pairs;
            let flip: Vec<_> = (0..n).map(|x| if x < 2 * pairs { x ^ 1 } else { x }).collect();
            let expected = (fixed.pow(fixed as u32) * n.pow(pairs as u32),
                            factorial(fixed) * 2_usize.pow(pairs as u32) * factorial(pairs));
            assert_eq!(maps_commuting_with(&flip), expected);
        }
    }
}

#[test]
fn closed_pair_and_fixed_mixed_are_distinct_terms() {
    let exchange = [1, 0, 3, 2];
    let step = [2, 3, 2, 3];
    let readout = [false, false, true, true];
    assert!((0..4).all(|x| exchange[exchange[x]] == x && exchange[x] != x));
    assert!((0..4).all(|x| step[exchange[x]] == exchange[step[x]] && step[step[x]] == step[x]));
    assert!((0..4).all(|x| readout[exchange[x]] == readout[x]));
    assert!([0, 1].iter().all(|&x| !readout[x] && readout[step[x]]));
    assert!([2, 3].iter().all(|&x| [2, 3].contains(&exchange[x])));
    assert_eq!(maps_commuting_with(&exchange), (16, 8));
}

#[test]
fn fourth_configuration_changes_uniqueness() {
    let swap = [1, 0, 2, 3];
    let first = [2, 2, 2, 2];
    let second = [2, 2, 2, 3];
    for map in [first, second] {
        assert!((0..4).all(|x| map[swap[x]] == swap[map[x]] && map[map[x]] == map[x]));
        assert_eq!(map[0], map[1]);
    }
    assert_eq!(first[..3], second[..3]);
    assert_ne!(first[3], second[3]);
    assert_eq!(maps_commuting_with(&swap), (16, 4));
}
