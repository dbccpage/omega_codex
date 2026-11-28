/// Enumerate every self-map of a finite carrier and keep the maps commuting
/// with its supplied exchange. This census uses at most four states.
fn equivariant_maps(exchange: &[usize]) -> Vec<Vec<usize>> {
    let n = exchange.len();
    (0..n.pow(n as u32))
        .map(|mut digits| {
            (0..n)
                .map(|_| {
                    let target = digits % n;
                    digits /= n;
                    target
                })
                .collect::<Vec<_>>()
        })
        .filter(|map| (0..n).all(|i| map[exchange[i]] == exchange[map[i]]))
        .collect()
}

fn injective(map: &[usize]) -> bool {
    map.iter().enumerate().all(|(i, x)| !map[..i].contains(x))
}

#[test]
fn bare_exchange_has_only_permutations() {
    let maps = equivariant_maps(&[1, 0]);
    assert_eq!(maps.len(), 2);
    assert!(maps.iter().all(|map| injective(map)));
}

#[test]
fn two_copy_latch_descends_without_an_invariant_equal_start() {
    // 0 = aa, 1 = bb, 2 = the mixed unordered pair.
    let exchange = [1, 0, 2];
    let readout = [false, false, true];
    let maps = equivariant_maps(&exchange);
    assert_eq!(maps.len(), 3);
    let irreversible: Vec<_> = maps.iter().filter(|map| !injective(map)).collect();
    assert_eq!(irreversible.len(), 1);
    let step = irreversible[0];
    assert_eq!(step.as_slice(), &[2, 2, 2]);
    for x in 0..3 {
        assert_eq!(readout[x], readout[exchange[x]]);
        assert!(readout[step[x]]);
        if !readout[x] {
            assert_ne!(x, exchange[x]);
        }
    }
    // Dropping equivariance lets two indistinguishable starts disagree next.
    let asymmetric_step = [0, 2, 2];
    assert_eq!(readout[0], readout[1]);
    assert_ne!(readout[asymmetric_step[0]], readout[asymmetric_step[1]]);
}

#[test]
fn ordered_pairs_allow_several_irreversible_updates() {
    // Order aa, bb, ab, ba. Pole exchange swaps states in each pair.
    let maps = equivariant_maps(&[1, 0, 3, 2]);
    assert_eq!(maps.len(), 16);
    assert_eq!(maps.iter().filter(|map| !injective(map)).count(), 8);
}
