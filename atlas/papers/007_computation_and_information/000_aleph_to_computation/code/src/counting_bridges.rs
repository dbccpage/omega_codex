//! Exhaustive local controls for the counting and algebraic-circuit cards.

fn satisfies(clauses: &[&[i8]], assignment: u8) -> bool {
    clauses.iter().all(|clause| clause.iter().any(|&literal| {
        let bit = 1 << (literal.unsigned_abs() - 1);
        (assignment & bit != 0) == (literal > 0)
    }))
}

#[test]
fn fresh_bit_extensions() {
    // Signed, one-based variable numbers. z is fresh at position five.
    let unsplit: &[&[i8]] = &[&[1, 2, 3, 4]];
    let ordinary: &[&[i8]] = &[&[1, 2, 5], &[-5, 3, 4]];
    let forced: &[&[i8]] = &[&[-1, 5], &[-2, 5], &[1, 2, -5], &[5, 3, 4]];
    let mut sums = [0; 3];
    for mask in 0u8..16 {
        let expected = usize::from(satisfies(unsplit, mask));
        let extensions = [mask, mask | 16];
        let loose = extensions.iter().filter(|&&v| satisfies(ordinary, v)).count();
        let unique = extensions.iter().filter(|&&v| satisfies(forced, v)).count();
        assert_eq!(loose > 0, expected > 0);
        assert_eq!(unique, expected);
        for z in [0, 1] {
            assert_eq!(satisfies(forced, mask | (z << 4)),
                       expected == 1 && (z == 1) == (mask & 3 != 0));
        }
        for (sum, n) in sums.iter_mut().zip([expected, loose, unique]) {
            *sum += n;
        }
    }
    assert_eq!(sums, [15, 24, 15]);
}

#[test]
fn formal_coefficients_and_point_values() {
    // Evaluate by Horner's rule. Bit i is the coefficient of degree i.
    let mut fibers: [Vec<u8>; 4] = Default::default();
    for coefficients in 0u8..8 {
        let mut table = 0;
        for x in 0u8..2 {
            let value = (0..3).rev().fold(0, |acc, i| {
                (acc & x) ^ ((coefficients >> i) & 1)
            });
            table |= value << x;
        }
        fibers[table as usize].push(coefficients);
    }
    assert_eq!(fibers[0], vec![0b000, 0b110]);
    assert!(fibers.iter().all(|fiber| fiber.len() == 2));
}

#[test]
fn signed_sum_cubic_fixture() {
    // SignedSumCount.x012_cnf uses zero-based variable numbers and a polarity.
    // Here a signed one-based index represents the same literal.
    let shared: &[&[i8]] = &[&[-4, 1], &[-4, 2], &[-4, 3], &[-5, 4], &[5, -4], &[-5]];
    let before = [shared, &[&[4, -1, -2, -3][..]]].concat();
    let after = [shared, &[&[-4, 6][..], &[1, 6], &[4, -1, -6], &[6, -2, -3]]].concat();
    assert_eq!(after.len(), 10);
    assert!(after.iter().all(|clause| clause.len() <= 3));
    let distinct: std::collections::BTreeSet<_> = after.iter().copied().collect();
    assert_eq!(distinct.len(), after.len());
    for variable in 1i8..=6 {
        assert!(after.iter().any(|clause| clause.iter().any(|lit| lit.abs() == variable)));
    }
    let mut models = 0i32;
    for old in 0u8..32 {
        let count = [old, old | 32].iter().filter(|&&a| satisfies(&after, a)).count();
        assert_eq!(count, usize::from(satisfies(&before, old)));
        models += count as i32;
    }
    assert_eq!(models, 7);
    assert_eq!(2 * models - (1 << 3), 6); // original polynomial has three inputs
}
