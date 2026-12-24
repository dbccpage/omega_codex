use rh_kernels::dirichlet::{CharacterError, DirichletCharacter};

fn is_unit(a: usize, n: usize) -> bool {
    // All calls are on n <= 12. Trial division is independent of the library's GCD.
    !(2..=n).any(|factor| a % factor == 0 && n % factor == 0)
}

fn sign_characters(n: usize) -> Vec<Vec<i8>> {
    let units: Vec<_> = (0..n).filter(|&a| is_unit(a, n)).collect();
    let mut characters = Vec::new();
    for mask in 0..1usize << units.len() {
        let mut table = vec![0; n];
        for (bit, &residue) in units.iter().enumerate() {
            table[residue] = if mask & (1 << bit) == 0 { 1 } else { -1 };
        }
        if (0..n).all(|a| (0..n).all(|b| table[a] * table[b] == table[a * b % n])) {
            characters.push(table);
        }
    }
    characters
}

fn exponent(sign: i8) -> Option<u32> {
    match sign {
        1 => Some(0),
        -1 => Some(1),
        0 => None,
        _ => unreachable!(),
    }
}

#[test]
fn primitive_descent_agrees_with_exhaustive_induction_of_small_real_characters() {
    let all: Vec<_> = (1..=12).map(sign_characters).collect();
    assert_eq!(
        all.iter().map(Vec::len).collect::<Vec<_>>(),
        [1, 1, 2, 2, 2, 2, 2, 4, 2, 2, 2, 4]
    );
    for (index, chars) in all.iter().enumerate() {
        let n = index + 1;
        for target in chars {
            let input =
                DirichletCharacter::new(2, target.iter().copied().map(exponent).collect()).unwrap();
            let primitive = input.primitive_character();
            let (conductor, witness) = (1..=n)
                .filter(|d| n % d == 0)
                .find_map(|d| {
                    all[d - 1]
                        .iter()
                        .find(|source| (0..n).all(|a| !is_unit(a, n) || source[a % d] == target[a]))
                        .map(|source| (d, source))
                })
                .unwrap();
            assert_eq!(primitive.modulus(), conductor);
            for (a, &sign) in witness.iter().enumerate() {
                assert_eq!(primitive.value(a), exponent(sign));
            }
            for (a, &sign) in target.iter().enumerate() {
                assert_eq!(primitive.induced_value(n, a).unwrap(), exponent(sign));
            }
        }
    }
}

#[test]
fn induction_on_nonunits_and_large_root_orders() {
    let quartic =
        DirichletCharacter::new(4, vec![None, Some(0), Some(1), Some(3), Some(2)]).unwrap();
    assert_eq!(quartic.primitive_character(), quartic);
    assert_eq!(quartic.induced_value(15, 3).unwrap(), None);
    assert_eq!(quartic.value(3), Some(3));
    assert_eq!(quartic.induced_value(15, 17).unwrap(), Some(1));

    // The sum of two canonical exponents may exceed u32::MAX before reduction.
    let k = u32::MAX / 3;
    let cubic = DirichletCharacter::new(
        u32::MAX,
        vec![
            None,
            Some(0),
            Some(2 * k),
            Some(k),
            Some(k),
            Some(2 * k),
            Some(0),
        ],
    )
    .unwrap();
    assert_eq!(cubic.primitive_character(), cubic);
}

#[test]
fn invalid_tables_and_levels_fail() {
    assert_eq!(
        DirichletCharacter::new(2, vec![]),
        Err(CharacterError::ZeroModulus)
    );
    assert_eq!(
        DirichletCharacter::new(0, vec![Some(0)]),
        Err(CharacterError::ZeroRootOrder)
    );
    assert!(matches!(
        DirichletCharacter::new(2, vec![Some(0), Some(0)]),
        Err(CharacterError::InvalidSupport { .. })
    ));
    assert!(matches!(
        DirichletCharacter::new(2, vec![None, Some(2)]),
        Err(CharacterError::ExponentOutOfRange { .. })
    ));
    assert!(matches!(
        DirichletCharacter::new(2, vec![None, Some(1)]),
        Err(CharacterError::NotMultiplicative { .. })
    ));
    let chi = DirichletCharacter::new(2, vec![None, Some(0)]).unwrap();
    for level in [0, 1, 3] {
        assert!(matches!(
            chi.induced_value(level, 1),
            Err(CharacterError::IncompatibleLevel { .. })
        ));
    }
}
