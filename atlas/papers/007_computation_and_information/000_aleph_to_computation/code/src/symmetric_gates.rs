fn output(table: usize, input: usize) -> bool {
    table & (1 << input) != 0
}

fn commutes(table: usize, arity: usize) -> bool {
    let mask = (1 << arity) - 1;
    (0..=mask).all(|input| output(table, input ^ mask) != output(table, input))
}

fn uses(table: usize, arity: usize, position: usize) -> bool {
    (0..(1 << arity)).any(|input| output(table, input) != output(table, input ^ (1 << position)))
}

#[test]
fn complete_binary_and_ternary_censuses() {
    let binary: Vec<_> = (0..16).filter(|&t| commutes(t, 2)).collect();
    assert_eq!(binary, [3, 5, 10, 12]);
    assert!(binary.iter().all(|&t| (0..2).filter(|&p| uses(t, 2, p)).count() == 1));
    let ternary: Vec<_> = (0..256).filter(|&t| commutes(t, 3)).collect();
    assert_eq!(ternary.len(), 16);
    assert_eq!(ternary.iter().filter(|&&t| (0..3).all(|p| uses(t, 3, p))).count(), 10);
    // A fixed reference of zero selects the lower half of the truth table.
    for rooted in 0..16 {
        let matches: Vec<_> = ternary.iter().filter(|&&t| t & 15 == rooted).collect();
        assert_eq!(matches.len(), 1);
        let lifted = *matches[0];
        for xy in 0..4 {
            assert_eq!(output(lifted, 4 + xy), !output(rooted, xy ^ 3));
        }
    }
}

fn mixed(x: bool, y: bool, z: bool) -> bool {
    x != y || y != z
}

#[test]
fn three_signed_constraints_force_relative_nand() {
    for reference in [false, true] {
        for a in [false, true] {
            for b in [false, true] {
                let valid: Vec<_> = [false, true].into_iter().filter(|&t|
                    mixed(!a, !b, !t) && mixed(reference, a, t) && mixed(reference, b, t)
                ).collect();
                assert_eq!(valid.len(), 1);
                assert_eq!(valid[0] ^ reference, !((a ^ reference) && (b ^ reference)));
            }
        }
    }
}

#[test]
fn every_three_port_projection_matches_the_unconstrained_relation() {
    let mut alone = [0; 3];
    let mut projections = [[false; 8]; 4];
    for boundary in 0..16 {
        let bits = [0, 1, 2, 3].map(|index| boundary & (1 << index) != 0);
        let ways = [false, true].into_iter().filter(|&x|
            mixed(bits[0], bits[1], x) && mixed(bits[2], bits[3], x)
        ).count();
        alone[ways] += 1;
        let conflict = bits[0] == bits[1] && bits[2] == bits[3] && bits[0] != bits[2];
        assert_eq!(ways == 0, conflict);
        if ways > 0 {
            for (omitted, visible) in projections.iter_mut().enumerate() {
                let triple = bits.iter().enumerate().filter(|&(i, _)| i != omitted)
                    .fold(0, |prefix, (_, &bit)| 2 * prefix + usize::from(bit));
                visible[triple] = true;
            }
        }
    }
    assert_eq!(alone, [2, 10, 4]);
    assert!(projections.iter().flatten().all(|&entry| entry));
}
