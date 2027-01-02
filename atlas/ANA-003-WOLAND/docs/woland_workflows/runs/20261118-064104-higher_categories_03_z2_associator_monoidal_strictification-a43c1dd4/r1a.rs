fn bit(table: u16, index: u16) -> u16 {
    let shift = u32::try_from(index).expect("shift conversion refused");
    table.checked_shr(shift).expect("bit lookup refused") & 1
}

fn index2(x: u16, y: u16) -> u16 {
    assert!(x <= 1 && y <= 1);
    x.checked_shl(1).expect("two-table index refused") | y
}

fn index3(x: u16, y: u16, z: u16) -> u16 {
    assert!(z <= 1);
    index2(x, y).checked_shl(1).expect("three-table index refused") | z
}

fn at2(g: u16, x: u16, y: u16) -> u16 {
    bit(g, index2(x, y))
}

fn at3(a: u16, x: u16, y: u16, z: u16) -> u16 {
    bit(a, index3(x, y, z))
}

fn pentagon(a: u16) -> bool {
    for w in 0u16..2 {
        for x in 0u16..2 {
            for y in 0u16..2 {
                for z in 0u16..2 {
                    let lhs = at3(a, w ^ x, y, z) ^ at3(a, w, x, y ^ z);
                    let rhs = at3(a, x, y, z)
                        ^ (at3(a, w, x ^ y, z) ^ at3(a, w, x, y));
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn triangle(a: u16) -> bool {
    for x in 0u16..2 {
        for z in 0u16..2 {
            if at3(a, x, 0, z) != 0 {
                return false;
            }
        }
    }
    true
}

fn rebracket(a: u16, g: u16) -> u16 {
    let mut out = 0u16;
    for x in 0u16..2 {
        for y in 0u16..2 {
            for z in 0u16..2 {
                let entry = at3(a, x, y, z)
                    ^ at2(g, y, z)
                    ^ at2(g, x ^ y, z)
                    ^ at2(g, x, y ^ z)
                    ^ at2(g, x, y);
                let shift = u32::try_from(index3(x, y, z))
                    .expect("output index conversion refused");
                out |= entry.checked_shl(shift).expect("output shift refused");
            }
        }
    }
    out
}

fn readout(a: u16) -> u16 {
    at3(a, 1, 1, 1) ^ at3(a, 1, 0, 1)
}

fn bump(n: &mut u32) {
    *n = (*n).checked_add(1).expect("count overflow refused");
}

#[test]
fn fixed_controls() {
    assert!(pentagon(0) && triangle(0));
    assert!(pentagon(128) && triangle(128));
    assert_eq!(readout(0), 0);
    assert_eq!(readout(128), 1);

    assert!(!pentagon(1) && !triangle(1));
    assert!(!pentagon(4) && triangle(4));

    assert_eq!(rebracket(0, 8), 0);
    assert_eq!(rebracket(0, 2), 170);
    assert!(pentagon(170) && !triangle(170));
    assert_eq!(rebracket(170, 2), 0);

    for g in 0u16..16 {
        assert_ne!(rebracket(128, g), 0);
    }
}

#[test]
fn exhaustive_census() {
    let mut tables = 0u32;
    let mut pairs = 0u32;
    let mut coherent_masks = Vec::new();
    let mut both_masks = Vec::new();
    let mut coherent_zero = 0u32;
    let mut coherent_one = 0u32;
    let mut normalized = 0u32;
    let mut both_zero = 0u32;
    let mut both_one = 0u32;

    for a in 0u16..256 {
        bump(&mut tables);
        let p = pentagon(a);
        let t = triangle(a);
        let r = readout(a);

        let b = bit(a, 1);
        let c = bit(a, 4);
        assert_eq!(
            p,
            bit(a, 0) == 0
                && bit(a, 2) == 0
                && bit(a, 3) == b
                && bit(a, 5) == (b ^ c)
                && bit(a, 6) == c
        );

        let mut reaches_strict = false;
        let mut reaches_xyz = false;
        for g in 0u16..16 {
            bump(&mut pairs);
            let next = rebracket(a, g);
            assert_eq!(readout(next), r);
            assert_eq!(pentagon(next), p);
            reaches_strict |= next == 0;
            reaches_xyz |= next == 128;
        }
        assert_eq!(reaches_strict, p && r == 0);
        assert_eq!(reaches_xyz, p && r == 1);

        if p {
            coherent_masks.push(a);
            if reaches_strict {
                bump(&mut coherent_zero);
            } else {
                bump(&mut coherent_one);
            }
        }
        if t {
            bump(&mut normalized);
        }
        if p && t {
            both_masks.push(a);
            if reaches_strict {
                bump(&mut both_zero);
            } else {
                bump(&mut both_one);
            }
        }
    }

    assert_eq!(tables, 256);
    assert_eq!(pairs, 4096);
    assert_eq!(coherent_masks, vec![0, 42, 90, 112, 128, 170, 218, 240]);
    assert_eq!(both_masks, vec![0, 128]);
    assert_eq!((coherent_zero, coherent_one), (4, 4));
    assert_eq!(normalized, 16);
    assert_eq!((both_zero, both_one), (1, 1));
}
