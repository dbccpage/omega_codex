const BS: [u32; 2] = [0, 1];
const XYZ: u8 = 0x80;

fn append(i: u32, b: u32) -> u32 {
    assert!(b <= 1);
    i.checked_mul(2).expect("index overflow")
        .checked_add(b).expect("index overflow")
}

fn key(x: u32, y: u32, z: u32) -> u32 {
    append(append(x, y), z)
}

fn bit(m: u8, i: u32) -> u8 {
    m.checked_shr(i).expect("invalid bit index") & 1
}

fn a3(a: u8, x: u32, y: u32, z: u32) -> u8 {
    bit(a, key(x, y, z))
}

fn a2(g: u8, x: u32, y: u32) -> u8 {
    bit(g, append(x, y))
}

fn pentagon(a: u8) -> bool {
    for w in BS {
        for x in BS {
            for y in BS {
                for z in BS {
                    let l = a3(a, w ^ x, y, z) ^ a3(a, w, x, y ^ z);
                    let r = a3(a, x, y, z) ^ (a3(a, w, x ^ y, z) ^ a3(a, w, x, y));
                    if l != r {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn triangle(a: u8) -> bool {
    for x in BS {
        for z in BS {
            if a3(a, x, 0, z) != 0 {
                return false;
            }
        }
    }
    true
}

fn readout(a: u8) -> u8 {
    a3(a, 1, 1, 1) ^ a3(a, 1, 0, 1)
}

fn move_by(a: u8, g: u8) -> u8 {
    let mut out = 0u8;
    for x in BS {
        for y in BS {
            for z in BS {
                let v = a3(a, x, y, z) ^ a2(g, y, z) ^ a2(g, x ^ y, z)
                    ^ a2(g, x, y ^ z) ^ a2(g, x, y);
                out |= v.checked_shl(key(x, y, z)).expect("invalid bit index");
            }
        }
    }
    out
}

fn bump(n: &mut u16) {
    *n = (*n).checked_add(1).expect("count overflow");
}

#[test]
fn checked_controls() {
    assert!(pentagon(0) && triangle(0));
    assert!(pentagon(XYZ) && triangle(XYZ));
    assert_eq!((readout(0), readout(XYZ)), (0, 1));
    assert!(!pentagon(1) && !triangle(1));
    assert!(!pentagon(4) && triangle(4));
    assert_eq!(move_by(0, 2), 0xaa);
    assert_eq!(move_by(0xaa, 2), 0);
    assert!(pentagon(0xaa) && !triangle(0xaa));
}

#[test]
fn checked_census() {
    let mut tables = 0u16;
    let mut pairs = 0u16;
    let mut coherent = Vec::new();
    let mut both = Vec::new();
    let mut nt = 0u16;
    let mut p_by_bit = [0u16; 2];
    let mut both_by_bit = [0u16; 2];

    for code in 0u16..=255 {
        let a = u8::try_from(code).expect("table conversion refused");
        bump(&mut tables);
        let p = pentagon(a);
        let t = triangle(a);
        let r = readout(a);
        let i = usize::try_from(r).expect("index conversion refused");
        let mut to_strict = false;
        let mut to_xyz = false;
        for g in 0u8..16 {
            bump(&mut pairs);
            let m = move_by(a, g);
            assert_eq!(readout(m), r);
            assert_eq!(pentagon(m), p);
            assert_eq!(move_by(m, g), a);
            to_strict |= m == 0;
            to_xyz |= m == XYZ;
        }
        assert_eq!(to_strict, p && r == 0);
        assert_eq!(to_xyz, p && r == 1);
        if p {
            coherent.push(a);
            bump(&mut p_by_bit[i]);
        }
        if t {
            bump(&mut nt);
        }
        if p && t {
            both.push(a);
            bump(&mut both_by_bit[i]);
        }
    }
    assert_eq!((tables, pairs), (256, 4096));
    assert_eq!(coherent, vec![0, 42, 90, 112, 128, 170, 218, 240]);
    assert_eq!(nt, 16);
    assert_eq!(both, vec![0, XYZ]);
    assert_eq!(p_by_bit, [4, 4]);
    assert_eq!(both_by_bit, [1, 1]);
}
