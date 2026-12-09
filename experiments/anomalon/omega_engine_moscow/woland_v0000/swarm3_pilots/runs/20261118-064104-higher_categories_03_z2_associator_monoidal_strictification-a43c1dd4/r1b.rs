const BITS: [u32; 2] = [0, 1];
const XYZ: u8 = 0x80;

fn append_bit(prefix: u32, b: u32) -> u32 {
    assert!(b <= 1);
    prefix.checked_mul(2).expect("index overflow")
        .checked_add(b).expect("index overflow")
}

fn key3(x: u32, y: u32, z: u32) -> u32 {
    append_bit(append_bit(x, y), z)
}

fn at(mask: u8, index: u32) -> u8 {
    mask.checked_shr(index).expect("index outside mask") & 1
}

fn t(a: u8, x: u32, y: u32, z: u32) -> u8 {
    at(a, key3(x, y, z))
}

fn gbit(g: u8, x: u32, y: u32) -> u8 {
    at(g, append_bit(x, y))
}

fn pentagon(a: u8) -> bool {
    for w in BITS {
        for x in BITS {
            for y in BITS {
                for z in BITS {
                    let lhs = t(a, w ^ x, y, z) ^ t(a, w, x, y ^ z);
                    let rhs = t(a, x, y, z) ^ t(a, w, x ^ y, z) ^ t(a, w, x, y);
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn triangle(a: u8) -> bool {
    for x in BITS {
        for z in BITS {
            if t(a, x, 0, z) != 0 {
                return false;
            }
        }
    }
    true
}

fn readout(a: u8) -> u8 {
    t(a, 1, 1, 1) ^ t(a, 1, 0, 1)
}

fn rebracket(a: u8, g: u8) -> u8 {
    let mut out = 0u8;
    for x in BITS {
        for y in BITS {
            for z in BITS {
                let v = t(a, x, y, z) ^ gbit(g, y, z) ^ gbit(g, x ^ y, z)
                    ^ gbit(g, x, y ^ z) ^ gbit(g, x, y);
                out |= v.checked_shl(key3(x, y, z)).expect("index outside mask");
            }
        }
    }
    out
}

fn inc(n: &mut u16) {
    *n = (*n).checked_add(1).expect("count overflow");
}

#[test]
fn controls() {
    assert!(triangle(0) && pentagon(0));
    assert!(triangle(XYZ) && pentagon(XYZ));
    assert_eq!((readout(0), readout(XYZ)), (0, 1));
    assert!(triangle(0x04) && !pentagon(0x04));
    assert_eq!(rebracket(0, 0x02), 0xaa);
    assert!(pentagon(0xaa) && !triangle(0xaa));
}

#[test]
fn exact_census() {
    let mut tables = 0u16;
    let mut pairs = 0u16;
    let mut np = 0u16;
    let mut nt = 0u16;
    let mut nboth = 0u16;
    let mut coherent_by_readout = [0u16; 2];
    let mut both_by_readout = [0u16; 2];

    for code in 0u16..=255 {
        let a = u8::try_from(code).expect("not a table");
        inc(&mut tables);
        let p = pentagon(a);
        let tr = triangle(a);
        let r = readout(a);
        let i = usize::try_from(r).expect("not an index");
        let mut reaches_zero = false;
        let mut reaches_xyz = false;

        for g in 0u8..16 {
            inc(&mut pairs);
            let moved = rebracket(a, g);
            assert_eq!(readout(moved), r);
            assert_eq!(pentagon(moved), p);
            assert_eq!(rebracket(moved, g), a);
            reaches_zero |= moved == 0;
            reaches_xyz |= moved == XYZ;
        }
        assert_eq!(reaches_zero, p && r == 0);
        assert_eq!(reaches_xyz, p && r == 1);
        if p {
            inc(&mut np);
            inc(&mut coherent_by_readout[i]);
        }
        if tr {
            inc(&mut nt);
        }
        if p && tr {
            inc(&mut nboth);
            inc(&mut both_by_readout[i]);
        }
    }
    assert_eq!((tables, pairs), (256, 4096));
    assert_eq!((np, nt, nboth), (8, 16, 2));
    assert_eq!(coherent_by_readout, [4, 4]);
    assert_eq!(both_by_readout, [1, 1]);
}
