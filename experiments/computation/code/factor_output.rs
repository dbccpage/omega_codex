fn factors(mut n: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut trial = 2;
    while trial <= n / trial {
        while n % trial == 0 {
            out.push(trial);
            n /= trial;
        }
        trial += 1;
    }
    if n > 1 {
        out.push(n);
    }
    out
}

fn output_register(bits: usize, factors: &[usize]) -> Vec<bool> {
    let width = bits.max(128);
    let mut wires = vec![false; bits + width * width];
    for (slot, &p) in factors.iter().enumerate() {
        for j in 0..usize::BITS as usize {
            wires[bits + slot * width + j] = p & (1 << j) != 0;
        }
    }
    wires
}

fn read_slots(wires: &[bool], bits: usize) -> Vec<usize> {
    let width = bits.max(128);
    (0..width).map(|slot| {
        let start = bits + slot * width;
        let mut value = 0_usize;
        for (j, &set) in wires[start..start + width].iter().enumerate() {
            if set {
                assert!(j < usize::BITS as usize);
                value |= 1 << j;
            }
        }
        value
    }).collect()
}

#[test]
fn compact_answer_agrees_with_padded_register() {
    for n in 2_usize..=1023 {
        let bits = n.ilog2() as usize + 1;
        let ps = factors(n);
        assert!(ps.len() < bits);
        assert_eq!(ps.iter().product::<usize>(), n);
        assert!(ps.windows(2).all(|pair| pair[0] <= pair[1]));
        assert!(ps.iter().all(|&p| p >= 2 && !(2..p).any(|d| p % d == 0)));
        let mut expected = ps.clone();
        expected.resize(bits.max(128), 0);
        let mut wires = output_register(bits, &ps);
        for (j, wire) in wires.iter_mut().take(bits).enumerate() {
            *wire = n & (1 << j) != 0;
        }
        assert_eq!(read_slots(&wires, bits), expected);
    }
}

#[test]
fn offsets_and_padding() {
    let wires = output_register(5, &[3, 7]);
    let ones: Vec<_> = wires.iter().enumerate().filter(|(_, bit)| **bit).map(|(i, _)| i).collect();
    assert_eq!(ones, [5, 6, 133, 134, 135]);
    assert_eq!(wires.len(), 16_389);
    let mut wrong = wires.clone();
    wrong[5 + 2 * 128] = true;
    assert_eq!(&read_slots(&wrong, 5)[..3], &[3, 7, 1]);
    assert_ne!(read_slots(&wrong, 5), read_slots(&wires, 5));
    for width in [127, 128, 129] {
        let mut expected = vec![0; width.max(128)];
        expected[0] = 2;
        assert_eq!(read_slots(&output_register(width, &[2]), width), expected);
    }
}
