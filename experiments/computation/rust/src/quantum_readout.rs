// Exact finite readouts in the integer scale used by QuantumCircuitBridge.
fn hadamard_pair(values: &mut [i32], bit: usize) {
    let stride = 1 << bit;
    for block in values.chunks_exact_mut(2 * stride) {
        for i in 0..stride {
            let (a, b) = (block[i], block[i + stride]);
            block[i] = a + b;
            block[i + stride] = a - b;
        }
    }
}

// Input |00,1>. The oracle permutes computational basis states (x,b).
fn ancilla_circuit(table: u8) -> [i32; 8] {
    let mut state = [0; 8];
    state[1] = 1;
    for bit in 0..3 {
        hadamard_pair(&mut state, bit);
    }
    for x in 0..4 {
        if table & (1 << x) != 0 {
            state.swap(2 * x, 2 * x + 1);
        }
    }
    for bit in 1..3 {
        hadamard_pair(&mut state, bit);
    }
    state
}

fn phase_amplitude(table: u8, y: u8) -> i32 {
    (0..4).map(|x| {
        let exponent = ((table >> x) & 1) as u32 + (x & y).count_ones();
        if exponent % 2 == 0 { 1 } else { -1 }
    }).sum()
}

#[test]
fn two_query_bits_all_truth_tables() {
    let mut classes = [0; 3];
    for table in 0u8..16 {
        let state = ancilla_circuit(table);
        assert_eq!(state.iter().map(|a| a * a).sum::<i32>(), 32);
        for y in 0u8..4 {
            let a = phase_amplitude(table, y);
            assert_eq!(&state[2 * y as usize..2 * y as usize + 2], &[a, -a]);
        }
        let weight_at_zero = phase_amplitude(table, 0).pow(2);
        match table.count_ones() {
            0 | 4 => { assert_eq!(weight_at_zero, 16); classes[0] += 1; }
            2 => { assert_eq!(weight_at_zero, 0); classes[1] += 1; }
            _ => { assert_eq!(weight_at_zero, 4); classes[2] += 1; }
        }
    }
    assert_eq!(classes, [2, 6, 8]);
}

fn readouts(amplitudes: &[(i32, i32)]) -> (i32, i32, Vec<i32>) {
    let (mut real, mut imag, mut separate) = (0, 0, 0);
    let mut crosses = Vec::new();
    for (i, &(a, b)) in amplitudes.iter().enumerate() {
        real += a;
        imag += b;
        separate += a * a + b * b;
        crosses.extend(amplitudes[..i].iter().map(|&(c, d)| a * c + b * d));
    }
    (real * real + imag * imag, separate, crosses)
}

#[test]
fn interference_and_cancelling_cross_terms() {
    assert_eq!(readouts(&[(1, 0), (-1, 0)]), (0, 2, vec![-1]));
    assert_eq!(readouts(&[(1, 0), (2, 1), (-1, 1)]), (8, 8, vec![2, -1, -1]));
}

#[test]
fn one_site_readout_loses_relative_phase() {
    for sign in [1, -1] {
        let mut joint = [1, 0, 0, sign];
        for i in 0..2 {
            for j in 0..2 {
                let left: i32 = (0..2).map(|k| joint[2*i+k] * joint[2*j+k]).sum();
                let right: i32 = (0..2).map(|k| joint[2*k+i] * joint[2*k+j]).sum();
                let expected = if i == j { 1 } else { 0 };
                assert_eq!((left, right), (expected, expected));
            }
        }
        hadamard_pair(&mut joint, 0);
        hadamard_pair(&mut joint, 1);
        let even = joint[0].pow(2) + joint[3].pow(2);
        let odd = joint[1].pow(2) + joint[2].pow(2);
        assert_eq!((even, odd), if sign == 1 { (8, 0) } else { (0, 8) });
    }
}
