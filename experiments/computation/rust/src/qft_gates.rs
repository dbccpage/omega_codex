use std::env;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Gate {
    Hadamard(usize),
    Phase {
        control: usize,
        target: usize,
        log_power: usize,
    },
    Swap(usize, usize),
}

/// Emit the unnormalized positive-sign DFT in the execution order of the Lean compiler.
/// A phase's power of the primitive root is 2^log_power. No state vector is allocated.
pub fn gates(width: usize) -> impl Iterator<Item = Gate> {
    let stages = (0..width).rev().flat_map(move |target| {
        let phases = (0..target).map(move |control| Gate::Phase {
            control,
            target,
            log_power: width - 1 - target + control,
        });
        std::iter::once(Gate::Hadamard(target)).chain(phases)
    });
    stages.chain((0..width / 2).map(move |i| Gate::Swap(i, width - 1 - i)))
}

fn main() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let width = args
        .next()
        .ok_or("expected one nonnegative width")?
        .parse()
        .map_err(|_| "invalid width")?;
    if args.next().is_some() {
        return Err("expected one width".into());
    }
    for gate in gates(width) {
        match gate {
            Gate::Hadamard(q) => println!("H {q}"),
            Gate::Phase {
                control,
                target,
                log_power,
            } => println!("P {control} {target} {log_power}"),
            Gate::Swap(a, b) => println!("S {a} {b}"),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // A test amplitude has integer coefficients modulo x^(N/2)+1.
    // All replays in this module have 2 <= N <= 64.
    type State = Vec<Vec<i64>>;

    fn root(dimension: usize, exponent: usize) -> Vec<i64> {
        let half = dimension / 2;
        let mut coefficients = vec![0; half];
        coefficients[exponent % half] = if exponent % dimension < half { 1 } else { -1 };
        coefficients
    }

    fn step(state: &mut State, gate: Gate) {
        match gate {
            Gate::Hadamard(q) => {
                let bit = 1 << q;
                for low in 0..state.len() {
                    if low & bit != 0 {
                        continue;
                    }
                    let high = low | bit;
                    for i in 0..state[low].len() {
                        let (a, b) = (state[low][i], state[high][i]);
                        state[low][i] = a + b;
                        state[high][i] = a - b;
                    }
                }
            }
            Gate::Phase {
                control,
                target,
                log_power,
            } => {
                let required = (1 << control) | (1 << target);
                let shift = 1usize << log_power;
                for (word, amplitude) in state.iter_mut().enumerate() {
                    if word & required != required {
                        continue;
                    }
                    let half = amplitude.len();
                    let mut next = vec![0; half];
                    for (i, &c) in amplitude.iter().enumerate() {
                        let j = i + shift;
                        next[j % half] = if j / half % 2 == 0 { c } else { -c };
                    }
                    *amplitude = next;
                }
            }
            Gate::Swap(a, b) => {
                for word in 0..state.len() {
                    if (word >> a) & 1 == 0 && (word >> b) & 1 != 0 {
                        state.swap(word, word ^ (1 << a) ^ (1 << b));
                    }
                }
            }
        }
    }

    fn input(width: usize, support: impl IntoIterator<Item = usize>) -> State {
        assert!((1..=6).contains(&width));
        let dimension = 1 << width;
        let mut state = vec![vec![0; dimension / 2]; dimension];
        for k in support {
            state[k][0] += 1;
        }
        state
    }

    #[test]
    fn every_column_matches_positive_dft() {
        for width in 1..=6 {
            let size = 1 << width;
            for k in 0..size {
                let mut state = input(width, [k]);
                for g in gates(width) {
                    step(&mut state, g);
                }
                for (j, amp) in state.iter().enumerate() {
                    assert_eq!(
                        *amp,
                        root(size, j * k),
                        "width {width}, row {j}, column {k}"
                    );
                }
            }
        }
    }

    #[test]
    fn every_divisor_comb_has_exact_peaks_and_zeros() {
        for width in 1..=6 {
            let size = 1 << width;
            for power in 0..=width {
                let period = 1 << power;
                let count = size / period;
                for offset in 0..period {
                    let mut state = input(width, (offset..size).step_by(period));
                    for g in gates(width) {
                        step(&mut state, g);
                    }
                    for (k, amp) in state.iter().enumerate() {
                        let factor = if k % count == 0 { count as i64 } else { 0 };
                        let expected: Vec<_> =
                            root(size, k * offset).iter().map(|c| c * factor).collect();
                        assert_eq!(
                            *amp, expected,
                            "width {width}, period {period}, offset {offset}, row {k}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn coordinate_and_phase_errors_change_the_matrix() {
        for width in 2..=6 {
            let size = 1 << width;
            let program: Vec<_> = gates(width).collect();
            let mut reversed_qubits = input(width, [1]);
            for &g in &program {
                if !matches!(g, Gate::Swap(_, _)) {
                    step(&mut reversed_qubits, g);
                }
            }
            assert_eq!(reversed_qubits[1], root(size, size / 2));
            assert_ne!(reversed_qubits[1], root(size, 1));

            let mut missing_phase = input(width, [1]);
            for &g in &program {
                if !matches!(g, Gate::Phase { log_power: 0, .. }) {
                    step(&mut missing_phase, g);
                }
            }
            assert_eq!(missing_phase[1], root(size, 0));
            assert_ne!(missing_phase[1], root(size, 1));
        }
    }

    #[test]
    fn literal_and_compact_phase_counts() {
        for width in 0usize..=100 {
            let mut count = 0;
            let mut bits = 0;
            for gate in gates(width) {
                count += 1;
                if let Gate::Phase { log_power, .. } = gate {
                    bits += log_power + 1;
                }
            }
            assert_eq!(count, width * (width + 1) / 2 + width / 2);
            assert_eq!(bits, (1..width).map(|j| j * j).sum::<usize>());
        }
        assert_eq!(
            gates(usize::MAX).take(2).collect::<Vec<_>>(),
            vec![
                Gate::Hadamard(usize::MAX - 1),
                Gate::Phase {
                    control: 0,
                    target: usize::MAX - 1,
                    log_power: 0
                }
            ]
        );
    }
}
