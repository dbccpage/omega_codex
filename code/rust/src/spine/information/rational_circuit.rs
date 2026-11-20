//! Exact rational-complex gates, computational-basis readout and operator error certificates.
use super::phase_kernels::qi_matrix_cayley::{
    qi_add, qi_from_i64, qi_mul, qi_norm_sq, qi_one, qi_sub, qi_zero, Qi, QiMat,
};
use num_rational::BigRational;
use num_traits::Zero;

/// Bit zero is the least significant computational-basis bit.
#[derive(Clone, Copy)]
pub enum Gate {
    Flip(usize),
    Phase(usize),
    Rotate(usize),
    ControlledFlip { control: usize, target: usize },
}

fn mask(bit: usize, dimension: usize) -> Option<usize> {
    let value = 1usize.checked_shl(bit.try_into().ok()?)?;
    (value < dimension).then_some(value)
}

impl Gate {
    pub fn apply(self, state: &mut [Qi]) -> Option<()> {
        let dimension = state.len();
        if !dimension.is_power_of_two() {
            return None;
        }
        let bit = match self {
            Self::Flip(q) | Self::Phase(q) | Self::Rotate(q) => q,
            Self::ControlledFlip { target, .. } => target,
        };
        let target = mask(bit, dimension)?;
        let control = match self {
            Self::ControlledFlip { control, .. } => {
                let c = mask(control, dimension)?;
                if c == target {
                    return None;
                }
                Some(c)
            }
            _ => None,
        };
        let rational = |a: i32| (BigRational::new(a.into(), 5.into()), BigRational::zero());
        for low in (0..dimension).filter(|i| i & target == 0) {
            let high = low | target;
            match self {
                Self::Flip(_) => state.swap(low, high),
                Self::ControlledFlip { .. } if control.is_some_and(|c| low & c != 0) => {
                    state.swap(low, high)
                }
                Self::ControlledFlip { .. } => {}
                Self::Phase(_) => state[high] = qi_mul(&qi_from_i64(0, 1), &state[high]),
                Self::Rotate(_) => {
                    let a = state[low].clone();
                    let b = &state[high];
                    let u = qi_sub(&qi_mul(&rational(3), &a), &qi_mul(&rational(4), b));
                    let v = qi_add(&qi_mul(&rational(4), &a), &qi_mul(&rational(3), b));
                    state[low] = u;
                    state[high] = v;
                }
            }
        }
        Some(())
    }
}

/// Start in the indicated basis state (all unspecified ancillas are zero).
/// The caller supplies a state buffer of length 2^q; return the exact Born
/// probability of observing one on the selected output wire.
pub fn accept_probability(
    state: &mut [Qi],
    input: usize,
    gates: &[Gate],
    output: usize,
) -> Option<BigRational> {
    let dim = state.len();
    if !dim.is_power_of_two() || input >= dim {
        return None;
    }
    let observed = mask(output, dim)?;
    state.fill(qi_zero());
    state[input] = qi_one();
    for gate in gates {
        gate.apply(state)?;
    }
    Some(
        state
            .iter()
            .enumerate()
            .filter(|(i, _)| i & observed != 0)
            .map(|(_, a)| qi_norm_sq(a))
            .sum(),
    )
}

fn unitary(m: &QiMat, n: usize) -> bool {
    m.n == n
        && m.rows.len() == n
        && m.rows.iter().all(|row| row.len() == n)
        && m.adjoint().mul(m) == QiMat::identity(n)
}

/// For each pair, the squared Frobenius norm bounds squared spectral error.
/// Summing the certified rational local radii bounds the operator norm of the
/// product difference by telescoping. Pairs must act in the same dimension.
pub fn certifies_product_error(
    gates: &[(QiMat, QiMat, BigRational)],
    epsilon: &BigRational,
) -> bool {
    let n = gates.first().map_or(1, |(a, _, _)| a.n);
    if !n.is_power_of_two() || epsilon < &BigRational::zero() {
        return false;
    }
    let mut total = BigRational::zero();
    for (a, b, radius) in gates {
        if radius < &BigRational::zero() || !unitary(a, n) || !unitary(b, n) {
            return false;
        }
        let squared: BigRational = a
            .rows
            .iter()
            .flatten()
            .zip(b.rows.iter().flatten())
            .map(|(u, v)| qi_norm_sq(&qi_sub(u, v)))
            .sum();
        if squared > radius * radius {
            return false;
        }
        total += radius;
    }
    total <= *epsilon
}
