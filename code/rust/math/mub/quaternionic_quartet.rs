//! Erlwein's four bases in right quaternionic dimension six (v1.3).
//! Write q = a + b j over Q(zeta_12), so j z = conjugate(z) j.
//! The external Lean certificate uses four coordinates over Z[sqrt(3)].

use engine_number_theory::cyclotomic::Cyc12;
use engine_number_theory::rational::ri;
use serde::Serialize;

#[derive(Clone, PartialEq)]
struct Entry {
    a: Cyc12,
    b: Cyc12,
}

impl Entry {
    fn scalar(n: i64) -> Self {
        Self {
            a: Cyc12::one().scale_rat(&ri(n)),
            b: Cyc12::zero(),
        }
    }

    fn norm_squared(&self) -> Cyc12 {
        self.a.mul(&self.a.conj()).add(&self.b.mul(&self.b.conj()))
    }
}

type Column = [Entry; 6];
type Quartet = [[Column; 6]; 4];

fn quartet(use_j: bool) -> Quartet {
    std::array::from_fn(|basis| {
        std::array::from_fn(|column| {
            std::array::from_fn(|row| {
                if basis == 0 {
                    return Entry::scalar(i64::from(row == column));
                }
                let x = row / 2;
                let exponent = x * (column / 2) + (basis - 1) * x * x;
                let odd_row = row % 2 == 1;
                let sign = if odd_row && column % 2 == 1 { -2 } else { 2 };
                let mut phase = Cyc12::zeta12((4 * exponent) as i32).scale_rat(&ri(sign));
                if odd_row && basis == 2 {
                    phase = phase.mul(&Cyc12::i());
                }
                if odd_row && basis == 3 && use_j {
                    Entry {
                        a: Cyc12::zero(),
                        b: phase,
                    }
                } else {
                    Entry {
                        a: phase,
                        b: Cyc12::zero(),
                    }
                }
            })
        })
    })
}

fn gram(left: &Column, right: &Column) -> Entry {
    let mut sum = Entry::scalar(0);
    for (x, y) in left.iter().zip(right) {
        // (conj(a) - b j)(c + d j) in the specified multiplication order.
        let conj_a = x.a.conj();
        let complex_part = conj_a.mul(&y.a).add(&x.b.mul(&y.b.conj()));
        let j_part = conj_a.mul(&y.b).sub(&x.b.mul(&y.a.conj()));
        sum.a = sum.a.add(&complex_part);
        sum.b = sum.b.add(&j_part);
    }
    sum
}

#[derive(Debug, PartialEq, Serialize)]
pub struct QuartetReport {
    pub squared_lengths: [i64; 4],
    pub within_basis_entries: usize,
    pub between_basis_entries: usize,
}

fn verify(bases: &Quartet) -> Result<QuartetReport, String> {
    let lengths = [1, 24, 24, 24];
    let mut within = 0;
    let mut between = 0;
    for (b, basis) in bases.iter().enumerate() {
        for (c, left) in basis.iter().enumerate() {
            for (e, right) in basis.iter().enumerate() {
                let expected = if c == e { lengths[b] } else { 0 };
                if gram(left, right) != Entry::scalar(expected) {
                    return Err(format!(
                        "within-basis Gram mismatch at basis {b}, columns {c}, {e}"
                    ));
                }
                within += 1;
            }
            for (d, other) in bases.iter().enumerate().skip(b + 1) {
                for (e, right) in other.iter().enumerate() {
                    let norm = gram(left, right).norm_squared().scale_rat(&ri(6));
                    if norm.as_rational() != Some(ri(lengths[b] * lengths[d])) {
                        return Err(format!(
                            "unbiasedness mismatch at bases {b}, {d}, columns {c}, {e}"
                        ));
                    }
                    between += 1;
                }
            }
        }
    }
    Ok(QuartetReport {
        squared_lengths: lengths,
        within_basis_entries: within,
        between_basis_entries: between,
    })
}

/// Check the entire unnormalized Gram system. All six cross-basis pairs must pass.
pub fn verify_quaternionic_quartet() -> Result<QuartetReport, String> {
    verify(&quartet(true))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quartet_and_repeated_axis() {
        let report = verify_quaternionic_quartet().unwrap();
        assert_eq!(
            (report.within_basis_entries, report.between_basis_entries),
            (144, 216)
        );
        let repeated = quartet(false);
        assert_eq!(
            gram(&repeated[1][0], &repeated[3][0])
                .norm_squared()
                .as_rational(),
            Some(ri(192))
        );
        assert!(verify(&repeated).is_err());
    }
}
