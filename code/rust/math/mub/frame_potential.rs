//! Order-2 frame potential of one complex candidate quartet in dimension six.
//!
//! The ensemble uses the standard identity basis. The Fourier, chirped Fourier
//! and Tao phase matrices are divided by `sqrt(6)`. The chirped entry in row r,
//! column j is `ζ₆^(r*j + 2*r²)/sqrt(6)`. The calculation follows the
//! native census in `native/mub6_frame_potential.rs` and uses the same
//! cyclotomic arithmetic. A positive defect on this ensemble does not establish
//! that no mutually unbiased quartet exists.

use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::rational::{ri, Rational};
use num_rational::BigRational;
use num_traits::{One, Zero};

const DIMENSION: usize = 6;
const BASIS_COUNT: usize = 4;
const TAO_PHASES: [[i64; DIMENSION]; DIMENSION] = [
    [0, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 2, 2],
    [0, 1, 0, 2, 2, 1],
    [0, 1, 2, 0, 1, 2],
    [0, 2, 2, 1, 0, 1],
    [0, 2, 1, 2, 1, 0],
];

type Vector = [Cyc24; DIMENSION];
type Basis = [Vector; DIMENSION];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameCheckOptions {
    /// Replace Tao's basis by a second copy of the Fourier basis.
    pub repeat_fourier_basis: bool,
    /// Add 1 to the first identity-basis coordinate.
    pub alter_identity_entry: bool,
    /// Ask the checker to read the defect as a proof that no quartet exists.
    pub treat_defect_as_nonexistence: bool,
}

impl Default for FrameCheckOptions {
    fn default() -> Self {
        Self {
            repeat_fourier_basis: false,
            alter_identity_entry: false,
            treat_defect_as_nonexistence: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FramePotentialReport {
    pub total: String,
    pub ideal: String,
    pub defect: String,
    pub welch_bound: String,
    pub welch_bound_satisfied: bool,
    pub bases_orthonormal: bool,
    pub nonexistence_established: bool,
    pub accepted: bool,
}

pub fn certify_frame_potential(
    options: FrameCheckOptions,
) -> Result<FramePotentialReport, String> {
    let mut bases = [
        identity_basis(),
        fourier_basis(0),
        fourier_basis(2),
        tao_basis(),
    ];
    if options.alter_identity_entry {
        bases[0][0][0] = bases[0][0][0].add(&Cyc24::one());
    }
    if options.repeat_fourier_basis {
        bases[3] = bases[1].clone();
    }
    let orthonormal = bases_are_orthonormal(&bases)?;
    let total = total_potential(&bases)?;
    let ideal = BigRational::from_integer((BASIS_COUNT * (DIMENSION + BASIS_COUNT - 1)).into());
    let welch = BigRational::new(
        (2 * 24 * 24).into(),
        (DIMENSION * (DIMENSION + 1)).into(),
    );
    let defect = &total - &ideal;
    let welch_bound_satisfied = total >= welch;
    let nonexistence_established = false;
    let clean = !options.repeat_fourier_basis
        && !options.alter_identity_entry
        && !options.treat_defect_as_nonexistence;
    let accepted = clean
        && orthonormal
        && welch_bound_satisfied
        && !nonexistence_established
        && total == BigRational::from_integer(45.into())
        && ideal == BigRational::from_integer(36.into())
        && defect == BigRational::from_integer(9.into());
    Ok(FramePotentialReport {
        total: show_rational(&total),
        ideal: show_rational(&ideal),
        defect: show_rational(&defect),
        welch_bound: show_rational(&welch),
        welch_bound_satisfied,
        bases_orthonormal: orthonormal,
        nonexistence_established,
        accepted,
    })
}

fn show_rational(value: &BigRational) -> String {
    if value.denom().is_one() {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

fn inv_sqrt6() -> Cyc24 {
    Cyc24::sqrt2()
        .mul(&Cyc24::sqrt3())
        .mul(&Cyc24::rat(ri(1) / ri(6)))
}

fn omega6(exp: i64) -> Cyc24 {
    Cyc24::zeta24((4 * exp.rem_euclid(6)).rem_euclid(24) as i32)
}

fn omega3(exp: i64) -> Cyc24 {
    Cyc24::zeta24((8 * exp.rem_euclid(3)).rem_euclid(24) as i32)
}

fn identity_basis() -> Basis {
    std::array::from_fn(|column| {
        let mut vector = std::array::from_fn(|_| Cyc24::zero());
        vector[column] = Cyc24::one();
        vector
    })
}

fn fourier_basis(chirp: i64) -> Basis {
    let scale = inv_sqrt6();
    std::array::from_fn(|column| {
        std::array::from_fn(|row| {
            let exponent = (row * column) as i64 + chirp * (row * row) as i64;
            omega6(exponent).mul(&scale)
        })
    })
}

fn tao_basis() -> Basis {
    let scale = inv_sqrt6();
    std::array::from_fn(|column| {
        std::array::from_fn(|row| omega3(TAO_PHASES[row][column]).mul(&scale))
    })
}

fn inner(left: &Vector, right: &Vector) -> Cyc24 {
    let mut sum = Cyc24::zero();
    for index in 0..DIMENSION {
        sum = sum.add(&left[index].conj().mul(&right[index]));
    }
    sum
}

fn rational_part(value: &Cyc24) -> Result<Rational, String> {
    if value.a[1..].iter().all(|coefficient| coefficient.is_zero()) {
        Ok(value.a[0].clone())
    } else {
        Err("a frame-potential entry left the rationals".to_string())
    }
}

fn fourth_power(left: &Vector, right: &Vector) -> Result<Rational, String> {
    let product = inner(left, right);
    let modulus_squared = rational_part(&product.mul(&product.conj()))?;
    Ok(&modulus_squared * &modulus_squared)
}

fn bases_are_orthonormal(bases: &[Basis; BASIS_COUNT]) -> Result<bool, String> {
    for basis in bases {
        for (left_index, left) in basis.iter().enumerate() {
            for (right_index, right) in basis.iter().enumerate() {
                let modulus_squared = rational_part(&{
                    let product = inner(left, right);
                    product.mul(&product.conj())
                })?;
                let expected = if left_index == right_index {
                    Rational::one()
                } else {
                    Rational::zero()
                };
                if modulus_squared != expected {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

fn total_potential(bases: &[Basis; BASIS_COUNT]) -> Result<Rational, String> {
    let mut total = Rational::zero();
    for left_basis in bases {
        for right_basis in bases {
            for left in left_basis {
                for right in right_basis {
                    total += fourth_power(left, right)?;
                }
            }
        }
    }
    Ok(total)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_quartet_has_potential_45_and_does_not_prove_nonexistence() {
        let report = certify_frame_potential(FrameCheckOptions::default()).expect("census");
        assert!(report.accepted);
        assert_eq!(report.total, "45");
        assert_eq!(report.ideal, "36");
        assert_eq!(report.defect, "9");
        assert_eq!(report.welch_bound, "192/7");
        assert!(report.welch_bound_satisfied);
        assert!(report.bases_orthonormal);
        assert!(!report.nonexistence_established);
        let native_bases =
            crate::native::exact::mub6_frame_potential::canonical_candidate_bases();
        let native_total =
            crate::native::exact::mub6_frame_potential::compute_total_frame_potential(
                &native_bases,
            );
        assert_eq!(native_total, BigRational::from_integer(45.into()));
    }

    #[test]
    fn a_repeated_basis_or_a_nonexistence_reading_is_rejected() {
        let repeated = certify_frame_potential(FrameCheckOptions {
            repeat_fourier_basis: true,
            ..FrameCheckOptions::default()
        })
        .expect("repeated basis");
        assert!(!repeated.accepted);
        assert_eq!(repeated.total, "50");

        let altered = certify_frame_potential(FrameCheckOptions {
            alter_identity_entry: true,
            ..FrameCheckOptions::default()
        })
        .expect("altered entry");
        assert!(!altered.accepted);
        assert!(!altered.bases_orthonormal);
        assert_eq!(altered.total, "315");

        let overread = certify_frame_potential(FrameCheckOptions {
            treat_defect_as_nonexistence: true,
            ..FrameCheckOptions::default()
        })
        .expect("overread");
        assert!(!overread.accepted);
        assert_eq!(overread.total, "45");
        assert_eq!(overread.defect, "9");
        assert!(!overread.nonexistence_established);
    }
}
