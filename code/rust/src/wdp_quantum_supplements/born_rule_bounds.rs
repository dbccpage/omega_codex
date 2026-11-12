//! Born probability differences against the trace distance, and the quadratic and
//! quartic amplitude readouts side by side.
//!
//! Port of `code/python/src/wdp/quantum_supplements/born_rule_bounds.py`.
//!
//! [`evaluate_born_difference`] reports whether `|Tr(E rho) - Tr(E sigma)| <=
//! 1/2 ||rho - sigma||_1` holds for the given matrices. As in the Python, it checks
//! only that the three are Hermitian and of one size; the inequality is a theorem for
//! states with `0 <= E <= I`, and that is not checked. `||rho - sigma||_1` uses the
//! spectrum scope of [`super::trace_norm_inequalities::hermitian_rational_spectrum`].
//!
//! In [`verify_readout_nonselection`] the normalised quadratic readout is `S / S`, so
//! `r2_value = 1` by construction. The quartic value is `sum |z|^4 / S^2`; the witness
//! records whether it differs from 1 on these amplitudes.

use num_traits::{One, Signed, Zero};

use super::core::{refuse, square, Gq, Outcome, RefusalCode, Q};
use super::linalg_utils::{gmat_is_hermitian, gmat_sub, trace_product_re};
use super::trace_norm_inequalities::schatten_1_norm_hermitian;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BornDifferenceReport {
    pub prob_rho: Q,
    pub prob_sigma: Q,
    pub diff: Q,
    pub trace_distance_bound: Q,
    pub satisfies_bound: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonselectionWitness {
    pub amplitudes: Vec<Gq>,
    pub r2_value: Q,
    pub r4_value: Q,
    pub is_r2_unit: bool,
    pub r4_differs: bool,
}

pub fn evaluate_born_difference(
    rho: &[Vec<Gq>],
    sigma: &[Vec<Gq>],
    effect: &[Vec<Gq>],
) -> Outcome<BornDifferenceReport> {
    let n = square(rho, "rho")?;
    if square(sigma, "sigma")? != n || square(effect, "effect")? != n {
        return refuse(RefusalCode::InvalidInput, "rho, sigma and effect must share one dimension");
    }
    if !(gmat_is_hermitian(rho) && gmat_is_hermitian(sigma) && gmat_is_hermitian(effect)) {
        return refuse(RefusalCode::InvalidInput, "States and effect must be Hermitian");
    }
    let prob_rho = trace_product_re(effect, rho)?;
    let prob_sigma = trace_product_re(effect, sigma)?;
    let diff = (&prob_rho - &prob_sigma).abs();
    let trace_distance_bound =
        schatten_1_norm_hermitian(&gmat_sub(rho, sigma)?)? / Q::from_integer(2.into());
    Ok(BornDifferenceReport {
        satisfies_bound: diff <= trace_distance_bound,
        prob_rho,
        prob_sigma,
        diff,
        trace_distance_bound,
    })
}

pub fn verify_readout_nonselection(amplitudes: &[Gq]) -> Outcome<NonselectionWitness> {
    if amplitudes.is_empty() {
        return refuse(RefusalCode::InvalidInput, "Amplitudes cannot be empty");
    }
    let sum_sq: Q = amplitudes.iter().map(Gq::norm_sq).sum();
    if sum_sq.is_zero() {
        return refuse(RefusalCode::InvalidInput, "Total norm square cannot be zero");
    }
    let r2_value = &sum_sq / &sum_sq;
    let sum_quartic: Q = amplitudes.iter().map(|a| a.norm_sq() * a.norm_sq()).sum();
    let r4_value = sum_quartic / (&sum_sq * &sum_sq);
    Ok(NonselectionWitness {
        amplitudes: amplitudes.to_vec(),
        is_r2_unit: r2_value.is_one(),
        r4_differs: r4_value != r2_value,
        r2_value,
        r4_value,
    })
}
