//! Legacy reasoning-trace diagnostics kept separate from the canonical
//! finite obstruction functionals in [`omega_functional::phi1`], [`omega_functional::gamma2`], and
//! [`omega_functional::xi`]. These scalar features do not certify an obstruction class.

use num_traits::{Signed, Zero};
use omega_kernel::Exact;

fn defined(a: &[Exact]) -> Result<(), String> {
    if a.iter().any(|x| x.denom().is_zero()) {
        Err("trace entry has a zero denominator".into())
    } else {
        Ok(())
    }
}

/// Adjacent self-pairing of a finite trace, `sum_i a[i] * a[i + 1]`, exact on ℚ.
///
/// Earlier homology code called this a shift-Xi score. It is not the
/// primal-dual density-distance Xi defined in [`omega_functional::xi`].
pub fn shift_pairing_coherence(a: &[Exact]) -> Result<Exact, String> {
    if a.is_empty() {
        return Err("xi_shift_coherence: empty cochain".into());
    }
    defined(a)?;
    Ok(a.windows(2)
        .fold(Exact::zero(), |acc, pair| acc + &pair[0] * &pair[1]))
}

/// Shift pairing divided by squared trace energy plus `eps`, exact on ℚ.
///
/// This remains a trace-routing feature, not canonical Xi.
pub fn normalized_shift_pairing_coherence(a: &[Exact], eps: &Exact) -> Result<Exact, String> {
    let raw = shift_pairing_coherence(a)?;
    if eps.denom().is_zero() {
        return Err("normalized_shift_pairing_coherence: eps has a zero denominator".into());
    }
    let energy = a.iter().fold(Exact::zero(), |acc, x| acc + x * x) + eps;
    if energy.is_zero() {
        return Err("normalized_shift_pairing_coherence: zero energy plus eps".into());
    }
    Ok(raw / energy)
}

/// Mean absolute adjacent variation of a finite trace, exact on ℚ.
///
/// Earlier homology code called this normalized Gamma2. It does not inspect
/// a coboundary, and is not the closure-defect Gamma2 in [`omega_functional::gamma2`].
pub fn mean_adjacent_variation(a: &[Exact]) -> Result<Exact, String> {
    defined(a)?;
    if a.len() < 2 {
        return Ok(Exact::zero());
    }
    let total = a
        .windows(2)
        .fold(Exact::zero(), |acc, pair| acc + (&pair[1] - &pair[0]).abs());
    Ok(total / Exact::from_integer((a.len() - 1).into()))
}

/// Mean absolute magnitude of interior entropy deltas after excluding one
/// boundary event, when supplied, exact on ℚ. This is a trace feature, not Gamma2.
pub fn interior_delta_magnitude(
    a: &[Exact],
    true_boundary_idx: Option<usize>,
) -> Result<Exact, String> {
    defined(a)?;
    let mut sum = Exact::zero();
    let mut count = 0usize;
    for (i, v) in a.iter().enumerate() {
        if Some(i) != true_boundary_idx {
            sum += v.abs();
            count += 1;
        }
    }
    if count == 0 {
        return Ok(Exact::zero());
    }
    Ok(sum / Exact::from_integer(count.into()))
}

/// Exact coordinate distortion `|a_i - b_i|` between two finite representations.
pub fn coordinate_distortions(a: &[Exact], b: &[Exact]) -> Option<Vec<Exact>> {
    if a.len() != b.len() || defined(a).is_err() || defined(b).is_err() {
        return None;
    }
    Some(a.iter().zip(b).map(|(x, y)| (x - y).abs()).collect())
}

/// Refusals shared by the finite entropy diagnostics. The carried values are
/// display text, not evaluations.
#[derive(Debug, Clone, thiserror::Error)]
pub enum EntropyError {
    #[error("empty distribution")]
    EmptyDistribution,
    #[error("non-finite probability at index {index}")]
    NonFiniteProbability { index: usize },
    #[error("negative probability at index {index}")]
    NegativeProbability { index: usize },
    #[error("probability sum not one")]
    ProbabilitySumNotOne,
    #[error("insufficient history for convergence check")]
    InsufficientHistory,
    #[error("invalid window size: {0}")]
    InvalidWindow(usize),
    #[error("invalid tolerance: {0}")]
    InvalidTolerance(String),
}

// Origin: omega_engine/crates_rs/omega_functional/src/trace_diagnostics.rs
// Claim: urn:omega:crates_rs:omega-functional:trace-diagnostics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Exact (BigRational)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64) -> Exact {
        Exact::from_integer(n.into())
    }

    fn qs(values: &[i64]) -> Vec<Exact> {
        values.iter().map(|v| q(*v)).collect()
    }

    #[test]
    fn shift_pairing_preserves_signed_trace_behavior() {
        assert_eq!(
            shift_pairing_coherence(&[]),
            Err("xi_shift_coherence: empty cochain".into())
        );
        assert_eq!(shift_pairing_coherence(&qs(&[2])), Ok(q(0)));
        assert_eq!(shift_pairing_coherence(&qs(&[1, -2, 3])), Ok(q(-8)));
        assert_eq!(
            normalized_shift_pairing_coherence(&qs(&[1, -2, 3]), &q(0)),
            Ok(omega_kernel::exact(-8, 14))
        );
        assert!(normalized_shift_pairing_coherence(&qs(&[0]), &q(0)).is_err());
    }

    #[test]
    fn adjacent_variation_preserves_trace_length_normalization() {
        assert_eq!(mean_adjacent_variation(&[]), Ok(q(0)));
        assert_eq!(mean_adjacent_variation(&qs(&[7])), Ok(q(0)));
        assert_eq!(mean_adjacent_variation(&qs(&[0, 1, 0])), Ok(q(1)));
        assert_eq!(mean_adjacent_variation(&qs(&[0, 1, 0, 1, 0])), Ok(q(1)));
        assert_eq!(mean_adjacent_variation(&qs(&[5, 5, 5, 5])), Ok(q(0)));
    }

    #[test]
    fn interior_magnitude_excludes_only_declared_boundary() {
        assert_eq!(interior_delta_magnitude(&[], None), Ok(q(0)));
        assert_eq!(interior_delta_magnitude(&qs(&[2]), Some(0)), Ok(q(0)));
        assert_eq!(
            interior_delta_magnitude(&qs(&[1, -9, 3]), Some(1)),
            Ok(q(2))
        );
        assert_eq!(
            interior_delta_magnitude(&qs(&[1, -9, 3]), None),
            Ok(omega_kernel::exact(13, 3))
        );
    }

    #[test]
    fn distortions_are_exact_and_refuse_shape_or_undefined_input() {
        assert_eq!(
            coordinate_distortions(&qs(&[1, -2]), &qs(&[3, 2])),
            Some(qs(&[2, 4]))
        );
        assert_eq!(coordinate_distortions(&qs(&[1]), &qs(&[1, 2])), None);
        let undefined = Exact::new_raw(1.into(), 0.into());
        assert_eq!(coordinate_distortions(&[undefined], &qs(&[1])), None);
    }
}
