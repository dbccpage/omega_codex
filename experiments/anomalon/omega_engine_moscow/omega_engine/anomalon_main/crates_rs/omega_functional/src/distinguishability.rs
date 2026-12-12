//! Exact trace-distance diagnostics on admitted Gaussian-rational states.
//!
//! Admission is exact: Hermitian symmetry, trace exactly one, and every
//! eigenvalue nonnegative, decided on the exact spectrum of
//! [`crate::quantum_gaps::exact_hermitian_spectrum`]. The trace distance is
//! half the sum of absolute eigenvalues of the difference, as a rational point
//! when every eigenvalue is rational and otherwise a rational enclosure no
//! wider than the spectrum policy allows. No floating-point value is computed.
//! This is not a primary obstruction score, actor licensing or a workload verdict.

use crate::quantum_gaps::{
    exact_hermitian_spectrum, ExactHermitianSpectrum, ExactSpectrumPolicy, SpectrumError,
};
use num_traits::Zero;
use omega_kernel::interval::Interval;
use omega_kernel::Exact;
use omega_number_theory::cyclotomic::GaussianRat;
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DistinguishabilityError {
    #[error("DIST_SPECTRUM_{phase}: {error}")]
    Spectrum {
        phase: &'static str,
        error: SpectrumError,
    },
    #[error("DIST_TRACE_MISMATCH: {observed}")]
    TraceMismatch { observed: Exact },
    #[error("DIST_NEGATIVE_EIGENVALUE: level {level}")]
    NegativeEigenvalue { level: usize },
    #[error("DIST_EMPTY_VECTOR")]
    EmptyVector,
    #[error("DIST_VECTOR_DIMENSION: {actual} exceeds {limit}")]
    VectorDimension { actual: usize, limit: usize },
    #[error("DIST_UNDEFINED_VECTOR: index {index}")]
    NonFiniteVector { index: usize },
    #[error("DIST_VECTOR_NORM_MISMATCH: {observed}")]
    VectorNormMismatch { observed: Exact },
    #[error("DIST_POLICY_BINDING: {side}")]
    PolicyBinding { side: &'static str },
    #[error("DIST_DIMENSION_BINDING: {left} versus {right}")]
    DimensionBinding { left: usize, right: usize },
}

/// Immutable exact policy: the spectrum bound and enclosure width.
///
/// ~~~compile_fail
/// use omega_functional::distinguishability::DistinguishabilityPolicy;
/// let forged: DistinguishabilityPolicy = serde_json::from_str("{}").unwrap();
/// ~~~
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DistinguishabilityPolicy {
    spectrum: ExactSpectrumPolicy,
}

impl DistinguishabilityPolicy {
    pub fn new(spectrum: ExactSpectrumPolicy) -> Self {
        Self { spectrum }
    }
    pub fn spectrum(&self) -> &ExactSpectrumPolicy {
        &self.spectrum
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DistinguishabilityAuthorityEffect {
    None,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
enum DensityOrigin {
    Matrix,
    PureVector { vector: Vec<GaussianRat> },
}

/// Exactly admitted density: Hermitian, trace one, positive semidefinite.
/// The original matrix or vector is retained, not normalized. No mutable
/// getter or unchecked deserialization can change an admitted input.
///
/// ~~~compile_fail
/// use omega_functional::distinguishability::DensityAdmission;
/// let forged: DensityAdmission = serde_json::from_str("{}").unwrap();
/// ~~~
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DensityAdmission {
    policy: DistinguishabilityPolicy,
    spectrum: ExactHermitianSpectrum,
    origin: DensityOrigin,
}

impl DensityAdmission {
    pub fn policy(&self) -> &DistinguishabilityPolicy {
        &self.policy
    }
    pub fn spectrum(&self) -> &ExactHermitianSpectrum {
        &self.spectrum
    }
    pub fn matrix(&self) -> &[Vec<GaussianRat>] {
        self.spectrum.matrix()
    }
    pub fn original_vector(&self) -> Option<&[GaussianRat]> {
        match &self.origin {
            DensityOrigin::Matrix => None,
            DensityOrigin::PureVector { vector } => Some(vector),
        }
    }
}

/// Half the sum of absolute eigenvalues of the full Hermitian difference.
/// Every contribution and both original admissions remain independently visible.
/// No overlap clamping, probability interpretation or successful-task flag exists.
///
/// ~~~compile_fail
/// use omega_functional::distinguishability::TraceDistanceDiagnostic;
/// let forged: TraceDistanceDiagnostic = serde_json::from_str("{}").unwrap();
/// ~~~
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TraceDistanceDiagnostic {
    authority_effect: DistinguishabilityAuthorityEffect,
    policy: DistinguishabilityPolicy,
    left: DensityAdmission,
    right: DensityAdmission,
    difference: ExactHermitianSpectrum,
    half_absolute_eigenvalues: Vec<Interval>,
    trace_distance: Interval,
}

impl TraceDistanceDiagnostic {
    pub fn authority_effect(&self) -> DistinguishabilityAuthorityEffect {
        self.authority_effect
    }
    pub fn policy(&self) -> &DistinguishabilityPolicy {
        &self.policy
    }
    pub fn left(&self) -> &DensityAdmission {
        &self.left
    }
    pub fn right(&self) -> &DensityAdmission {
        &self.right
    }
    pub fn difference(&self) -> &ExactHermitianSpectrum {
        &self.difference
    }
    /// One enclosure per eigenvalue (repeated by multiplicity), ascending.
    pub fn half_absolute_eigenvalues(&self) -> &[Interval] {
        &self.half_absolute_eigenvalues
    }
    /// A point exactly when every eigenvalue of the difference is rational.
    pub fn trace_distance(&self) -> &Interval {
        &self.trace_distance
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DistinguishabilityFunctional {
    policy: DistinguishabilityPolicy,
}

fn one() -> Exact {
    Exact::from_integer(1.into())
}

fn half() -> Exact {
    omega_kernel::exact(1, 2)
}

fn absolute(enclosure: &Interval, sign: Ordering) -> Interval {
    let zero = Exact::zero();
    match sign {
        Ordering::Equal => Interval::point(zero),
        Ordering::Greater => {
            Interval::new(enclosure.lo().clone().max(zero), enclosure.hi().clone())
        }
        Ordering::Less => {
            Interval::new((-enclosure.hi().clone()).max(zero), -enclosure.lo().clone())
        }
    }
}

impl DistinguishabilityFunctional {
    /// Total variation of two declared rational coordinate lists.
    pub fn rational_total_variation(
        left: &[num_rational::BigRational],
        right: &[num_rational::BigRational],
    ) -> Option<num_rational::BigRational> {
        use num_traits::Zero;
        if left.len() != right.len() || left.iter().chain(right).any(|x| x.denom().is_zero()) {
            return None;
        }
        let delta: Vec<_> = left.iter().zip(right).map(|(a, b)| a - b).collect();
        Some(
            crate::Phi1Functional::unweighted_l1_rational(&delta)?
                / num_rational::BigRational::from_integer(2.into()),
        )
    }

    /// Exact squared trace distance of real rational qubit densities.
    pub fn qubit_trace_distance_squared(
        left: &[Vec<num_rational::BigRational>],
        right: &[Vec<num_rational::BigRational>],
    ) -> Result<num_rational::BigRational, &'static str> {
        use num_rational::BigRational;
        use num_traits::{One, Signed, Zero};
        for matrix in [left, right] {
            if matrix.len() != 2 || matrix.iter().any(|row| row.len() != 2) {
                return Err("trace_distance_2x2 is specialized for dimension 2");
            }
            if matrix.iter().flatten().any(|x| x.denom().is_zero()) {
                return Err("invalid rational density entry");
            }
            if matrix[0][1] != matrix[1][0]
                || &matrix[0][0] + &matrix[1][1] != BigRational::one()
                || matrix[0][0].is_negative()
                || matrix[1][1].is_negative()
                || &matrix[0][0] * &matrix[1][1] - &matrix[0][1] * &matrix[1][0]
                    < BigRational::zero()
            {
                return Err("Trace distance requires valid density matrices");
            }
        }
        let a = &left[0][0] - &right[0][0];
        let b = &left[0][1] - &right[0][1];
        Ok(&a * &a + &b * &b)
    }

    /// Rational distance only when its square has an exact rational root.
    pub fn qubit_trace_distance(
        left: &[Vec<num_rational::BigRational>],
        right: &[Vec<num_rational::BigRational>],
    ) -> Result<num_rational::BigRational, &'static str> {
        let squared = Self::qubit_trace_distance_squared(left, right)?;
        let numerator = squared.numer().sqrt();
        let denominator = squared.denom().sqrt();
        if &numerator * &numerator != *squared.numer()
            || &denominator * &denominator != *squared.denom()
        {
            return Err("Trace distance is irrational; use trace_distance_squared_2x2");
        }
        Ok(num_rational::BigRational::new(numerator, denominator))
    }

    /// Exact loss of squared distinguishability under the diagonal shadow.
    pub fn qubit_shadow_contraction_slack(
        left: &[Vec<num_rational::BigRational>],
        right: &[Vec<num_rational::BigRational>],
    ) -> Result<num_rational::BigRational, &'static str> {
        let squared = Self::qubit_trace_distance_squared(left, right)?;
        let a = &left[0][0] - &right[0][0];
        Ok(squared - &a * &a)
    }

    pub fn new(policy: DistinguishabilityPolicy) -> Self {
        Self { policy }
    }
    pub fn policy(&self) -> &DistinguishabilityPolicy {
        &self.policy
    }

    pub fn admit_matrix(
        &self,
        matrix: &[Vec<GaussianRat>],
    ) -> Result<DensityAdmission, DistinguishabilityError> {
        let spectrum =
            exact_hermitian_spectrum(matrix, &self.policy.spectrum).map_err(|error| {
                DistinguishabilityError::Spectrum {
                    phase: "ADMISSION",
                    error,
                }
            })?;
        let trace = (0..matrix.len()).fold(Exact::zero(), |acc, i| acc + &matrix[i][i].re);
        if trace != one() {
            return Err(DistinguishabilityError::TraceMismatch { observed: trace });
        }
        if let Some(level) = spectrum
            .levels()
            .iter()
            .position(|level| level.sign() == Ordering::Less)
        {
            return Err(DistinguishabilityError::NegativeEigenvalue { level });
        }
        Ok(DensityAdmission {
            policy: self.policy.clone(),
            spectrum,
            origin: DensityOrigin::Matrix,
        })
    }

    pub fn admit_pure_vector(
        &self,
        vector: &[GaussianRat],
    ) -> Result<DensityAdmission, DistinguishabilityError> {
        let dimension = vector.len();
        if dimension == 0 {
            return Err(DistinguishabilityError::EmptyVector);
        }
        let limit = self.policy.spectrum.max_dimension();
        if dimension > limit {
            return Err(DistinguishabilityError::VectorDimension {
                actual: dimension,
                limit,
            });
        }
        if let Some(index) = vector
            .iter()
            .position(|v| v.re.denom().is_zero() || v.im.denom().is_zero())
        {
            return Err(DistinguishabilityError::NonFiniteVector { index });
        }
        let norm_squared = vector
            .iter()
            .fold(Exact::zero(), |acc, v| acc + v.norm_sq());
        if norm_squared != one() {
            return Err(DistinguishabilityError::VectorNormMismatch {
                observed: norm_squared,
            });
        }
        let matrix: Vec<Vec<GaussianRat>> = vector
            .iter()
            .map(|row| {
                vector
                    .iter()
                    .map(|column| row.mul(&column.conj()))
                    .collect()
            })
            .collect();
        let mut admitted = self.admit_matrix(&matrix)?;
        admitted.origin = DensityOrigin::PureVector {
            vector: vector.to_vec(),
        };
        Ok(admitted)
    }

    pub fn trace_distance(
        &self,
        left: &DensityAdmission,
        right: &DensityAdmission,
    ) -> Result<TraceDistanceDiagnostic, DistinguishabilityError> {
        // Bind both selected policies and dimensions before subtraction/cloning.
        if left.policy != self.policy {
            return Err(DistinguishabilityError::PolicyBinding { side: "left" });
        }
        if right.policy != self.policy {
            return Err(DistinguishabilityError::PolicyBinding { side: "right" });
        }
        if left.matrix().len() != right.matrix().len() {
            return Err(DistinguishabilityError::DimensionBinding {
                left: left.matrix().len(),
                right: right.matrix().len(),
            });
        }
        let matrix: Vec<Vec<GaussianRat>> = left
            .matrix()
            .iter()
            .zip(right.matrix())
            .map(|(l, r)| l.iter().zip(r).map(|(a, b)| a.sub(b)).collect())
            .collect();
        let difference =
            exact_hermitian_spectrum(&matrix, &self.policy.spectrum).map_err(|error| {
                DistinguishabilityError::Spectrum {
                    phase: "DIFFERENCE",
                    error,
                }
            })?;
        let mut half_absolute_eigenvalues = Vec::with_capacity(difference.dimension());
        let mut trace_distance = Interval::point(Exact::zero());
        for level in difference.levels() {
            let contribution = absolute(level.enclosure(), level.sign()).mul_scalar(&half());
            for _ in 0..level.multiplicity() {
                trace_distance = trace_distance.add(&contribution);
                half_absolute_eigenvalues.push(contribution.clone());
            }
        }
        Ok(TraceDistanceDiagnostic {
            authority_effect: DistinguishabilityAuthorityEffect::None,
            policy: self.policy.clone(),
            left: left.clone(),
            right: right.clone(),
            difference,
            half_absolute_eigenvalues,
            trace_distance,
        })
    }
}

// Origin: omega_engine/crates_rs/omega_functional/src/distinguishability.rs
// Claim: urn:omega:crates_rs:omega-functional:distinguishability:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Exact (BigRational; irrational eigenvalues as isolating rational intervals)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> Exact {
        omega_kernel::exact(n, d)
    }

    fn g(re: Exact, im: Exact) -> GaussianRat {
        GaussianRat { re, im }
    }

    fn policy() -> DistinguishabilityPolicy {
        DistinguishabilityPolicy::new(ExactSpectrumPolicy::new(16, q(1, 1_000_000)).unwrap())
    }

    fn owner() -> DistinguishabilityFunctional {
        DistinguishabilityFunctional::new(policy())
    }

    fn diagonal(values: &[Exact]) -> Vec<Vec<GaussianRat>> {
        (0..values.len())
            .map(|i| {
                (0..values.len())
                    .map(|j| {
                        if i == j {
                            g(values[i].clone(), q(0, 1))
                        } else {
                            g(q(0, 1), q(0, 1))
                        }
                    })
                    .collect()
            })
            .collect()
    }

    fn ratio(value: [i64; 2]) -> Exact {
        assert!(value[1] > 0);
        q(value[0], value[1])
    }

    #[test]
    fn independent_rational_fixtures_cover_mixed_complex_and_degenerate_states() {
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Fixtures {
            schema: String,
            authority_effect: String,
            diagonal_cases: Vec<DiagonalCase>,
            pure_cases: Vec<PureCase>,
        }
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct DiagonalCase {
            name: String,
            left: Vec<[i64; 2]>,
            right: Vec<[i64; 2]>,
            eigenvalues: Vec<[i64; 2]>,
            distance: [i64; 2],
        }
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct PureCase {
            name: String,
            left: Vec<[[i64; 2]; 2]>,
            right: Vec<[[i64; 2]; 2]>,
            eigenvalues: Vec<[i64; 2]>,
            distance: [i64; 2],
        }
        let fixtures: Fixtures = serde_json::from_str(include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tests/omega_functional/fixtures/state_trace_distance.json"
        )))
        .unwrap();
        assert_eq!(fixtures.schema, "omega.state-trace-distance.fixtures.v1");
        assert_eq!(fixtures.authority_effect, "None");
        assert_eq!(fixtures.diagonal_cases.len(), 5);
        assert_eq!(fixtures.pure_cases.len(), 2);
        let mut names = std::collections::BTreeSet::new();
        let owner = owner();
        for case in fixtures.diagonal_cases {
            assert!(names.insert(case.name));
            let left = diagonal(&case.left.into_iter().map(ratio).collect::<Vec<_>>());
            let right = diagonal(&case.right.into_iter().map(ratio).collect::<Vec<_>>());
            let result = owner
                .trace_distance(
                    &owner.admit_matrix(&left).unwrap(),
                    &owner.admit_matrix(&right).unwrap(),
                )
                .unwrap();
            check_result(&result, &case.eigenvalues, case.distance);
        }
        for case in fixtures.pure_cases {
            assert!(names.insert(case.name));
            let make = |v: Vec<[[i64; 2]; 2]>| -> Vec<GaussianRat> {
                v.into_iter()
                    .map(|[re, im]| g(ratio(re), ratio(im)))
                    .collect()
            };
            let left = make(case.left);
            let right = make(case.right);
            let result = owner
                .trace_distance(
                    &owner.admit_pure_vector(&left).unwrap(),
                    &owner.admit_pure_vector(&right).unwrap(),
                )
                .unwrap();
            check_result(&result, &case.eigenvalues, case.distance);
            assert_eq!(result.left().original_vector(), Some(left.as_slice()));
            assert_eq!(result.right().original_vector(), Some(right.as_slice()));
        }
        assert_eq!(names.len(), 7);
    }

    fn check_result(result: &TraceDistanceDiagnostic, values: &[[i64; 2]], distance: [i64; 2]) {
        let eigenvalues = result.difference().eigenvalues();
        assert_eq!(eigenvalues.len(), values.len());
        assert_eq!(result.half_absolute_eigenvalues().len(), values.len());
        for (index, &expected) in values.iter().enumerate() {
            let expected = ratio(expected);
            assert_eq!(eigenvalues[index], &Interval::point(expected.clone()));
            assert_eq!(
                result.half_absolute_eigenvalues()[index],
                Interval::point(num_traits::Signed::abs(&expected) * half())
            );
        }
        assert_eq!(result.trace_distance(), &Interval::point(ratio(distance)));
        assert_eq!(
            result.authority_effect(),
            DistinguishabilityAuthorityEffect::None
        );
        assert_eq!(result.policy(), &policy());
    }

    #[test]
    fn trace_mismatch_is_not_normalized_into_an_admitted_state() {
        assert_eq!(
            owner().admit_matrix(&diagonal(&[q(1, 2), q(1, 3)])),
            Err(DistinguishabilityError::TraceMismatch { observed: q(5, 6) })
        );
    }

    #[test]
    fn positive_diagonal_does_not_hide_a_negative_eigenvalue() {
        // [[1/2, 1], [1, 1/2]] has trace one and eigenvalues -1/2 and 3/2.
        let half_entry = g(q(1, 2), q(0, 1));
        let off = g(q(1, 1), q(0, 1));
        let matrix = vec![vec![half_entry.clone(), off.clone()], vec![off, half_entry]];
        assert_eq!(
            owner().admit_matrix(&matrix),
            Err(DistinguishabilityError::NegativeEigenvalue { level: 0 })
        );
    }

    #[test]
    fn non_hermitian_input_is_refused_by_the_spectrum() {
        let matrix = vec![
            vec![g(q(1, 2), q(0, 1)), g(q(0, 1), q(1, 4))],
            vec![g(q(0, 1), q(1, 4)), g(q(1, 2), q(0, 1))],
        ];
        assert!(matches!(
            owner().admit_matrix(&matrix),
            Err(DistinguishabilityError::Spectrum {
                phase: "ADMISSION",
                error: SpectrumError::NotHermitian { .. }
            })
        ));
    }

    #[test]
    fn zero_unnormalized_and_oversized_vectors_are_refused() {
        let owner = owner();
        assert_eq!(
            owner.admit_pure_vector(&[]),
            Err(DistinguishabilityError::EmptyVector)
        );
        assert_eq!(
            owner.admit_pure_vector(&[g(q(1, 2), q(0, 1))]),
            Err(DistinguishabilityError::VectorNormMismatch { observed: q(1, 4) })
        );
        let undefined = g(Exact::new_raw(1.into(), 0.into()), q(0, 1));
        assert_eq!(
            owner.admit_pure_vector(&[undefined]),
            Err(DistinguishabilityError::NonFiniteVector { index: 0 })
        );
        let long = vec![g(q(0, 1), q(0, 1)); 17];
        assert_eq!(
            owner.admit_pure_vector(&long),
            Err(DistinguishabilityError::VectorDimension {
                actual: 17,
                limit: 16
            })
        );
    }

    #[test]
    fn both_admissions_must_match_the_selected_policy_and_dimension() {
        let other = DistinguishabilityFunctional::new(DistinguishabilityPolicy::new(
            ExactSpectrumPolicy::new(4, q(1, 10)).unwrap(),
        ));
        let state = diagonal(&[q(1, 1), q(0, 1)]);
        let mine = owner().admit_matrix(&state).unwrap();
        let theirs = other.admit_matrix(&state).unwrap();
        assert_eq!(
            owner().trace_distance(&theirs, &mine),
            Err(DistinguishabilityError::PolicyBinding { side: "left" })
        );
        assert_eq!(
            owner().trace_distance(&mine, &theirs),
            Err(DistinguishabilityError::PolicyBinding { side: "right" })
        );
        let small = owner().admit_matrix(&diagonal(&[q(1, 1)])).unwrap();
        assert_eq!(
            owner().trace_distance(&mine, &small),
            Err(DistinguishabilityError::DimensionBinding { left: 2, right: 1 })
        );
    }

    #[test]
    fn irrational_trace_distance_is_a_bounded_enclosure() {
        // |0><0| against the pure state (3/5, 4/5 i): distance sqrt(1 - 9/25) = 4/5,
        // rational. Against (1/2)(I + X/2): eigenvalues of the difference are
        // irrational, so the distance is an enclosure.
        let owner = owner();
        let zero = owner.admit_matrix(&diagonal(&[q(1, 1), q(0, 1)])).unwrap();
        let tilted = owner
            .admit_pure_vector(&[g(q(3, 5), q(0, 1)), g(q(0, 1), q(4, 5))])
            .unwrap();
        assert_eq!(
            owner
                .trace_distance(&zero, &tilted)
                .unwrap()
                .trace_distance(),
            &Interval::point(q(4, 5))
        );
        let mixed = vec![
            vec![g(q(1, 2), q(0, 1)), g(q(1, 4), q(0, 1))],
            vec![g(q(1, 4), q(0, 1)), g(q(1, 2), q(0, 1))],
        ];
        let mixed = owner.admit_matrix(&mixed).unwrap();
        let result = owner.trace_distance(&zero, &mixed).unwrap();
        let distance = result.trace_distance();
        // Difference [[1/2, -1/4], [-1/4, -1/2]] has eigenvalues +-sqrt(5)/4.
        assert!(distance.lo() < distance.hi());
        assert!(distance.hi() - distance.lo() <= q(1, 1_000_000));
        let sq = |x: &Exact| x * x;
        assert!(sq(distance.lo()) <= q(5, 16) && q(5, 16) <= sq(distance.hi()));
    }
}
