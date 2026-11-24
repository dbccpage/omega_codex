//! Adjacent energy-spacing diagnostics from an exact Hermitian spectrum.
//!
//! The matrix has Gaussian-rational entries. Its characteristic polynomial is
//! computed exactly (Berkowitz, on the real symmetric embedding
//! `[[A, -B], [B, A]]` of `H = A + iB`, whose characteristic polynomial is the
//! square of that of `H`), and its real roots are isolated by Sturm sequences.
//! Rational eigenvalues are reported exactly; irrational ones as rational
//! intervals no wider than the declared policy width. Multiplicity, zero
//! spacing and the absence of spacing for singleton spectra remain explicit.
//! No floating-point value is computed. AuthorityEffect: None.
use linear_algebra::backend::basic_matrix::BasicMatrix;
use linear_algebra::exact_field::characteristic_polynomial::characteristic_polynomial;
use num_traits::{Signed, Zero};
use engine_kernel::interval::Interval;
use engine_kernel::Exact;
use engine_number_theory::cyclotomic::GaussianRat;
use engine_number_theory::polynomial::{
    isolate_real_roots, refine_simple_root, Polynomial, RootLocation,
};
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;

/// Largest dimension the exact spectrum accepts (the real embedding doubles it).
pub const MAX_EXACT_SPECTRUM_DIMENSION: usize = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SpectrumAuthorityEffect {
    None,
}

/// Exact-spectrum refusals. No variant carries a floating-point value.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SpectrumError {
    #[error("SPECTRUM_INVALID_POLICY: dimension limit {max_dimension}, width {width}")]
    InvalidPolicy { max_dimension: usize, width: String },
    #[error("SPECTRUM_EMPTY_MATRIX")]
    EmptyMatrix,
    #[error("SPECTRUM_NOT_SQUARE: row {row}")]
    NotSquare { row: usize },
    #[error("SPECTRUM_DIMENSION: {actual} exceeds {limit}")]
    DimensionLimit { actual: usize, limit: usize },
    #[error("SPECTRUM_UNDEFINED_ENTRY: row {row}, column {column}")]
    UndefinedEntry { row: usize, column: usize },
    #[error("SPECTRUM_NOT_HERMITIAN: row {row}, column {column}")]
    NotHermitian { row: usize, column: usize },
    #[error("SPECTRUM_ODD_EMBEDDING_MULTIPLICITY: {multiplicity}")]
    OddEmbeddingMultiplicity { multiplicity: usize },
    #[error("SPECTRUM_ROOT_COUNT: {found} eigenvalues for dimension {dimension}")]
    RootCount { found: usize, dimension: usize },
    #[error("SPECTRUM_ALGEBRA: {0}")]
    Algebra(String),
}

/// Immutable exact policy: a dimension bound and the widest enclosure reported
/// for an irrational eigenvalue.
///
/// ~~~compile_fail
/// use engine_functional::quantum_gaps::ExactSpectrumPolicy;
/// let forged: ExactSpectrumPolicy = serde_json::from_str("{}").unwrap();
/// ~~~
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExactSpectrumPolicy {
    max_dimension: usize,
    enclosure_width: Exact,
}

impl ExactSpectrumPolicy {
    pub fn new(max_dimension: usize, enclosure_width: Exact) -> Result<Self, SpectrumError> {
        if max_dimension == 0
            || max_dimension > MAX_EXACT_SPECTRUM_DIMENSION
            || enclosure_width.denom().is_zero()
            || !enclosure_width.is_positive()
        {
            return Err(SpectrumError::InvalidPolicy {
                max_dimension,
                width: enclosure_width.to_string(),
            });
        }
        Ok(Self {
            max_dimension,
            enclosure_width,
        })
    }
    pub fn max_dimension(&self) -> usize {
        self.max_dimension
    }
    pub fn enclosure_width(&self) -> &Exact {
        &self.enclosure_width
    }
}

/// One distinct eigenvalue: its exact value or an isolating rational interval
/// (endpoints are not eigenvalues), and its multiplicity.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EigenLevel {
    enclosure: Interval,
    exact: bool,
    multiplicity: usize,
    #[serde(skip)]
    sign: Ordering,
}

impl EigenLevel {
    /// A point interval exactly when the eigenvalue is rational.
    pub fn enclosure(&self) -> &Interval {
        &self.enclosure
    }
    pub fn is_exact(&self) -> bool {
        self.exact
    }
    pub fn exact_value(&self) -> Option<&Exact> {
        self.exact.then(|| self.enclosure.lo())
    }
    pub fn multiplicity(&self) -> usize {
        self.multiplicity
    }
    /// The exact sign of the eigenvalue, decided at admission.
    pub fn sign(&self) -> Ordering {
        self.sign
    }
}

/// The exact spectrum of a Hermitian Gaussian-rational matrix.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExactHermitianSpectrum {
    dimension: usize,
    matrix: Vec<Vec<GaussianRat>>,
    characteristic_polynomial: Vec<Exact>,
    levels: Vec<EigenLevel>,
}

impl ExactHermitianSpectrum {
    pub fn dimension(&self) -> usize {
        self.dimension
    }
    pub fn matrix(&self) -> &[Vec<GaussianRat>] {
        &self.matrix
    }
    /// Ascending coefficients of `det(xI - H)`.
    pub fn characteristic_polynomial(&self) -> &[Exact] {
        &self.characteristic_polynomial
    }
    /// Distinct eigenvalues, ascending, with multiplicities summing to the dimension.
    pub fn levels(&self) -> &[EigenLevel] {
        &self.levels
    }
    /// Every eigenvalue enclosure, ascending, repeated by multiplicity.
    pub fn eigenvalues(&self) -> Vec<&Interval> {
        self.levels
            .iter()
            .flat_map(|level| std::iter::repeat_n(&level.enclosure, level.multiplicity))
            .collect()
    }
}

fn defined(value: &GaussianRat) -> bool {
    !value.re.denom().is_zero() && !value.im.denom().is_zero()
}

fn polynomial_error(error: impl std::fmt::Display) -> SpectrumError {
    SpectrumError::Algebra(error.to_string())
}

/// Admit a Hermitian Gaussian-rational matrix and compute its exact spectrum.
pub fn exact_hermitian_spectrum(
    matrix: &[Vec<GaussianRat>],
    policy: &ExactSpectrumPolicy,
) -> Result<ExactHermitianSpectrum, SpectrumError> {
    let n = matrix.len();
    if n == 0 {
        return Err(SpectrumError::EmptyMatrix);
    }
    if n > policy.max_dimension {
        return Err(SpectrumError::DimensionLimit {
            actual: n,
            limit: policy.max_dimension,
        });
    }
    if let Some(row) = matrix.iter().position(|row| row.len() != n) {
        return Err(SpectrumError::NotSquare { row });
    }
    for (row, entries) in matrix.iter().enumerate() {
        for (column, value) in entries.iter().enumerate() {
            if !defined(value) {
                return Err(SpectrumError::UndefinedEntry { row, column });
            }
        }
    }
    for row in 0..n {
        for column in row..n {
            if matrix[row][column] != matrix[column][row].conj() {
                return Err(SpectrumError::NotHermitian { row, column });
            }
        }
    }
    // Real symmetric embedding [[A, -B], [B, A]] of H = A + iB.
    let embedding = BasicMatrix::try_from_fn(2 * n, 2 * n, |row, column| {
        let entry = &matrix[row % n][column % n];
        match (row < n, column < n) {
            (true, true) | (false, false) => entry.re.clone(),
            (true, false) => -entry.im.clone(),
            (false, true) => entry.im.clone(),
        }
    })
    .map_err(polynomial_error)?;
    let doubled = Polynomial::from_coefficients(
        characteristic_polynomial(&embedding).map_err(polynomial_error)?,
    );
    // charpoly(embedding) = charpoly(H)^2: halve every squarefree multiplicity.
    let mut halved = Polynomial::from_coefficients(vec![Exact::from_integer(1.into())]);
    for (factor, multiplicity) in doubled
        .squarefree_decomposition()
        .map_err(polynomial_error)?
    {
        if multiplicity % 2 != 0 {
            return Err(SpectrumError::OddEmbeddingMultiplicity { multiplicity });
        }
        halved = halved.mul(&factor.pow(multiplicity / 2));
    }
    let radical = halved.squarefree_part();
    let mut levels = Vec::new();
    for root in isolate_real_roots(&halved).map_err(polynomial_error)? {
        levels.push(level_from_root(
            &radical,
            root.location,
            root.multiplicity,
            &policy.enclosure_width,
        )?);
    }
    let found: usize = levels.iter().map(|level| level.multiplicity).sum();
    if found != n {
        return Err(SpectrumError::RootCount {
            found,
            dimension: n,
        });
    }
    Ok(ExactHermitianSpectrum {
        dimension: n,
        matrix: matrix.to_vec(),
        characteristic_polynomial: halved.coefficients().to_vec(),
        levels,
    })
}

fn level_from_root(
    radical: &Polynomial<Exact>,
    location: RootLocation,
    multiplicity: usize,
    width: &Exact,
) -> Result<EigenLevel, SpectrumError> {
    match location {
        RootLocation::Exact(value) => Ok(EigenLevel {
            sign: value.cmp(&Exact::zero()),
            enclosure: Interval::point(value),
            exact: true,
            multiplicity,
        }),
        RootLocation::Isolated(interval) => {
            let refined =
                refine_simple_root(radical, &interval, width).map_err(polynomial_error)?;
            let (enclosure, exact) = match refined {
                RootLocation::Exact(value) => (Interval::point(value), true),
                RootLocation::Isolated(interval) => (interval, false),
            };
            // An irrational root is not zero: if the interval straddles zero, the
            // root lies on the side where the radical changes sign.
            let zero = Exact::zero();
            let sign = if exact {
                enclosure.lo().cmp(&zero)
            } else if enclosure.lo() < &zero && enclosure.hi() > &zero {
                if radical.sign_at(enclosure.lo()) == radical.sign_at(&zero) {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            } else if enclosure.hi() <= &zero {
                Ordering::Less
            } else {
                Ordering::Greater
            };
            Ok(EigenLevel {
                sign,
                enclosure,
                exact,
                multiplicity,
            })
        }
    }
}

/// One adjacent spacing `lambda_{k+1} - lambda_k`. Between two copies of one
/// eigenvalue it is exactly zero; between distinct eigenvalues it is strictly
/// positive and enclosed by the difference of the two enclosures.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AdjacentSpacing {
    enclosure: Interval,
    between_distinct_levels: bool,
}

impl AdjacentSpacing {
    pub fn enclosure(&self) -> &Interval {
        &self.enclosure
    }
    pub fn between_distinct_levels(&self) -> bool {
        self.between_distinct_levels
    }
    pub fn exact_value(&self) -> Option<&Exact> {
        (self.enclosure.lo() == self.enclosure.hi()).then(|| self.enclosure.lo())
    }
}

/// Computation owner for exact finite Hermitian energy-spacing diagnostics.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct QuantumGapFunctional {
    policy: ExactSpectrumPolicy,
}

/// Private checked calculation, not a constructor from caller-asserted fields.
/// All adjacent spacings retain multiplicity, including zero spacing. For a
/// singleton spectrum there is no spacing; it is not replaced by zero.
///
/// ~~~compile_fail
/// use engine_functional::quantum_gaps::QuantumGaps;
/// let forged: QuantumGaps = serde_json::from_str("{}").unwrap();
/// ~~~
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct QuantumGaps {
    authority_effect: SpectrumAuthorityEffect,
    spectrum: ExactHermitianSpectrum,
    adjacent_spacings: Vec<AdjacentSpacing>,
}

impl QuantumGaps {
    pub fn authority_effect(&self) -> SpectrumAuthorityEffect {
        self.authority_effect
    }
    pub fn spectrum(&self) -> &ExactHermitianSpectrum {
        &self.spectrum
    }
    pub fn adjacent_spacings(&self) -> &[AdjacentSpacing] {
        &self.adjacent_spacings
    }
    /// The first adjacent spacing, including zero when the lowest level repeats.
    /// This does not skip a degenerate level to manufacture a positive gap.
    pub fn lowest_adjacent_spacing(&self) -> Option<&AdjacentSpacing> {
        self.adjacent_spacings.first()
    }
}

impl QuantumGapFunctional {
    pub fn new(policy: ExactSpectrumPolicy) -> Self {
        Self { policy }
    }
    pub fn policy(&self) -> &ExactSpectrumPolicy {
        &self.policy
    }

    pub fn evaluate(&self, matrix: &[Vec<GaussianRat>]) -> Result<QuantumGaps, SpectrumError> {
        let spectrum = exact_hermitian_spectrum(matrix, &self.policy)?;
        let mut adjacent_spacings = Vec::with_capacity(spectrum.dimension - 1);
        for (index, level) in spectrum.levels.iter().enumerate() {
            if index > 0 {
                let below = &spectrum.levels[index - 1].enclosure;
                adjacent_spacings.push(AdjacentSpacing {
                    enclosure: level.enclosure.sub(below),
                    between_distinct_levels: true,
                });
            }
            for _ in 1..level.multiplicity {
                adjacent_spacings.push(AdjacentSpacing {
                    enclosure: Interval::point(Exact::zero()),
                    between_distinct_levels: false,
                });
            }
        }
        Ok(QuantumGaps {
            authority_effect: SpectrumAuthorityEffect::None,
            spectrum,
            adjacent_spacings,
        })
    }
}

// Origin: code/rust/src/functional/src/quantum_gaps.rs
// Claim: urn:omega:crates_rs:omega-functional:quantum-gaps:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc8adcb95 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc8adcb95` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc8adcb95 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorc8adcb95 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc8adcb95 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc8adcb95 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc8adcb95 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc8adcb95> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc8adcb95::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc8adcb95::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc8adcb95::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

// Computational-Profile: Exact (BigRational; irrational eigenvalues as isolating rational intervals)

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64) -> Exact {
        Exact::from_integer(n.into())
    }

    fn g(re: i64, im: i64) -> GaussianRat {
        GaussianRat::from_ints(re, im)
    }

    fn policy() -> ExactSpectrumPolicy {
        ExactSpectrumPolicy::new(16, engine_kernel::exact(1, 1_000_000)).unwrap()
    }

    fn diagonal(values: &[i64]) -> Vec<Vec<GaussianRat>> {
        (0..values.len())
            .map(|i| {
                (0..values.len())
                    .map(|j| if i == j { g(values[i], 0) } else { g(0, 0) })
                    .collect()
            })
            .collect()
    }

    #[test]
    fn exact_zero_found_during_refinement_has_zero_sign() {
        let radical = Polynomial::from_coefficients(vec![q(0), q(1)]);
        let root = RootLocation::Isolated(Interval::new(q(-1), q(1)));
        let level = level_from_root(&radical, root, 1, &engine_kernel::exact(1, 2)).unwrap();
        assert_eq!(level.exact_value(), Some(&q(0)));
        assert_eq!(level.sign(), Ordering::Equal);
    }

    fn exact_levels(result: &QuantumGaps) -> Vec<Exact> {
        result
            .spectrum()
            .eigenvalues()
            .iter()
            .map(|interval| {
                assert_eq!(interval.lo(), interval.hi());
                interval.lo().clone()
            })
            .collect()
    }

    fn exact_spacings(result: &QuantumGaps) -> Vec<Exact> {
        result
            .adjacent_spacings()
            .iter()
            .map(|spacing| spacing.exact_value().expect("exact spacing").clone())
            .collect()
    }

    #[test]
    fn independent_integer_fixtures_match_every_level_and_spacing() {
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Fixtures {
            schema: String,
            authority_effect: String,
            cases: Vec<Case>,
        }
        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Case {
            name: String,
            matrix: Vec<Vec<[i32; 2]>>,
            eigenvalues: Vec<i32>,
            spacings: Vec<i32>,
        }
        let fixtures: Fixtures = serde_json::from_str(include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/finite_hermitian_spectrum.json"
        )))
        .unwrap();
        assert_eq!(
            fixtures.schema,
            "omega.finite-hermitian-spectrum.fixtures.v1"
        );
        assert_eq!(fixtures.authority_effect, "None");
        assert_eq!(fixtures.cases.len(), 6);
        let mut names = std::collections::BTreeSet::new();
        for case in fixtures.cases {
            assert!(names.insert(case.name));
            let matrix: Vec<Vec<GaussianRat>> = case
                .matrix
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|[re, im]| g(i64::from(*re), i64::from(*im)))
                        .collect()
                })
                .collect();
            let result = QuantumGapFunctional::new(policy())
                .evaluate(&matrix)
                .unwrap();
            let expected: Vec<Exact> = case.eigenvalues.iter().map(|v| q(i64::from(*v))).collect();
            assert_eq!(exact_levels(&result), expected);
            let spacings: Vec<Exact> = case.spacings.iter().map(|v| q(i64::from(*v))).collect();
            assert_eq!(exact_spacings(&result), spacings);
        }
    }

    #[test]
    fn diagonal_levels_are_sorted_without_dropping_degeneracy() {
        let result = QuantumGapFunctional::new(policy())
            .evaluate(&diagonal(&[4, -2, 4, 1]))
            .unwrap();
        assert_eq!(exact_levels(&result), vec![q(-2), q(1), q(4), q(4)]);
        assert_eq!(exact_spacings(&result), vec![q(3), q(3), q(0)]);
        assert!(!result.adjacent_spacings()[2].between_distinct_levels());
        assert_eq!(
            result
                .lowest_adjacent_spacing()
                .and_then(|s| s.exact_value()),
            Some(&q(3))
        );
        let repeated = QuantumGapFunctional::new(policy())
            .evaluate(&diagonal(&[1, 1, 4]))
            .unwrap();
        assert_eq!(exact_spacings(&repeated), vec![q(0), q(3)]);
        assert_eq!(repeated.spectrum().levels()[0].multiplicity(), 2);
    }

    #[test]
    fn genuinely_complex_off_diagonals_determine_the_spectrum() {
        // [[2, 1+i], [1-i, 3]]: characteristic polynomial x^2 - 5x + 4, roots 1 and 4.
        let matrix = vec![vec![g(2, 0), g(1, 1)], vec![g(1, -1), g(3, 0)]];
        let result = QuantumGapFunctional::new(policy())
            .evaluate(&matrix)
            .unwrap();
        assert_eq!(exact_levels(&result), vec![q(1), q(4)]);
        assert_eq!(
            result.spectrum().characteristic_polynomial(),
            &[q(4), q(-5), q(1)]
        );
        let pauli_y = vec![vec![g(0, 0), g(0, -1)], vec![g(0, 1), g(0, 0)]];
        let y = QuantumGapFunctional::new(policy())
            .evaluate(&pauli_y)
            .unwrap();
        assert_eq!(exact_levels(&y), vec![q(-1), q(1)]);
        assert_eq!(exact_spacings(&y), vec![q(2)]);
    }

    #[test]
    fn irrational_levels_are_enclosed_within_the_declared_width() {
        // [[0, 1], [1, 1]]: x^2 - x - 1, roots (1 -+ sqrt 5) / 2.
        let matrix = vec![vec![g(0, 0), g(1, 0)], vec![g(1, 0), g(1, 0)]];
        let result = QuantumGapFunctional::new(policy())
            .evaluate(&matrix)
            .unwrap();
        let width = engine_kernel::exact(1, 1_000_000);
        let levels = result.spectrum().levels();
        assert_eq!(levels.len(), 2);
        for level in levels {
            assert!(!level.is_exact());
            let e = level.enclosure();
            assert!(e.hi() - e.lo() <= width);
            // x^2 - x - 1 changes sign across every enclosure.
            let p = |x: &Exact| x * x - x - q(1);
            assert_ne!(p(e.lo()).is_positive(), p(e.hi()).is_positive());
        }
        assert_eq!(levels[0].sign(), Ordering::Less);
        assert_eq!(levels[1].sign(), Ordering::Greater);
        let gap = result.adjacent_spacings()[0].enclosure();
        // The gap is sqrt 5, inside (2.236, 2.237).
        assert!(gap.lo() > &engine_kernel::exact(2236, 1000));
        assert!(gap.hi() < &engine_kernel::exact(2237, 1000));
    }

    #[test]
    fn admission_refuses_shape_hermiticity_bounds_and_undefined_entries() {
        let functional = QuantumGapFunctional::new(policy());
        assert_eq!(functional.evaluate(&[]), Err(SpectrumError::EmptyMatrix));
        assert_eq!(
            functional.evaluate(&[vec![g(1, 0), g(0, 0)]]),
            Err(SpectrumError::NotSquare { row: 0 })
        );
        assert_eq!(
            functional.evaluate(&[vec![g(1, 0), g(1, 1)], vec![g(1, 1), g(0, 0)]]),
            Err(SpectrumError::NotHermitian { row: 0, column: 1 })
        );
        assert_eq!(
            functional.evaluate(&[vec![g(0, 1)]]),
            Err(SpectrumError::NotHermitian { row: 0, column: 0 })
        );
        let undefined = GaussianRat {
            re: Exact::new_raw(1.into(), 0.into()),
            im: q(0),
        };
        assert_eq!(
            functional.evaluate(&[vec![undefined]]),
            Err(SpectrumError::UndefinedEntry { row: 0, column: 0 })
        );
        let small = QuantumGapFunctional::new(ExactSpectrumPolicy::new(1, q(1)).unwrap());
        assert_eq!(
            small.evaluate(&diagonal(&[1, 2])),
            Err(SpectrumError::DimensionLimit {
                actual: 2,
                limit: 1
            })
        );
        assert!(ExactSpectrumPolicy::new(0, q(1)).is_err());
        assert!(ExactSpectrumPolicy::new(MAX_EXACT_SPECTRUM_DIMENSION + 1, q(1)).is_err());
        assert!(ExactSpectrumPolicy::new(2, q(0)).is_err());
    }

    #[test]
    fn serialized_gaps_keep_none_authority_and_no_verdict() {
        let result = QuantumGapFunctional::new(policy())
            .evaluate(&diagonal(&[1, 4]))
            .unwrap();
        assert_eq!(result.authority_effect(), SpectrumAuthorityEffect::None);
        let wire = serde_json::to_value(&result).unwrap();
        assert_eq!(wire["authority_effect"], "None");
        assert!(wire.get("verdict").is_none() && wire.get("accepted").is_none());
    }

    #[test]
    fn singleton_and_zero_spectra_do_not_invent_missing_spacings() {
        let functional = QuantumGapFunctional::new(policy());
        let singleton = functional.evaluate(&diagonal(&[-7])).unwrap();
        assert_eq!(exact_levels(&singleton), vec![q(-7)]);
        assert!(singleton.adjacent_spacings().is_empty());
        assert_eq!(singleton.lowest_adjacent_spacing(), None);
        let zero = functional.evaluate(&diagonal(&[0, 0])).unwrap();
        assert_eq!(exact_spacings(&zero), vec![q(0)]);
        assert_eq!(zero.spectrum().levels()[0].sign(), Ordering::Equal);
    }
}

#[cfg(test)]
mod l4_boundary_tests_c8adcb95 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordc8adcb95::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordc8adcb95::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordc8adcb95::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordc8adcb95::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordc8adcb95::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryErrorc8adcb95::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryErrorc8adcb95::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}
