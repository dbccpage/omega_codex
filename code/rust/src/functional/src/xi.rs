//! Ξ: the primal-dual density tie-breaker, decided on ℚ.
//!
//! For a saturated Φ₁ certificate (residual `h`, dual witness `φ`, with
//! `⟨φ, h⟩ = Φ₁ > 0`) the conditional density lifts are the pure states
//! `ψ(v)_e = sign(v_e) · √(|v_e| / ‖v‖₁)`. Their overlap is
//!
//! ```text
//! o = ⟨ψ(h) | ψ(φ)⟩ = Σ_e sign(h_e φ_e) · √(|h_e φ_e| / (‖h‖₁ ‖φ‖₁))
//! ```
//!
//! and the half-normalized trace distance is `Ξ = √(1 − o²)`; the unhalved
//! trace norm is `2Ξ`. Each `√` is a surd, so Ξ has no exact rational form in
//! general. This module never takes a float: every term is either an exact
//! rational square root (numerator and denominator perfect squares) or an
//! exact rational enclosure of width at most `2^-bits` from
//! [`engine_kernel::elementary::sqrt_enclosure`]. The result is [`XiBounds`]:
//! rational lower and upper bounds on Ξ² and on Ξ, which coincide when Ξ is
//! rational. A tie-break may use Ξ only where two bounds are disjoint.
//!
//! AuthorityEffect: None. Ξ is a tertiary tie-breaker, never an authority.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use engine_kernel::elementary::{sqrt_enclosure, MAX_PRECISION_BITS};
use engine_kernel::interval::Interval;
use engine_kernel::Exact;
use serde::{Deserialize, Serialize};

/// Conditional density lift of a vector `v`, held exactly.
///
/// `ψ(v)_e = signs[e] · √(probabilities[e])`, with
/// `probabilities[e] = |v_e| / ‖v‖₁` (they sum to one). The amplitudes
/// themselves are surds and are not materialized; `ρ(v) = |ψ⟩⟨ψ|`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DensityLift {
    pub total_mass: Exact,
    pub signs: Vec<i8>,
    pub probabilities: Vec<Exact>,
}

impl DensityLift {
    fn validate(&self) -> Result<(), XiError> {
        if self.total_mass.denom().is_zero()
            || self.probabilities.iter().any(|p| p.denom().is_zero())
        {
            return Err(XiError::NonFiniteInput);
        }
        if !self.total_mass.is_positive()
            || self.signs.len() != self.probabilities.len()
            || self.signs.iter().zip(&self.probabilities).any(|(sign, p)| {
                !matches!(sign, -1..=1) || p.is_negative() || (*sign == 0) != p.is_zero()
            })
            || self.probabilities.iter().sum::<Exact>() != Exact::one()
        {
            return Err(XiError::InvalidDensityLift);
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum XiValidity {
    Valid,
    SaturationFailed,
    DensityLiftUndefined,
    /// A zero denominator, a negative Φ₁, or an empty residual.
    NonFiniteInput,
    FirewallNotChecked,
    /// The precision lies outside `1..=MAX_PRECISION_BITS`.
    PrecisionOutOfRange,
}

/// Exact rational bounds on Ξ and Ξ², in the normalization that was asked for.
///
/// `squared_lower ≤ Ξ² ≤ squared_upper` and `lower ≤ Ξ ≤ upper`. When the
/// overlap is rational the squared bounds coincide; when Ξ is rational all
/// four coincide. Each non-exact square root contributes at most `2^-bits`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct XiBounds {
    pub squared_lower: Exact,
    pub squared_upper: Exact,
    pub lower: Exact,
    pub upper: Exact,
    pub precision_bits: u32,
    pub half_normalized: bool,
}

impl XiBounds {
    fn zero(precision_bits: u32, half_normalized: bool) -> Self {
        Self {
            squared_lower: Exact::zero(),
            squared_upper: Exact::zero(),
            lower: Exact::zero(),
            upper: Exact::zero(),
            precision_bits,
            half_normalized,
        }
    }

    /// Check the structure of bounds supplied by callers or read from the wire.
    pub fn is_well_formed(&self) -> bool {
        let endpoints = [&self.lower, &self.upper, &self.squared_lower, &self.squared_upper];
        if !(1..=MAX_PRECISION_BITS).contains(&self.precision_bits)
            || endpoints.iter().any(|x| x.denom().is_zero() || x.is_negative())
        {
            return false;
        }
        self.lower <= self.upper
            && self.squared_lower <= self.squared_upper
            && &self.lower * &self.lower <= self.squared_lower
            && &self.upper * &self.upper >= self.squared_upper
    }

    /// Ξ² is known exactly.
    pub fn squared_is_exact(&self) -> bool {
        self.squared_lower == self.squared_upper
    }

    /// Ξ is known exactly.
    pub fn is_exact(&self) -> bool {
        self.lower == self.upper
    }

    /// The exact Ξ, when it is rational.
    pub fn exact_value(&self) -> Option<&Exact> {
        self.is_exact().then_some(&self.lower)
    }

    /// `self` is certainly smaller than `other`: the bounds are disjoint.
    pub fn certainly_below(&self, other: &XiBounds) -> bool {
        self.half_normalized == other.half_normalized
            && self.is_well_formed()
            && other.is_well_formed()
            && self.upper < other.lower
    }
}

/// Evaluator-owned bounds. A wire value cannot construct this result.
///
/// ```compile_fail
/// use engine_functional::xi::XiResult;
/// let forged: XiResult = serde_json::from_str("{}").unwrap();
/// ```
/// ```compile_fail
/// use engine_functional::xi::{XiBounds, XiResult};
/// fn overwrite(result: &mut XiResult, b: XiBounds) { result.bounds = b; }
/// ```
#[derive(Debug, Clone, Serialize)]
pub struct XiResult {
    bounds: XiBounds,
    validity: XiValidity,
    primal_density: Option<DensityLift>,
    dual_density: Option<DensityLift>,
    saturation_verified: bool,
    #[serde(skip)]
    primal_residual: Vec<Exact>,
    #[serde(skip)]
    dual_witness: Vec<Exact>,
    #[serde(skip)]
    phi1_value: Exact,
}

impl XiResult {
    pub fn bounds(&self) -> &XiBounds {
        &self.bounds
    }
    pub fn validity(&self) -> XiValidity {
        self.validity
    }
    pub fn primal_density(&self) -> Option<&DensityLift> {
        self.primal_density.as_ref()
    }
    pub fn dual_density(&self) -> Option<&DensityLift> {
        self.dual_density.as_ref()
    }
    pub fn saturation_verified(&self) -> bool {
        self.saturation_verified
    }
}

#[derive(Debug, Clone, Serialize)]
enum XiComputationKind {
    ExactZero {
        precision_bits: u32,
        half_normalized: bool,
    },
    ValidTieBreaker(XiResult),
    Invalid(XiValidity),
}

/// Outcome constructed only by the canonical evaluator. Serialization is a
/// display projection; it cannot deserialize back into evaluated evidence.
///
/// ```compile_fail
/// use engine_functional::xi::XiComputation;
/// let forged: XiComputation = serde_json::from_str("\"ExactZero\"").unwrap();
/// ```
#[derive(Debug, Clone, Serialize)]
#[serde(transparent)]
pub struct XiComputation {
    kind: XiComputationKind,
}

impl XiComputation {
    pub fn is_exact_zero(&self) -> bool {
        matches!(self.kind, XiComputationKind::ExactZero { .. })
    }
    pub fn result(&self) -> Option<&XiResult> {
        match &self.kind {
            XiComputationKind::ValidTieBreaker(result) => Some(result),
            _ => None,
        }
    }
    /// The bounds on Ξ: a point at zero for an exact repair, `None` if invalid.
    pub fn bounds(&self) -> Option<XiBounds> {
        match &self.kind {
            XiComputationKind::ExactZero {
                precision_bits,
                half_normalized,
            } => Some(XiBounds::zero(*precision_bits, *half_normalized)),
            XiComputationKind::ValidTieBreaker(result) => Some(result.bounds.clone()),
            XiComputationKind::Invalid(_) => None,
        }
    }
    pub fn validity(&self) -> XiValidity {
        match &self.kind {
            XiComputationKind::Invalid(validity) => *validity,
            _ => XiValidity::Valid,
        }
    }
    pub fn matches_phi1(&self, phi1: &crate::phi1::VerifiedExactPhi1) -> bool {
        match &self.kind {
            XiComputationKind::ExactZero { .. } => phi1.value().is_zero(),
            XiComputationKind::ValidTieBreaker(result) => {
                &result.phi1_value == phi1.value()
                    && result.primal_residual == phi1.primal_residual()
                    && result.dual_witness == phi1.dual_witness()
            }
            XiComputationKind::Invalid(_) => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum XiError {
    #[error("a vector entry has a zero denominator")]
    NonFiniteInput,
    #[error("zero mass in density lift")]
    ZeroMass,
    #[error("density lift must have positive mass and a normalized signed probability vector")]
    InvalidDensityLift,
    #[error("precision of {0} bits is outside 1..={max}", max = MAX_PRECISION_BITS)]
    PrecisionOutOfRange(u32),
}

/// The exact rational square root of `q ≥ 0`, if `q` is a rational square.
fn rational_sqrt(q: &Exact) -> Option<Exact> {
    if q.is_negative() {
        return None;
    }
    let (n, d) = (q.numer(), q.denom());
    let (rn, rd): (BigInt, BigInt) = (n.sqrt(), d.sqrt());
    (&rn * &rn == *n && &rd * &rd == *d).then(|| Exact::new(rn, rd))
}

/// An exact enclosure of `√q`: a point when `q` is a rational square,
/// otherwise width at most `2^-bits`.
fn sqrt_bounds(q: &Exact, bits: u32) -> Result<Interval, XiError> {
    if let Some(root) = rational_sqrt(q) {
        return Ok(Interval::point(root));
    }
    sqrt_enclosure(q, bits).map_err(|_| XiError::PrecisionOutOfRange(bits))
}

/// Ξ: Primal-dual density tie-breaker diagnostic, exact on ℚ.
pub struct XiFunctional;

impl XiFunctional {
    /// The exact conditional density lift `ρ(v)`.
    pub fn density_lift(vector: &[Exact]) -> Result<DensityLift, XiError> {
        if vector.iter().any(|value| value.denom().is_zero()) {
            return Err(XiError::NonFiniteInput);
        }
        let total_mass = vector.iter().fold(Exact::zero(), |acc, v| acc + v.abs());
        if total_mass.is_zero() {
            return Err(XiError::ZeroMass);
        }
        Ok(DensityLift {
            signs: vector
                .iter()
                .map(|v| {
                    if v.is_negative() {
                        -1
                    } else if v.is_zero() {
                        0
                    } else {
                        1
                    }
                })
                .collect(),
            probabilities: vector.iter().map(|v| v.abs() / &total_mass).collect(),
            total_mass,
        })
    }

    /// Exact bounds on the trace distance between two pure-state lifts.
    ///
    /// `Ξ_half = √(1 − o²)` with `o = Σ_e s_e √(p_e q_e)`; unhalved is `2 Ξ_half`.
    pub fn pure_state_trace_distance_bounds(
        left: &DensityLift,
        right: &DensityLift,
        precision_bits: u32,
        half_normalized: bool,
    ) -> Result<XiBounds, XiError> {
        if precision_bits == 0 || precision_bits > MAX_PRECISION_BITS {
            return Err(XiError::PrecisionOutOfRange(precision_bits));
        }
        if left.probabilities.len() != right.probabilities.len() {
            return Err(XiError::InvalidDensityLift);
        }
        left.validate()?;
        right.validate()?;
        let mut overlap = Interval::point(Exact::zero());
        for e in 0..left.probabilities.len() {
            let sign = left.signs[e] * right.signs[e];
            if sign == 0 {
                continue;
            }
            let term = sqrt_bounds(
                &(&left.probabilities[e] * &right.probabilities[e]),
                precision_bits,
            )?;
            overlap = if sign > 0 {
                overlap.add(&term)
            } else {
                overlap.sub(&term)
            };
        }
        // Cauchy–Schwarz: |o| ≤ 1 for unit vectors, so clamping loses nothing.
        let one = Exact::one();
        let clamp = |x: &Exact| x.clone().max(-one.clone()).min(one.clone());
        let overlap = Interval::new(clamp(overlap.lo()), clamp(overlap.hi()));
        let overlap_sq = overlap.sq();
        let half_sq_lo = (&one - overlap_sq.hi()).max(Exact::zero());
        let half_sq_hi = (&one - overlap_sq.lo()).max(Exact::zero());
        let half = Interval::new(
            sqrt_bounds(&half_sq_lo, precision_bits)?.lo().clone(),
            sqrt_bounds(&half_sq_hi, precision_bits)?.hi().clone(),
        );
        let (scale, scale_sq) = if half_normalized {
            (Exact::one(), Exact::one())
        } else {
            (engine_kernel::integer(2), engine_kernel::integer(4))
        };
        Ok(XiBounds {
            squared_lower: half_sq_lo * &scale_sq,
            squared_upper: half_sq_hi * &scale_sq,
            lower: half.lo() * &scale,
            upper: half.hi() * &scale,
            precision_bits,
            half_normalized,
        })
    }

    /// Compute Ξ(P,ω) = ‖ρ(h₁*) − ρ(φ*)‖_tr from exact inputs, as exact bounds.
    ///
    /// Every gate is decided on ℚ: Φ₁ = 0 (exact repair, Ξ = 0), equal
    /// lengths, and the primal-dual saturation ⟨φ*, h₁*⟩ = Φ₁.
    pub fn compute(
        primal_residual: &[Exact],
        dual_witness: &[Exact],
        phi1_value: &Exact,
        precision_bits: u32,
        half_normalized: bool,
    ) -> XiComputation {
        XiComputation {
            kind: Self::compute_kind(
                primal_residual,
                dual_witness,
                phi1_value,
                precision_bits,
                half_normalized,
            ),
        }
    }

    fn compute_kind(
        primal_residual: &[Exact],
        dual_witness: &[Exact],
        phi1_value: &Exact,
        precision_bits: u32,
        half_normalized: bool,
    ) -> XiComputationKind {
        if precision_bits == 0 || precision_bits > MAX_PRECISION_BITS {
            return XiComputationKind::Invalid(XiValidity::PrecisionOutOfRange);
        }
        if primal_residual
            .iter()
            .chain(dual_witness)
            .chain(std::iter::once(phi1_value))
            .any(|value| value.denom().is_zero())
            || phi1_value.is_negative()
        {
            return XiComputationKind::Invalid(XiValidity::NonFiniteInput);
        }
        // Φ₁ = 0 is exact repair, and it is decided on ℚ, never by a tolerance.
        if phi1_value.is_zero() {
            return XiComputationKind::ExactZero {
                precision_bits,
                half_normalized,
            };
        }
        if primal_residual.len() != dual_witness.len() {
            return XiComputationKind::Invalid(XiValidity::DensityLiftUndefined);
        }
        // Saturation, decided on ℚ: ⟨φ*, h₁*⟩ = Φ₁ exactly, or Ξ is not admitted.
        let inner_product = primal_residual
            .iter()
            .zip(dual_witness.iter())
            .fold(Exact::zero(), |acc, (p, d)| acc + p * d);
        if inner_product != *phi1_value {
            return XiComputationKind::Invalid(XiValidity::SaturationFailed);
        }
        let (primal_lift, dual_lift) = match (
            Self::density_lift(primal_residual),
            Self::density_lift(dual_witness),
        ) {
            (Ok(p), Ok(d)) => (p, d),
            (Err(XiError::NonFiniteInput), _) | (_, Err(XiError::NonFiniteInput)) => {
                return XiComputationKind::Invalid(XiValidity::NonFiniteInput);
            }
            _ => return XiComputationKind::Invalid(XiValidity::DensityLiftUndefined),
        };
        let bounds = match Self::pure_state_trace_distance_bounds(
            &primal_lift,
            &dual_lift,
            precision_bits,
            half_normalized,
        ) {
            Ok(bounds) => bounds,
            Err(XiError::PrecisionOutOfRange(_)) => {
                return XiComputationKind::Invalid(XiValidity::PrecisionOutOfRange)
            }
            Err(_) => return XiComputationKind::Invalid(XiValidity::DensityLiftUndefined),
        };
        XiComputationKind::ValidTieBreaker(XiResult {
            bounds,
            validity: XiValidity::Valid,
            primal_density: Some(primal_lift),
            dual_density: Some(dual_lift),
            // Established exactly above.
            saturation_verified: true,
            primal_residual: primal_residual.to_vec(),
            dual_witness: dual_witness.to_vec(),
            phi1_value: phi1_value.clone(),
        })
    }
}

// Origin: code/rust/src/functional/src/xi.rs
// Claim: urn:omega:crates_rs:omega-functional:xi:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Exact (BigRational; square roots enclosed by engine_kernel::elementary::sqrt_enclosure)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    const BITS: u32 = 64;

    fn compute(primal: &[Exact], dual: &[Exact], phi1: &Exact, half: bool) -> XiComputationKind {
        XiFunctional::compute(primal, dual, phi1, BITS, half).kind
    }

    fn ex(value: i64) -> Exact {
        engine_kernel::integer(value)
    }

    fn q(n: i64, d: i64) -> Exact {
        engine_kernel::exact(n, d)
    }

    fn bounds(primal: &[Exact], dual: &[Exact], phi1: &Exact, half: bool) -> XiBounds {
        match compute(primal, dual, phi1, half) {
            XiComputationKind::ValidTieBreaker(result) => result.bounds,
            other => panic!("expected a valid tie-breaker, got {other:?}"),
        }
    }

    #[test]
    fn density_lift_is_exact_and_sums_to_one() {
        let lift = XiFunctional::density_lift(&[ex(1), ex(-2), ex(3)]).unwrap();
        assert_eq!(lift.total_mass, ex(6));
        assert_eq!(lift.signs, vec![1, -1, 1]);
        assert_eq!(lift.probabilities, vec![q(1, 6), q(1, 3), q(1, 2)]);
        let total = lift.probabilities.iter().fold(Exact::zero(), |a, p| a + p);
        assert_eq!(total, Exact::one());
    }

    #[test]
    fn test_density_lift_rejects_zero_mass() {
        assert_eq!(
            XiFunctional::density_lift(&[ex(0), ex(0)]),
            Err(XiError::ZeroMass)
        );
    }

    #[test]
    fn test_density_lift_rejects_nan_entries() {
        // The exact analogue of a NaN entry is a zero denominator.
        let undefined = Exact::new_raw(BigInt::one(), BigInt::zero());
        assert_eq!(
            XiFunctional::density_lift(&[ex(1), undefined.clone()]),
            Err(XiError::NonFiniteInput)
        );
        assert!(matches!(
            compute(&[ex(1), undefined], &[ex(1), ex(0)], &ex(1), true),
            XiComputationKind::Invalid(XiValidity::NonFiniteInput)
        ));
    }

    #[test]
    fn density_lift_is_scale_invariant_up_to_global_sign() {
        let a = XiFunctional::density_lift(&[ex(1), ex(2), ex(3)]).unwrap();
        let b = XiFunctional::density_lift(&[ex(-2), ex(-4), ex(-6)]).unwrap();
        assert_eq!(a.probabilities, b.probabilities);
        assert_eq!(b.signs, vec![-1, -1, -1]);
    }

    #[test]
    fn identical_lifts_have_exact_zero_distance() {
        let b = bounds(&[ex(1), ex(0)], &[ex(1), ex(0)], &ex(1), true);
        assert!(b.is_exact());
        assert_eq!(b.exact_value(), Some(&Exact::zero()));
    }

    #[test]
    fn rational_overlap_gives_exact_xi() {
        // M = N = 5, o = 2/5 + 2/5 = 4/5, Ξ² = 9/25, Ξ = 3/5; unhalved 6/5.
        let half = bounds(&[ex(4), ex(1)], &[ex(1), ex(4)], &ex(8), true);
        assert_eq!(half.squared_lower, q(9, 25));
        assert!(half.squared_is_exact());
        assert_eq!(half.exact_value(), Some(&q(3, 5)));
        let full = bounds(&[ex(4), ex(1)], &[ex(1), ex(4)], &ex(8), false);
        assert_eq!(full.squared_lower, q(36, 25));
        assert_eq!(full.exact_value(), Some(&q(6, 5)));
    }

    #[test]
    fn surd_overlap_is_enclosed_by_rational_bounds() {
        // o = √(1/2), so Ξ² = 1/2 and Ξ = √(1/2), both irrational.
        let b = bounds(&[ex(1), ex(0)], &[ex(1), ex(1)], &ex(1), true);
        assert!(b.squared_lower <= q(1, 2) && q(1, 2) <= b.squared_upper);
        assert!(!b.is_exact());
        assert!(&b.lower * &b.lower <= q(1, 2) && q(1, 2) <= &b.upper * &b.upper);
        // Width: one enclosure inside the overlap, one in the final root.
        assert!(&b.upper - &b.lower <= q(1, 1 << 60));
    }

    #[test]
    fn negative_overlap_terms_are_signed() {
        // h = (9, −1), φ = (1, 4): ⟨φ,h⟩ = 5, o = (3 − 2)/√50 = 1/√50, Ξ² = 49/50.
        let b = bounds(&[ex(9), ex(-1)], &[ex(1), ex(4)], &ex(5), true);
        assert!(b.squared_lower <= q(49, 50) && q(49, 50) <= b.squared_upper);
        assert!(&b.squared_upper - &b.squared_lower <= q(1, 1 << 60));
    }

    #[test]
    fn trace_distance_refuses_invalid_density_lifts() {
        let valid = XiFunctional::density_lift(&[ex(1), ex(1)]).unwrap();
        for bad in [
            DensityLift { signs: vec![i8::MIN, 1], ..valid.clone() },
            DensityLift { signs: vec![0, 1], ..valid.clone() },
            DensityLift { probabilities: vec![ex(1), ex(1)], ..valid.clone() },
            DensityLift { probabilities: vec![ex(-1), ex(2)], ..valid.clone() },
            DensityLift { total_mass: ex(0), ..valid.clone() },
        ] {
            let read: DensityLift = serde_json::from_str(&serde_json::to_string(&bad).unwrap())
                .unwrap();
            assert_eq!(
                XiFunctional::pure_state_trace_distance_bounds(&read, &valid, BITS, true),
                Err(XiError::InvalidDensityLift)
            );
        }

        let undefined = DensityLift {
            probabilities: vec![Exact::new_raw(1.into(), 0.into()), q(1, 2)],
            ..valid.clone()
        };
        assert_eq!(
            XiFunctional::pure_state_trace_distance_bounds(&valid, &undefined, BITS, true),
            Err(XiError::NonFiniteInput)
        );
    }

    #[test]
    fn orthogonal_support_gives_exact_one() {
        // Disjoint supports: o = 0, Ξ_half = 1; saturation needs a shared entry,
        // so use the lift bound directly.
        let a = XiFunctional::density_lift(&[ex(1), ex(0)]).unwrap();
        let b = XiFunctional::density_lift(&[ex(0), ex(1)]).unwrap();
        let half = XiFunctional::pure_state_trace_distance_bounds(&a, &b, BITS, true).unwrap();
        assert_eq!(half.exact_value(), Some(&Exact::one()));
        let full = XiFunctional::pure_state_trace_distance_bounds(&a, &b, BITS, false).unwrap();
        assert_eq!(full.exact_value(), Some(&ex(2)));
    }

    #[test]
    fn disjoint_bounds_order_and_overlapping_bounds_do_not() {
        let small = bounds(&[ex(1), ex(0)], &[ex(1), ex(0)], &ex(1), true);
        let large = bounds(&[ex(4), ex(1)], &[ex(1), ex(4)], &ex(8), true);
        assert!(small.certainly_below(&large));
        assert!(!large.certainly_below(&small));
        assert!(!large.certainly_below(&large));
    }

    #[test]
    fn a_sub_tolerance_phi1_is_not_an_exact_repair() {
        let tiny = engine_kernel::exact(1, 100_000_000_000);
        let primal = [ex(1), ex(0)];
        let dual = [ex(1), ex(0)];
        assert!(!matches!(
            compute(&primal, &dual, &tiny, true),
            XiComputationKind::ExactZero { .. }
        ));
        assert!(matches!(
            compute(&primal, &dual, &ex(0), true),
            XiComputationKind::ExactZero { .. }
        ));
    }

    #[test]
    fn test_saturation_failure_blocks_xi_admission() {
        assert!(matches!(
            compute(&[ex(1), ex(0)], &[ex(0), ex(1)], &ex(1), true),
            XiComputationKind::Invalid(XiValidity::SaturationFailed)
        ));
    }

    #[test]
    fn compute_rejects_primal_dual_length_mismatch() {
        assert!(matches!(
            compute(&[ex(1), ex(0)], &[ex(1)], &ex(1), true),
            XiComputationKind::Invalid(XiValidity::DensityLiftUndefined)
        ));
    }

    #[test]
    fn precision_outside_range_is_refused() {
        for bits in [0, MAX_PRECISION_BITS + 1] {
            assert!(matches!(
                XiFunctional::compute(&[ex(1)], &[ex(1)], &ex(1), bits, true).kind,
                XiComputationKind::Invalid(XiValidity::PrecisionOutOfRange)
            ));
        }
    }

    #[test]
    fn exact_zero_reports_point_bounds() {
        let computation = XiFunctional::compute(&[ex(1)], &[ex(0)], &ex(0), BITS, false);
        let b = computation.bounds().unwrap();
        assert!(b.is_exact() && b.lower.is_zero() && !b.half_normalized);
    }
}
