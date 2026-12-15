// SPDX-License-Identifier: Apache-2.0
// Phase A terms adapted from atlas/papers/006_quantum_mechanics_and_gravity/006_mub/1_mub_omega_extension.
// The projective Newton equations are evaluated using shared Rust arithmetic.

use std::collections::BTreeMap;

use engine_number_theory::fixed_precision::{pslq, BinaryPrecision, RelationSearch};
use engine_quantum_physics::mub::d10_controls::build_d10_product_three_mubs;
use linear_algebra::linear_algebra::complex_matrix::{CVector, C64};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;

use super::d10_gtfoc_cross_validation::{
    canonical_d10_columns, evaluate_d10_candidate, optimize_wall_candidate,
};
use super::d10_wall_status::{d10_wall_status_from, D10WallStatusReport};

const D: usize = 10;
const REAL_D: usize = 2 * D;
const ITERATIONS: usize = 10;
const RELATION_STEPS: usize = 100_000;

/// Ordered targets evaluated by the 7 x 11 = 77 bounded PSLQ relation searches.
pub const D10_PSLQ_TARGETS: [&str; 7] = [
    "W",
    "one_minus_W",
    "mu",
    "lam_plus",
    "lam_minus",
    "schmidt_det",
    "schmidt_disc",
];

/// Decimal-digit margin subtracted from working precision `dps` for PSLQ tolerance `10^-(dps - 30)`.
pub const D10_PSLQ_TOLERANCE_OFFSET: u32 = 30;

/// Recorded historical 460-digit stationarity residual reference.
pub const D10_RECORDED_460_RESIDUAL_REF: &str = "4.6721e-462";

type RealVector = [BigInt; REAL_D];
type Projections = Vec<(RealVector, RealVector)>;

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PslqOutcome {
    Candidate { coefficients: Vec<String> },
    CoefficientLimit,
    IterationLimit,
    PrecisionExhausted,
}

impl From<RelationSearch> for PslqOutcome {
    fn from(result: RelationSearch) -> Self {
        match result {
            RelationSearch::Candidate(values) => Self::Candidate {
                coefficients: values.iter().map(ToString::to_string).collect(),
            },
            RelationSearch::CoefficientLimit => Self::CoefficientLimit,
            RelationSearch::IterationLimit => Self::IterationLimit,
            RelationSearch::PrecisionExhausted => Self::PrecisionExhausted,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct D10PslqBoundTerm {
    pub family: &'static str,
    pub basis_description: &'static str,
    pub max_degree: usize,
    pub coefficient_cap: u64,
    pub max_iterations: usize,
}

/// Explicit degree, radical-basis, coefficient-cap, and iteration terms for each of the
/// 11 PSLQ search templates applied to every target in `D10_PSLQ_TARGETS` (7 x 11 = 77 total).
pub fn d10_pslq_bound_terms() -> Vec<D10PslqBoundTerm> {
    vec![
        D10PslqBoundTerm {
            family: "minpoly_deg2",
            basis_description: "1, x, x^2",
            max_degree: 2,
            coefficient_cap: 10u64.pow(14),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "minpoly_deg4",
            basis_description: "1, x, ..., x^4",
            max_degree: 4,
            coefficient_cap: 10u64.pow(10),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "minpoly_deg8",
            basis_description: "1, x, ..., x^8",
            max_degree: 8,
            coefficient_cap: 10u64.pow(6),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "minpoly_deg16",
            basis_description: "1, x, ..., x^16",
            max_degree: 16,
            coefficient_cap: 10u64.pow(4),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "linear_sqrt[2, 5, 10]",
            basis_description: "x, 1, sqrt(2), sqrt(5), sqrt(10)",
            max_degree: 1,
            coefficient_cap: 10u64.pow(12),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "linear_sqrt[2, 5, 10, 6, 15, 30]",
            basis_description: "x, 1, sqrt(2), sqrt(5), sqrt(10), sqrt(6), sqrt(15), sqrt(30)",
            max_degree: 1,
            coefficient_cap: 10u64.pow(10),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "linear_sqrt[5]",
            basis_description: "x, 1, sqrt(5)",
            max_degree: 1,
            coefficient_cap: 10u64.pow(14),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "linear_sqrt[2]",
            basis_description: "x, 1, sqrt(2)",
            max_degree: 1,
            coefficient_cap: 10u64.pow(14),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "quad_over_sqrt2",
            basis_description: "x^2, x, 1, sqrt(2)*x^2, sqrt(2)*x, sqrt(2)",
            max_degree: 2,
            coefficient_cap: 10u64.pow(8),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "quad_over_sqrt5",
            basis_description: "x^2, x, 1, sqrt(5)*x^2, sqrt(5)*x, sqrt(5)",
            max_degree: 2,
            coefficient_cap: 10u64.pow(8),
            max_iterations: RELATION_STEPS,
        },
        D10PslqBoundTerm {
            family: "quad_over_sqrt10",
            basis_description: "x^2, x, 1, sqrt(10)*x^2, sqrt(10)*x, sqrt(10)",
            max_degree: 2,
            coefficient_cap: 10u64.pow(8),
            max_iterations: RELATION_STEPS,
        },
    ]
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct D10CriticalRaySummary {
    pub working_decimal_digits: u32,
    pub newton_steps: usize,
    pub wall: String,
    pub multiplier: String,
    pub schmidt_plus: String,
    pub schmidt_minus: String,
    pub schmidt_determinant: String,
    pub schmidt_discriminant: String,
    pub stationarity_residual: String,
    pub stationarity_bound_satisfied: bool,
    pub agrees_with_archived_precision: bool,
    pub recorded_460_digit_residual_reference: &'static str,
}

#[derive(Debug, Serialize)]
pub struct D10PhaseAReplay {
    pub working_decimal_digits: u32,
    pub newton_steps: usize,
    pub wall: String,
    pub multiplier: String,
    pub schmidt_plus: String,
    pub schmidt_minus: String,
    pub schmidt_determinant: String,
    pub schmidt_discriminant: String,
    pub stationarity_residual: String,
    pub agrees_with_archived_precision: bool,
    pub searches: BTreeMap<&'static str, BTreeMap<String, PslqOutcome>>,
    pub fixer_alignment_tolerance: f64,
    pub polished_ray_census: D10WallStatusReport,
}

fn product_columns(precision: &BinaryPrecision) -> Projections {
    let one = precision.from_integer(1);
    let s2 = precision.sqrt(&precision.from_integer(2));
    let s5 = precision.sqrt(&precision.from_integer(5));
    let s6 = precision.sqrt(&precision.from_integer(6));
    let sin18 = (&s5 - &one) >> 2;
    let cos18 = precision.sqrt(&(&one - precision.mul(&sin18, &sin18)));
    let sin15 = (&s6 - &s2) >> 2;
    let cos15 = (&s6 + &s2) >> 2;
    // The standard embedding of zeta_120 has argument 18° - 15°.
    let u = precision.mul(&cos18, &cos15) + precision.mul(&sin18, &sin15);
    let v = precision.mul(&sin18, &cos15) - precision.mul(&cos18, &sin15);
    let mut powers = Vec::with_capacity(32);
    let (mut c, mut s) = (one, BigInt::zero());
    for _ in 0..32 {
        powers.push((c.clone(), s.clone()));
        (c, s) = (
            precision.mul(&c, &u) - precision.mul(&s, &v),
            precision.mul(&c, &v) + precision.mul(&s, &u),
        );
    }
    build_d10_product_three_mubs()
        .into_iter()
        .flatten()
        .map(|column| {
            let evaluated: Vec<_> = column
                .iter()
                .map(|entry| {
                    let mut out = (BigInt::zero(), BigInt::zero());
                    for (factor, (cos, sin)) in entry.a.iter().zip(&powers) {
                        if !factor.is_zero() {
                            let scaled = precision.from_ratio(factor);
                            out.0 += precision.mul(&scaled, cos);
                            out.1 += precision.mul(&scaled, sin);
                        }
                    }
                    out
                })
                .collect();
            let real = std::array::from_fn(|k| {
                if k < D {
                    evaluated[k].0.clone()
                } else {
                    evaluated[k - D].1.clone()
                }
            });
            let imag = std::array::from_fn(|k| {
                if k < D {
                    -&evaluated[k].1
                } else {
                    evaluated[k - D].0.clone()
                }
            });
            (real, imag)
        })
        .collect()
}

fn dot(precision: &BinaryPrecision, u: &[BigInt], v: &[BigInt]) -> BigInt {
    u.iter()
        .zip(v)
        .filter(|(a, b)| !a.is_zero() && !b.is_zero())
        .map(|(a, b)| precision.mul(a, b))
        .sum()
}

struct WallDerivatives {
    norm: BigInt,
    polynomial: BigInt,
    quartic_gradient: RealVector,
    projection_gradients: Vec<(BigInt, RealVector)>,
}

fn derivatives(
    precision: &BinaryPrecision,
    columns: &Projections,
    state: &RealVector,
) -> WallDerivatives {
    let mut polynomial = BigInt::zero();
    let mut quartic_gradient: RealVector = std::array::from_fn(|_| BigInt::zero());
    let mut projection_gradients = Vec::with_capacity(columns.len());
    for (real, imag) in columns {
        let a = dot(precision, real, state);
        let b = dot(precision, imag, state);
        let probability = precision.mul(&a, &a) + precision.mul(&b, &b);
        polynomial += precision.mul(&probability, &probability);
        let gradient: RealVector =
            std::array::from_fn(|k| precision.mul(&a, &real[k]) + precision.mul(&b, &imag[k]));
        for (sum, derivative) in quartic_gradient.iter_mut().zip(&gradient) {
            *sum += precision.mul(&probability, derivative);
        }
        projection_gradients.push((probability, gradient));
    }
    WallDerivatives {
        norm: dot(precision, state, state),
        polynomial,
        quartic_gradient,
        projection_gradients,
    }
}

impl WallDerivatives {
    fn residual(&self, p: &BinaryPrecision, state: &RealVector, k: usize) -> BigInt {
        p.mul(&self.norm, &self.quartic_gradient[k]) - p.mul(&self.polynomial, &state[k])
    }

    fn jacobian(
        &self,
        p: &BinaryPrecision,
        state: &RealVector,
        columns: &Projections,
        row: usize,
        col: usize,
    ) -> BigInt {
        let mut second = BigInt::zero();
        for ((a, b), (probability, gradient)) in columns.iter().zip(&self.projection_gradients) {
            let projection = p.mul(&a[row], &a[col]) + p.mul(&b[row], &b[col]);
            second += 2 * p.mul(&gradient[row], &gradient[col]) + p.mul(probability, &projection);
        }
        let mut result = p.mul(&self.norm, &second)
            + 2 * p.mul(&state[col], &self.quartic_gradient[row])
            - 4 * p.mul(&state[row], &self.quartic_gradient[col]);
        if row == col {
            result -= &self.polynomial;
        }
        result
    }
}

fn polish(
    precision: &BinaryPrecision,
    columns: &Projections,
) -> Result<(RealVector, usize), &'static str> {
    let candidate = optimize_wall_candidate(&canonical_d10_columns());
    let axis = (0..D)
        .max_by(|&a, &b| candidate[a].norm_sqr().total_cmp(&candidate[b].norm_sqr()))
        .ok_or("empty d=10 seed")?;
    let pivot = candidate[axis];
    if pivot.norm_sqr() == 0.0 {
        return Err("degenerate d=10 seed");
    }
    let mut state: RealVector = std::array::from_fn(|i| {
        let z = candidate[i % D] / pivot;
        let component = if i < D { z.re } else { z.im };
        precision
            .from_ratio(&BigRational::from_float(component).expect("finite d=10 numerical seed"))
    });
    state[axis] = precision.from_integer(1);
    state[axis + D] = BigInt::zero();
    let free: Vec<_> = (0..REAL_D)
        .filter(|&i| i != axis && i != axis + D)
        .collect();
    // Solve N B(x)x - P(x)x = 0 in the chart x_axis = 1. Here N is
    // the squared norm and P is the homogeneous fourth-power overlap sum.
    for step in 0..ITERATIONS {
        let data = derivatives(precision, columns, &state);
        let rhs: Vec<_> = free
            .iter()
            .map(|&k| -data.residual(precision, &state, k))
            .collect();
        if rhs.iter().all(Zero::is_zero) {
            return Ok((state, step));
        }
        let jacobian = free
            .iter()
            .map(|&k| {
                free.iter()
                    .map(|&l| data.jacobian(precision, &state, columns, k, l))
                    .collect()
            })
            .collect();
        let update = precision
            .solve_linear(jacobian, rhs)
            .ok_or("d=10 projective Newton Jacobian is singular")?;
        for (i, delta) in free.iter().zip(update) {
            state[*i] += delta;
        }
    }
    Ok((state, ITERATIONS))
}

fn pow10(exp: u32) -> BigInt {
    BigInt::from(10).pow(exp)
}

fn display(precision: &BinaryPrecision, value: &BigInt, digits: u32) -> String {
    if value.is_zero() {
        return "0".into();
    }
    let ratio = precision.to_ratio(value);
    let n = ratio.numer().abs();
    let d = ratio.denom();
    let mut exp = n.to_str_radix(10).len() as i32 - d.to_str_radix(10).len() as i32;
    let fits = if exp < 0 {
        &n * pow10((-exp) as u32) >= *d
    } else {
        n >= d * pow10(exp as u32)
    };
    if !fits {
        exp -= 1;
    }
    let scale = digits as i32 - 1 - exp;
    let (num, den) = if scale >= 0 {
        (n * pow10(scale as u32), d.clone())
    } else {
        (n, d * pow10((-scale) as u32))
    };
    let rounded: BigInt = (2 * num + &den) / (2 * den);
    let mut coefficient = rounded.to_string();
    if coefficient.len() > digits as usize {
        exp += 1;
        coefficient.truncate(digits as usize);
    }
    let sign = if value.is_negative() { "-" } else { "" };
    if !(-6..0).contains(&exp) {
        let (leading, tail) = coefficient.split_at(1);
        return format!("{sign}{leading}.{tail}e{exp}");
    }
    format!("{sign}0.{}{coefficient}", "0".repeat((-exp - 1) as usize))
}

fn hunt(
    precision: &BinaryPrecision,
    target: &BigInt,
    tolerance: &BigInt,
) -> BTreeMap<String, PslqOutcome> {
    let one = precision.from_integer(1);
    let mut results = BTreeMap::new();
    let mut search = |name, values: Vec<BigInt>, cap| {
        results.insert(
            name,
            pslq(precision, &values, tolerance, cap, RELATION_STEPS).into(),
        );
    };
    let mut powers = vec![one.clone()];
    for i in 0..16 {
        powers.push(precision.mul(&powers[i], target));
    }
    for (degree, limit) in [
        (2, 10u64.pow(14)),
        (4, 10u64.pow(10)),
        (8, 10u64.pow(6)),
        (16, 10u64.pow(4)),
    ] {
        search(
            format!("minpoly_deg{degree}"),
            powers[..=degree].to_vec(),
            limit,
        );
    }
    for (radicands, limit) in [
        (&[2, 5, 10][..], 10u64.pow(12)),
        (&[2, 5, 10, 6, 15, 30][..], 10u64.pow(10)),
        (&[5][..], 10u64.pow(14)),
        (&[2][..], 10u64.pow(14)),
    ] {
        let mut values = vec![target.clone(), one.clone()];
        values.extend(
            radicands
                .iter()
                .map(|&n| precision.sqrt(&precision.from_integer(n))),
        );
        search(format!("linear_sqrt{radicands:?}"), values, limit);
    }
    for radicand in [2, 5, 10] {
        let root = precision.sqrt(&precision.from_integer(radicand));
        search(
            format!("quad_over_sqrt{radicand}"),
            vec![
                powers[2].clone(),
                target.clone(),
                one.clone(),
                precision.mul(&root, &powers[2]),
                precision.mul(&root, target),
                root,
            ],
            10u64.pow(8),
        );
    }
    results
}

struct PolishedD10Ray {
    precision: BinaryPrecision,
    wall: BigInt,
    one_minus: BigInt,
    mu: BigInt,
    plus: BigInt,
    minus: BigInt,
    determinant: BigInt,
    discriminant: BigInt,
    summary: D10CriticalRaySummary,
    fixer_alignment_tolerance: f64,
    polished_ray_census: D10WallStatusReport,
}

fn polish_d10_critical_ray_internal(dps: u32) -> Result<PolishedD10Ray, &'static str> {
    if !(60..=1000).contains(&dps) {
        return Err("Phase A working precision must be between 60 and 1000 decimal digits");
    }
    let precision = BinaryPrecision::new(((dps as usize + 28) * 3322).div_ceil(1000));
    let cols = product_columns(&precision);
    let (state, newton_steps) = polish(&precision, &cols)?;
    let data = derivatives(&precision, &cols, &state);
    let one = precision.from_integer(1);
    let norm4 = precision.mul(&data.norm, &data.norm);
    let normalized_polynomial = precision.div(&data.polynomial, &norm4);
    let mu = &normalized_polynomial - precision.from_ratio(&BigRational::new(3.into(), 10.into()));
    let wall = &one
        - precision.div(
            &mu,
            &precision.from_ratio(&BigRational::new(9.into(), 10.into())),
        );
    let norm5 = precision.mul(&norm4, &precision.sqrt(&data.norm));
    let residual: Vec<_> = (0..REAL_D)
        .map(|k| precision.div(&data.residual(&precision, &state, k), &norm5))
        .collect();
    let stationarity = (0..D)
        .map(|i| {
            let a = &residual[i];
            let b = &residual[i + D];
            (a * a + b * b).sqrt()
        })
        .max()
        .ok_or("missing stationarity residual")?;
    let stationarity_tolerance = precision.from_ratio(&BigRational::new(BigInt::one(), pow10(dps)));
    if stationarity >= stationarity_tolerance {
        return Err("Phase A did not converge at the requested working precision");
    }

    let (mut norm_a, mut norm_b, mut re, mut im) = (
        BigInt::zero(),
        BigInt::zero(),
        BigInt::zero(),
        BigInt::zero(),
    );
    for i in 0..5 {
        let (a, b, c, d) = (&state[i], &state[i + D], &state[i + 5], &state[i + D + 5]);
        norm_a += precision.mul(a, a) + precision.mul(b, b);
        norm_b += precision.mul(c, c) + precision.mul(d, d);
        re += precision.mul(a, c) + precision.mul(b, d);
        im += precision.mul(b, c) - precision.mul(a, d);
    }
    let determinant = precision.div(
        &(precision.mul(&norm_a, &norm_b) - precision.mul(&re, &re) - precision.mul(&im, &im)),
        &norm4,
    );
    let discriminant = &one - &determinant * 4i64;
    if discriminant.is_negative() {
        return Err("Phase A Schmidt discriminant is negative");
    }
    let split = precision.sqrt(&discriminant);
    let plus = (&one + &split) >> 1;
    let minus = (&one - &split) >> 1;
    let one_minus = &one - &wall;

    let wall_str = display(&precision, &wall, dps.min(120));
    let multiplier_str = display(&precision, &mu, dps.min(120));
    let schmidt_plus_str = display(&precision, &plus, dps.min(80));
    let schmidt_minus_str = display(&precision, &minus, dps.min(80));
    let schmidt_determinant_str = display(&precision, &determinant, dps.min(80));
    let schmidt_discriminant_str = display(&precision, &discriminant, dps.min(80));
    let agrees_with_archived_precision = wall_str
        .starts_with("0.97755431851875490276454704693251647853249812917200196063501")
        && multiplier_str
            .starts_with("0.02020111333312058751190765776073516932075168374519823542848")
        && schmidt_plus_str
            .starts_with("0.60467883175566703560017752773725510572955992452263803168336")
        && schmidt_minus_str
            .starts_with("0.39532116824433296439982247226274489427044007547736196831663");
    let mut rounded = Vec::with_capacity(D);
    for k in 0..D {
        let re_f = precision
            .to_ratio(&state[k])
            .to_f64()
            .ok_or("d=10 ray real component out of range")?;
        let im_f = precision
            .to_ratio(&state[k + D])
            .to_f64()
            .ok_or("d=10 ray imaginary component out of range")?;
        rounded.push(C64::new(re_f, im_f));
    }
    let fixer_alignment_tolerance = 1e-9;
    let polished_ray_census = d10_wall_status_from(&evaluate_d10_candidate(
        &CVector::from_vec(rounded),
        fixer_alignment_tolerance,
    ));
    let summary = D10CriticalRaySummary {
        working_decimal_digits: dps,
        newton_steps,
        wall: wall_str,
        multiplier: multiplier_str,
        schmidt_plus: schmidt_plus_str,
        schmidt_minus: schmidt_minus_str,
        schmidt_determinant: schmidt_determinant_str,
        schmidt_discriminant: schmidt_discriminant_str,
        stationarity_residual: display(&precision, &stationarity, 5),
        stationarity_bound_satisfied: true,
        agrees_with_archived_precision,
        recorded_460_digit_residual_reference: D10_RECORDED_460_RESIDUAL_REF,
    };
    Ok(PolishedD10Ray {
        precision,
        wall,
        one_minus,
        mu,
        plus,
        minus,
        determinant,
        discriminant,
        summary,
        fixer_alignment_tolerance,
        polished_ray_census,
    })
}

/// Polish the d=10 canonical-triple critical ray to `dps` decimal digits and evaluate its
/// full 72,000-element `Cl(2) tensor Cl(5)` stabilizer census without executing the 77 PSLQ loops.
pub fn polish_d10_critical_ray(
    dps: u32,
) -> Result<(D10CriticalRaySummary, D10WallStatusReport), &'static str> {
    let polished = polish_d10_critical_ray_internal(dps)?;
    Ok((polished.summary, polished.polished_ray_census))
}

/// Reproduce the numerical Phase A on the declared three product bases.
/// A bounded relation search records evidence about the supplied candidate.
pub fn replay_d10_phase_a(dps: u32) -> Result<D10PhaseAReplay, &'static str> {
    let polished = polish_d10_critical_ray_internal(dps)?;
    let tolerance = polished.precision.from_ratio(&BigRational::new(
        BigInt::one(),
        pow10(dps - D10_PSLQ_TOLERANCE_OFFSET),
    ));
    let targets = [
        (D10_PSLQ_TARGETS[0], &polished.wall),
        (D10_PSLQ_TARGETS[1], &polished.one_minus),
        (D10_PSLQ_TARGETS[2], &polished.mu),
        (D10_PSLQ_TARGETS[3], &polished.plus),
        (D10_PSLQ_TARGETS[4], &polished.minus),
        (D10_PSLQ_TARGETS[5], &polished.determinant),
        (D10_PSLQ_TARGETS[6], &polished.discriminant),
    ];
    let searches = targets
        .into_iter()
        .map(|(name, x)| (name, hunt(&polished.precision, x, &tolerance)))
        .collect();
    Ok(D10PhaseAReplay {
        working_decimal_digits: polished.summary.working_decimal_digits,
        newton_steps: polished.summary.newton_steps,
        wall: polished.summary.wall,
        multiplier: polished.summary.multiplier,
        schmidt_plus: polished.summary.schmidt_plus,
        schmidt_minus: polished.summary.schmidt_minus,
        schmidt_determinant: polished.summary.schmidt_determinant,
        schmidt_discriminant: polished.summary.schmidt_discriminant,
        stationarity_residual: polished.summary.stationarity_residual,
        agrees_with_archived_precision: polished.summary.agrees_with_archived_precision,
        searches,
        fixer_alignment_tolerance: polished.fixer_alignment_tolerance,
        polished_ray_census: polished.polished_ray_census,
    })
}
