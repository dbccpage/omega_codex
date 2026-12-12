//! Finite witnesses for the monograph. Pure functions, no I/O.

pub mod check;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gauss {
    pub re: i64,
    pub im: i64,
}

impl Gauss {
    pub fn real(re: i64) -> Self {
        Self { re, im: 0 }
    }

    pub fn norm_sq(self) -> i64 {
        self.checked_norm_sq().expect("squared modulus exceeds i64")
    }

    pub fn checked_norm_sq(self) -> Result<i64, WitnessError> {
        let re = self.re.checked_mul(self.re).ok_or(WitnessError::Overflow)?;
        let im = self.im.checked_mul(self.im).ok_or(WitnessError::Overflow)?;
        re.checked_add(im).ok_or(WitnessError::Overflow)
    }

    pub fn add(self, other: Self) -> Self {
        self.checked_add(other).expect("Gaussian sum exceeds i64")
    }

    pub fn checked_add(self, other: Self) -> Result<Self, WitnessError> {
        Ok(Self {
            re: self.re.checked_add(other.re).ok_or(WitnessError::Overflow)?,
            im: self.im.checked_add(other.im).ok_or(WitnessError::Overflow)?,
        })
    }

    pub fn checked_sub(self, other: Self) -> Result<Self, WitnessError> {
        Ok(Self {
            re: self.re.checked_sub(other.re).ok_or(WitnessError::Overflow)?,
            im: self.im.checked_sub(other.im).ok_or(WitnessError::Overflow)?,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    pub num: i64,
    pub den: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessError {
    ZeroMass,
    Empty,
    BadDenominator,
    OutOfRange,
    NotAChannel,
    NotAnAmplitudeMatrix,
    Overflow,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.abs()
}

impl Rational {
    pub fn new(num: i64, den: i64) -> Result<Self, WitnessError> {
        if den == 0 {
            return Err(WitnessError::BadDenominator);
        }
        let (mut n, mut d) = (i128::from(num), i128::from(den));
        if d < 0 {
            n = -n;
            d = -d;
        }
        let g = gcd(n, d);
        Ok(Self {
            num: i64::try_from(n / g).map_err(|_| WitnessError::Overflow)?,
            den: i64::try_from(d / g).map_err(|_| WitnessError::Overflow)?,
        })
    }

    pub fn add(self, other: Self) -> Result<Self, WitnessError> {
        let left = self.num.checked_mul(other.den).ok_or(WitnessError::Overflow)?;
        let right = other.num.checked_mul(self.den).ok_or(WitnessError::Overflow)?;
        let num = left.checked_add(right).ok_or(WitnessError::Overflow)?;
        let den = self.den.checked_mul(other.den).ok_or(WitnessError::Overflow)?;
        Self::new(num, den)
    }
}

impl std::fmt::Display for Rational {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}

/// ℓ1 normalization of squared moduli. This is the Born value re-encoding.
pub fn born_l1_reencoding(amps: &[Gauss]) -> Result<Vec<Rational>, WitnessError> {
    if amps.is_empty() {
        return Err(WitnessError::Empty);
    }
    let weights: Vec<i64> = amps.iter().map(|a| a.checked_norm_sq()).collect::<Result<_, _>>()?;
    let total: i64 = weights.iter().try_fold(0i64, |acc, w| acc.checked_add(*w)).ok_or(WitnessError::Overflow)?;
    if total == 0 {
        return Err(WitnessError::ZeroMass);
    }
    weights
        .into_iter()
        .map(|w| Rational::new(w, total))
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossTerm {
    pub coherent: i64,
    pub l1_sum: i64,
    pub cross: i64,
}

/// Two-path coherent weight against the ℓ1 sum of the separate weights.
pub fn two_path_interference(a: Gauss, b: Gauss) -> Result<CrossTerm, WitnessError> {
    let coherent = a.checked_add(b)?.checked_norm_sq()?;
    let l1_sum = a.checked_norm_sq()?.checked_add(b.checked_norm_sq()?).ok_or(WitnessError::Overflow)?;
    let cross = coherent.checked_sub(l1_sum).ok_or(WitnessError::Overflow)?;
    Ok(CrossTerm {
        coherent,
        l1_sum,
        cross,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatrixRole {
    PureAmplitude,
    PopulationTable,
}

/// Determinant test on a declared 2×2 matrix. A population table is refused:
/// the same four numbers can be a pure amplitude or a table of probabilities.
pub fn factors_on_declared_product(
    role: MatrixRole,
    m: [[i64; 2]; 2],
) -> Result<bool, WitnessError> {
    match role {
        MatrixRole::PopulationTable => Err(WitnessError::NotAnAmplitudeMatrix),
        MatrixRole::PureAmplitude => {
            let ad = m[0][0].checked_mul(m[1][1]).ok_or(WitnessError::Overflow)?;
            let bc = m[0][1].checked_mul(m[1][0]).ok_or(WitnessError::Overflow)?;
            let det = ad.checked_sub(bc).ok_or(WitnessError::Overflow)?;
            Ok(det == 0)
        }
    }
}

pub fn pure_population(amps: [Gauss; 4]) -> [i64; 4] {
    [
        amps[0].norm_sq(),
        amps[1].norm_sq(),
        amps[2].norm_sq(),
        amps[3].norm_sq(),
    ]
}

/// Integer weights of the mixture with equal mass on `00` and on `11`.
pub fn separable_half_mixture_population() -> [i64; 4] {
    [1, 0, 0, 1]
}

pub fn bell_amplitude_population() -> [i64; 4] {
    pure_population([
        Gauss::real(1),
        Gauss::real(0),
        Gauss::real(0),
        Gauss::real(1),
    ])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sector {
    pub a: Gauss,
    pub b: Gauss,
}

pub fn sector_add(left: Sector, right: Sector) -> Result<Sector, WitnessError> {
    Ok(Sector {
        a: left.a.checked_add(right.a)?,
        b: left.b.checked_add(right.b)?,
    })
}

pub fn born_total(sector: Sector) -> Result<i64, WitnessError> {
    sector
        .a
        .checked_norm_sq()?
        .checked_add(sector.b.checked_norm_sq()?)
        .ok_or(WitnessError::Overflow)
}

/// `2 Re(conj(a) b)`, `2 Im(conj(a) b)`, and `|a|² - |b|²`.
pub fn gate_triple(sector: Sector) -> Result<(i64, i64, i64), WitnessError> {
    let re_ab = sector
        .a
        .re
        .checked_mul(sector.b.re)
        .ok_or(WitnessError::Overflow)?
        .checked_add(
            sector
                .a
                .im
                .checked_mul(sector.b.im)
                .ok_or(WitnessError::Overflow)?,
        )
        .ok_or(WitnessError::Overflow)?;
    let im_ab = sector
        .a
        .re
        .checked_mul(sector.b.im)
        .ok_or(WitnessError::Overflow)?
        .checked_sub(
            sector
                .a
                .im
                .checked_mul(sector.b.re)
                .ok_or(WitnessError::Overflow)?,
        )
        .ok_or(WitnessError::Overflow)?;
    let q1 = re_ab.checked_mul(2).ok_or(WitnessError::Overflow)?;
    let q2 = im_ab.checked_mul(2).ok_or(WitnessError::Overflow)?;
    let q3 = sector
        .a
        .checked_norm_sq()?
        .checked_sub(sector.b.checked_norm_sq()?)
        .ok_or(WitnessError::Overflow)?;
    Ok((q1, q2, q3))
}

pub fn competitor(sector: Sector) -> Result<i64, WitnessError> {
    let (q1, q2, q3) = gate_triple(sector)?;
    let a1 = q1.checked_abs().ok_or(WitnessError::Overflow)?;
    let a2 = q2.checked_abs().ok_or(WitnessError::Overflow)?;
    let a3 = q3.checked_abs().ok_or(WitnessError::Overflow)?;
    Ok(a1.max(a2).max(a3))
}

/// Mixer `H(a, b) = (a + b, a - b)`.
pub fn mix(sector: Sector) -> Result<Sector, WitnessError> {
    Ok(Sector {
        a: sector.a.checked_add(sector.b)?,
        b: sector.a.checked_sub(sector.b)?,
    })
}

/// Quarter-turn in the second sector, `S(a, b) = (a, i b)`.
pub fn quarter_turn(sector: Sector) -> Result<Sector, WitnessError> {
    Ok(Sector {
        a: sector.a,
        b: Gauss {
            re: sector.b.im.checked_neg().ok_or(WitnessError::Overflow)?,
            im: sector.b.re,
        },
    })
}

pub fn mix_triple(q: (i64, i64, i64)) -> Result<(i64, i64, i64), WitnessError> {
    Ok((
        q.2.checked_mul(2).ok_or(WitnessError::Overflow)?,
        q.1.checked_mul(-2).ok_or(WitnessError::Overflow)?,
        q.0.checked_mul(2).ok_or(WitnessError::Overflow)?,
    ))
}

pub fn quarter_triple(q: (i64, i64, i64)) -> Result<(i64, i64, i64), WitnessError> {
    Ok((
        q.1.checked_neg().ok_or(WitnessError::Overflow)?,
        q.0,
        q.2,
    ))
}

pub fn reading_paths() -> (Sector, Sector, Sector) {
    (
        Sector {
            a: Gauss::real(1),
            b: Gauss::real(0),
        },
        Sector {
            a: Gauss::real(0),
            b: Gauss::real(1),
        },
        Sector {
            a: Gauss::real(0),
            b: Gauss { re: 0, im: 1 },
        },
    )
}

pub fn third_order(
    value: impl Fn(Sector) -> Result<i64, WitnessError>,
    x: Sector,
    y: Sector,
    z: Sector,
) -> Result<i64, WitnessError> {
    let xy = sector_add(x, y)?;
    let xz = sector_add(x, z)?;
    let yz = sector_add(y, z)?;
    let xyz = sector_add(xy, z)?;
    let mut acc = value(xyz)?;
    acc = acc.checked_sub(value(xy)?).ok_or(WitnessError::Overflow)?;
    acc = acc.checked_sub(value(xz)?).ok_or(WitnessError::Overflow)?;
    acc = acc.checked_sub(value(yz)?).ok_or(WitnessError::Overflow)?;
    acc = acc.checked_add(value(x)?).ok_or(WitnessError::Overflow)?;
    acc = acc.checked_add(value(y)?).ok_or(WitnessError::Overflow)?;
    acc = acc.checked_add(value(z)?).ok_or(WitnessError::Overflow)?;
    Ok(acc)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub weight: i64,
}

fn accumulate(dim: usize, edges: &[Edge], state: &[i64], by_target_filter: bool) -> Result<Vec<i64>, WitnessError> {
    if state.len() != dim || edges.iter().any(|edge| edge.from >= dim || edge.to >= dim) {
        return Err(WitnessError::OutOfRange);
    }
    let mut out = vec![0i64; dim];
    if by_target_filter {
        for target in 0..dim {
            let mut acc = 0i64;
            for edge in edges.iter().filter(|edge| edge.to == target) {
                let term = edge.weight.checked_mul(state[edge.from]).ok_or(WitnessError::Overflow)?;
                acc = acc.checked_add(term).ok_or(WitnessError::Overflow)?;
            }
            out[target] = acc;
        }
    } else {
        for edge in edges {
            let term = edge.weight.checked_mul(state[edge.from]).ok_or(WitnessError::Overflow)?;
            out[edge.to] = out[edge.to].checked_add(term).ok_or(WitnessError::Overflow)?;
        }
    }
    Ok(out)
}

/// Matrix action of a weighted edge list on a state.
pub fn kernel_action(dim: usize, edges: &[Edge], state: &[i64]) -> Result<Vec<i64>, WitnessError> {
    accumulate(dim, edges, state, false)
}

/// One-step path sum: each history is one edge, and the amplitude at the head is the weighted sum.
pub fn path_sum_step(dim: usize, edges: &[Edge], state: &[i64]) -> Result<Vec<i64>, WitnessError> {
    accumulate(dim, edges, state, true)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kraus {
    pub matrix: [[Gauss; 2]; 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KrausResolution {
    pub gram: [[Gauss; 2]; 2],
    pub column_sums: [i64; 2],
}

fn checked_conj_mul(left: Gauss, right: Gauss) -> Result<Gauss, WitnessError> {
    let re = left
        .re
        .checked_mul(right.re)
        .ok_or(WitnessError::Overflow)?
        .checked_add(left.im.checked_mul(right.im).ok_or(WitnessError::Overflow)?)
        .ok_or(WitnessError::Overflow)?;
    let im = left
        .re
        .checked_mul(right.im)
        .ok_or(WitnessError::Overflow)?
        .checked_sub(left.im.checked_mul(right.re).ok_or(WitnessError::Overflow)?)
        .ok_or(WitnessError::Overflow)?;
    Ok(Gauss { re, im })
}

/// Gram `Σ_k A_k† A_k` and the population column sums.
/// Column sums can be 1 while an off-diagonal gram entry is not 0.
pub fn kraus_resolution(ops: &[Kraus]) -> Result<KrausResolution, WitnessError> {
    if ops.is_empty() {
        return Err(WitnessError::Empty);
    }
    let mut gram = [[Gauss::real(0); 2]; 2];
    let mut column_sums = [0i64; 2];
    for op in ops {
        for inn in 0..2 {
            for out in 0..2 {
                column_sums[inn] = column_sums[inn]
                    .checked_add(op.matrix[out][inn].checked_norm_sq()?)
                    .ok_or(WitnessError::Overflow)?;
            }
        }
        for i in 0..2 {
            for j in 0..2 {
                for out in 0..2 {
                    let term = checked_conj_mul(op.matrix[out][i], op.matrix[out][j])?;
                    gram[i][j] = gram[i][j].checked_add(term)?;
                }
            }
        }
    }
    Ok(KrausResolution { gram, column_sums })
}

/// Population shadow `K(out, inn) = Σ_k |⟨out|A_k|inn⟩|²`.
/// Accepted only when the gram is the identity, which forces the column sums to be 1.
pub fn channel_population_shadow(ops: &[Kraus]) -> Result<[[Rational; 2]; 2], WitnessError> {
    let resolution = kraus_resolution(ops)?;
    let resolves = resolution.gram[0][0] == Gauss::real(1)
        && resolution.gram[1][1] == Gauss::real(1)
        && resolution.gram[0][1] == Gauss::real(0)
        && resolution.gram[1][0] == Gauss::real(0)
        && resolution.column_sums == [1, 1];
    if !resolves {
        return Err(WitnessError::NotAChannel);
    }
    let mut nums = [[0i64; 2]; 2];
    for op in ops {
        for out in 0..2 {
            for inn in 0..2 {
                nums[out][inn] = nums[out][inn]
                    .checked_add(op.matrix[out][inn].checked_norm_sq()?)
                    .ok_or(WitnessError::Overflow)?;
            }
        }
    }
    let mut out = [[Rational::new(0, 1)?; 2]; 2];
    for row in 0..2 {
        for col in 0..2 {
            out[row][col] = Rational::new(nums[row][col], 1)?;
        }
    }
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructureCert {
    pub claim_id: String,
    pub derived: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthorityVerdict {
    pub grants_authority: bool,
    pub reviewed_claim: String,
}

/// A structure certificate is reviewed and refused. The claim id is reported; authority is not granted.
pub fn authority_from_structure(cert: &StructureCert) -> AuthorityVerdict {
    AuthorityVerdict {
        grants_authority: false,
        reviewed_claim: cert.claim_id.clone(),
    }
}

/// Integer coordinate of `a + b√2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZSqrt2 {
    pub re: i64,
    pub sq: i64,
}

impl ZSqrt2 {
    pub fn mul(self, other: Self) -> Result<Self, WitnessError> {
        let re_re = self.re.checked_mul(other.re).ok_or(WitnessError::Overflow)?;
        let sq_sq = self.sq.checked_mul(other.sq).ok_or(WitnessError::Overflow)?;
        let cross = sq_sq.checked_mul(2).ok_or(WitnessError::Overflow)?;
        let re_sq = self.re.checked_mul(other.sq).ok_or(WitnessError::Overflow)?;
        let sq_re = self.sq.checked_mul(other.re).ok_or(WitnessError::Overflow)?;
        Ok(Self {
            re: re_re.checked_add(cross).ok_or(WitnessError::Overflow)?,
            sq: re_sq.checked_add(sq_re).ok_or(WitnessError::Overflow)?,
        })
    }

    pub fn conj(self) -> Result<Self, WitnessError> {
        Ok(Self {
            re: self.re,
            sq: self.sq.checked_neg().ok_or(WitnessError::Overflow)?,
        })
    }
}

/// Cleared square of `(-3, -8)`, its Galois image, and the denominator `17²`.
pub fn dw_galois_counterexample() -> Result<(ZSqrt2, ZSqrt2, i64), WitnessError> {
    let element = ZSqrt2 { re: -3, sq: -8 };
    let square = element.mul(element)?;
    let conjugate = square.conj()?;
    let denominator = 17_i64.checked_mul(17).ok_or(WitnessError::Overflow)?;
    Ok((square, conjugate, denominator))
}

/// Integer visibility, distinguishability, and mass: `4*w1*w2*g` and `W² -` that term.
pub fn double_slit_visibility_duality(
    w1: i64,
    w2: i64,
    weight: i64,
    coherence: i64,
) -> Result<(i64, i64, i64), WitnessError> {
    let visibility = 4_i64
        .checked_mul(w1)
        .ok_or(WitnessError::Overflow)?
        .checked_mul(w2)
        .ok_or(WitnessError::Overflow)?
        .checked_mul(coherence)
        .ok_or(WitnessError::Overflow)?;
    let mass = weight.checked_mul(weight).ok_or(WitnessError::Overflow)?;
    let distinguishability = mass.checked_sub(visibility).ok_or(WitnessError::Overflow)?;
    Ok((visibility, distinguishability, mass))
}

/// Cleared rotation populations for `(3, ±4)` under rows `(3, -4)` and `(4, 3)`.
///
/// Returns `(plus_first, plus_second, minus_first, minus_second, cross_plus, cross_minus)`.
/// The matrix and the vector are both cleared of the factor 5, so the products are
/// the numerators over 25 and the population squares are the numerators over 625.
pub fn rotation_population_split() -> Result<(i64, i64, i64, i64, i64, i64), WitnessError> {
    let plus_first = 3_i64
        .checked_mul(3)
        .ok_or(WitnessError::Overflow)?
        .checked_add((-4_i64).checked_mul(4).ok_or(WitnessError::Overflow)?)
        .ok_or(WitnessError::Overflow)?;
    let plus_second = 4_i64
        .checked_mul(3)
        .ok_or(WitnessError::Overflow)?
        .checked_add(3_i64.checked_mul(4).ok_or(WitnessError::Overflow)?)
        .ok_or(WitnessError::Overflow)?;
    let minus_first = 3_i64
        .checked_mul(3)
        .ok_or(WitnessError::Overflow)?
        .checked_add((-4_i64).checked_mul(-4).ok_or(WitnessError::Overflow)?)
        .ok_or(WitnessError::Overflow)?;
    let minus_second = 4_i64
        .checked_mul(3)
        .ok_or(WitnessError::Overflow)?
        .checked_add(3_i64.checked_mul(-4).ok_or(WitnessError::Overflow)?)
        .ok_or(WitnessError::Overflow)?;
    let cross_plus = 2_i64
        .checked_mul(3)
        .ok_or(WitnessError::Overflow)?
        .checked_mul(-4)
        .ok_or(WitnessError::Overflow)?
        .checked_mul(3)
        .ok_or(WitnessError::Overflow)?
        .checked_mul(4)
        .ok_or(WitnessError::Overflow)?;
    let cross_minus = 2_i64
        .checked_mul(3)
        .ok_or(WitnessError::Overflow)?
        .checked_mul(-4)
        .ok_or(WitnessError::Overflow)?
        .checked_mul(3)
        .ok_or(WitnessError::Overflow)?
        .checked_mul(-4)
        .ok_or(WitnessError::Overflow)?;
    Ok((plus_first, plus_second, minus_first, minus_second, cross_plus, cross_minus))
}

/// Detector phase factor `3 - 1` on a cleared diagonal `(3, 1)`, and its square.
pub fn controlled_phase_factor() -> Result<(i64, i64), WitnessError> {
    let factor = 3_i64.checked_sub(1).ok_or(WitnessError::Overflow)?;
    let square = factor.checked_mul(factor).ok_or(WitnessError::Overflow)?;
    Ok((factor, square))
}

/// Eraser pair `(a+pb)²`, `(a-pb)²`, and the flat sum `2(a²+p²b²)`.
pub fn quantum_eraser_flat_sum(amplitude: i64, partner: i64, phase: i64) -> Result<(i64, i64, i64), WitnessError> {
    let signed = phase.checked_mul(partner).ok_or(WitnessError::Overflow)?;
    let plus_base = amplitude.checked_add(signed).ok_or(WitnessError::Overflow)?;
    let minus_base = amplitude.checked_sub(signed).ok_or(WitnessError::Overflow)?;
    let plus = plus_base.checked_mul(plus_base).ok_or(WitnessError::Overflow)?;
    let minus = minus_base.checked_mul(minus_base).ok_or(WitnessError::Overflow)?;
    let amplitude_sq = amplitude.checked_mul(amplitude).ok_or(WitnessError::Overflow)?;
    let phase_sq = phase.checked_mul(phase).ok_or(WitnessError::Overflow)?;
    let partner_sq = partner.checked_mul(partner).ok_or(WitnessError::Overflow)?;
    let inner = amplitude_sq
        .checked_add(phase_sq.checked_mul(partner_sq).ok_or(WitnessError::Overflow)?)
        .ok_or(WitnessError::Overflow)?;
    let flat = inner.checked_mul(2).ok_or(WitnessError::Overflow)?;
    Ok((plus, minus, flat))
}
