//! Tao \(S_6\) Krawczyk collar on the dephased 25-torus, and the five-seed index gate.
//!
//! `TAO_EXPONENT` is the repository's dephased representative of Tao's isolated
//! Hadamard matrix \(S_6 = T_6\). Its free phases are the \(5 \times 5\) block,
//! in cycles `exponent / 3`. The fifteen complex column inner products give
//! thirty real equations \(F\). Their Jacobian at \(S_6\) is \(2\pi J\), where
//! \(J\) has entries in \(\mathbb{Q}(\sqrt{3})\).
//!
//! A computed left inverse \(Y_{\mathrm{alg}} J = I\) and the chord bound
//! \(|e^{i\alpha}-1| \le |\alpha|\) give, on the infinity-norm box of radius
//! \(1/1000\),
//!
//! \[
//! \|I - Y\,DF(x)\|_\infty \le 40\,\pi\,\|Y_{\mathrm{alg}}\|_\infty / 1000 < 1.
//! \]
//!
//! The square map \(G = Y F\) therefore has a unique zero in that box, and so
//! does \(F\). The Eisenstein gram shows the center is a zero. This isolates
//! the dephased Hadamard point. It does not exclude a third basis, it does not
//! color the five atlas seeds, and it does not mint \(MUB(6)=3\).
//!
//! The factor \(40\) is the Lipschitz arithmetic
//! \(10 \cdot 8\pi^2 r / (2\pi) = 40\pi r\): at most ten free partials in a row,
//! and each real partial moves by at most \(8\pi^2 r\) because each of the two
//! unit-modulus factors moves by at most \(2\pi r\). Pairs that touch the fixed
//! first column have fewer partials; the larger count covers them.
//!
//! `balls.tsv` rows `{1912, 1923, 2206, 2312, 2343}` are an index. A proper
//! 5-coloring excludes a subgraph \(K_6\), but those rows do not carry centers,
//! radii, or edges. This module does not read the Arb replay or Stage C.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

use crate::hadamard::{Eisenstein, EisensteinMatrix6, TAO_EXPONENT, TAO_EXPONENT_PERMUTED};
use crate::interval::pi_rational_bounds;

/// Atlas rows named as the five strict seeds. Index identifiers only.
pub const STRICT_SEEDS: [u32; 5] = [1912, 1923, 2206, 2312, 2343];

const HEADER: &str = "ball\tverdict\tscope\tnative_leaves\tnormal_form_leaves\toutside\tdeepest_level\tcertificate_bytes\tsearch_core_hours\tcheck_core_hours\tcheck_wall_seconds\tcertificate_sha256";

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Infinity-norm radius, in phase cycles, of the certified dephased box.
pub fn collar_radius() -> BigRational {
    rat(1, 1000)
}

/// Rational upper bound \(\sqrt{3} < 97/56\), from \(97^2 = 3 \cdot 56^2 + 1\).
pub fn sqrt3_upper() -> BigRational {
    rat(97, 56)
}

/// Elementary upper bound \(\pi < 22/7\) used to name an explicit \(\kappa\).
pub fn pi_elementary_upper() -> BigRational {
    rat(22, 7)
}

/// Elementary lower bound \(\pi > 333/106\).
pub fn pi_elementary_lower() -> BigRational {
    rat(333, 106)
}

/// Element \(a + b\sqrt{3}\) of \(\mathbb{Q}(\sqrt{3})\).
#[derive(Clone, Debug, PartialEq, Eq)]
struct QSqrt {
    rat: BigRational,
    sqrt3: BigRational,
}

impl QSqrt {
    fn zero() -> Self {
        Self {
            rat: rat(0, 1),
            sqrt3: rat(0, 1),
        }
    }

    fn one() -> Self {
        Self {
            rat: rat(1, 1),
            sqrt3: rat(0, 1),
        }
    }

    fn from_ratio(num: i64, den: i64) -> Self {
        Self {
            rat: rat(num, den),
            sqrt3: rat(0, 1),
        }
    }

    fn sqrt3_ratio(num: i64, den: i64) -> Self {
        Self {
            rat: rat(0, 1),
            sqrt3: rat(num, den),
        }
    }

    fn is_zero(&self) -> bool {
        self.rat.is_zero() && self.sqrt3.is_zero()
    }

    fn add(&self, rhs: &Self) -> Self {
        Self {
            rat: &self.rat + &rhs.rat,
            sqrt3: &self.sqrt3 + &rhs.sqrt3,
        }
    }

    fn sub(&self, rhs: &Self) -> Self {
        Self {
            rat: &self.rat - &rhs.rat,
            sqrt3: &self.sqrt3 - &rhs.sqrt3,
        }
    }

    fn neg(&self) -> Self {
        Self {
            rat: -self.rat.clone(),
            sqrt3: -self.sqrt3.clone(),
        }
    }

    fn mul(&self, rhs: &Self) -> Self {
        let three = rat(3, 1);
        Self {
            rat: &self.rat * &rhs.rat + &three * &self.sqrt3 * &rhs.sqrt3,
            sqrt3: &self.rat * &rhs.sqrt3 + &self.sqrt3 * &rhs.rat,
        }
    }

    fn inv(&self) -> Result<Self, String> {
        let three = rat(3, 1);
        let den = &self.rat * &self.rat - &three * &self.sqrt3 * &self.sqrt3;
        if den.is_zero() {
            return Err("division by zero in Q(sqrt(3))".to_string());
        }
        Ok(Self {
            rat: &self.rat / &den,
            sqrt3: (-self.sqrt3.clone()) / &den,
        })
    }

    /// \(|a + b\sqrt{3}| \le |a| + |b| \cdot 97/56\).
    fn abs_upper(&self) -> BigRational {
        self.rat.abs() + self.sqrt3.abs() * sqrt3_upper()
    }
}

fn delta_mod3(later: u8, earlier: u8) -> u8 {
    let later = i16::from(later % 3);
    let earlier = i16::from(earlier % 3);
    u8::try_from((later - earlier).rem_euclid(3)).expect("mod 3 fits in u8")
}

fn omega_re_im(exp: u8) -> (QSqrt, QSqrt) {
    match exp % 3 {
        0 => (QSqrt::from_ratio(1, 1), QSqrt::zero()),
        1 => (QSqrt::from_ratio(-1, 2), QSqrt::sqrt3_ratio(1, 2)),
        _ => (QSqrt::from_ratio(-1, 2), QSqrt::sqrt3_ratio(-1, 2)),
    }
}

/// Algebraic Jacobian \(J\) of \((\operatorname{Re} P_{ab}, \operatorname{Im} P_{ab})\)
/// with the universal factor \(2\pi\) removed. Shape \(30 \times 25\).
fn algebraic_jacobian(exponents: &[[u8; 6]; 6]) -> Vec<Vec<QSqrt>> {
    let mut jac = vec![vec![QSqrt::zero(); 25]; 30];
    let mut pair_index = 0usize;
    for a in 0..6 {
        for b in (a + 1)..6 {
            for j in 1..6 {
                for k in 1..6 {
                    if k != a && k != b {
                        continue;
                    }
                    let variable = (j - 1) * 5 + (k - 1);
                    let (ur, ui) = omega_re_im(delta_mod3(exponents[j][b], exponents[j][a]));
                    let (d_re, d_im) = if k == b {
                        (ui.neg(), ur)
                    } else {
                        (ui, ur.neg())
                    };
                    jac[2 * pair_index][variable] = d_re;
                    jac[2 * pair_index + 1][variable] = d_im;
                }
            }
            pair_index += 1;
        }
    }
    debug_assert_eq!(pair_index, 15);
    jac
}

fn gram(jac: &[Vec<QSqrt>]) -> Vec<Vec<QSqrt>> {
    let mut g = vec![vec![QSqrt::zero(); 25]; 25];
    for c in 0..25 {
        for d in c..25 {
            let mut acc = QSqrt::zero();
            for row in jac {
                acc = acc.add(&row[c].mul(&row[d]));
            }
            g[d][c] = acc.clone();
            g[c][d] = acc;
        }
    }
    g
}

fn invert_25(g: &[Vec<QSqrt>]) -> Result<Vec<Vec<QSqrt>>, String> {
    let n = 25usize;
    let mut augmented = Vec::with_capacity(n);
    for i in 0..n {
        let mut row = g[i].clone();
        for j in 0..n {
            row.push(if i == j {
                QSqrt::one()
            } else {
                QSqrt::zero()
            });
        }
        augmented.push(row);
    }
    for col in 0..n {
        let pivot = (col..n)
            .find(|&row| !augmented[row][col].is_zero())
            .ok_or_else(|| format!("singular Gram column {col}"))?;
        augmented.swap(col, pivot);
        let inv_pivot = augmented[col][col].inv()?;
        for entry in &mut augmented[col] {
            *entry = inv_pivot.mul(entry);
        }
        for row in 0..n {
            if row == col || augmented[row][col].is_zero() {
                continue;
            }
            let factor = augmented[row][col].clone();
            let pivot_row = augmented[col].clone();
            for k in 0..(2 * n) {
                augmented[row][k] = augmented[row][k].sub(&factor.mul(&pivot_row[k]));
            }
        }
    }
    Ok(augmented
        .into_iter()
        .map(|row| row[n..].to_vec())
        .collect())
}

fn left_inverse(jac: &[Vec<QSqrt>]) -> Result<Vec<Vec<QSqrt>>, String> {
    let g_inv = invert_25(&gram(jac))?;
    let mut y = vec![vec![QSqrt::zero(); 30]; 25];
    for i in 0..25 {
        for j in 0..30 {
            let mut acc = QSqrt::zero();
            for k in 0..25 {
                acc = acc.add(&g_inv[i][k].mul(&jac[j][k]));
            }
            y[i][j] = acc;
        }
    }
    for i in 0..25 {
        for j in 0..25 {
            let mut acc = QSqrt::zero();
            for k in 0..30 {
                acc = acc.add(&y[i][k].mul(&jac[k][j]));
            }
            let ok = if i == j {
                acc == QSqrt::one()
            } else {
                acc.is_zero()
            };
            if !ok {
                return Err(format!("left inverse failed at ({i}, {j})"));
            }
        }
    }
    Ok(y)
}

fn infinity_norm_upper(y: &[Vec<QSqrt>]) -> BigRational {
    y.iter()
        .map(|row| {
            row.iter()
                .fold(rat(0, 1), |sum, entry| sum + entry.abs_upper())
        })
        .max()
        .unwrap_or_else(|| rat(0, 1))
}

/// Certified Krawczyk data for one dephased exponent matrix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaoKrawczykBall {
    pub radius: BigRational,
    pub y_infinity_norm_hi: BigRational,
    pub kappa_hi: BigRational,
    pub defect_slope_lo: BigRational,
    pub contracts: bool,
}

/// Left-inverse and Lipschitz check on the dephased box of radius [`collar_radius`].
pub fn certify_krawczyk_ball(exponents: &[[u8; 6]; 6]) -> Result<TaoKrawczykBall, String> {
    if exponents[0] != [0, 0, 0, 0, 0, 0] || (0..6).any(|j| exponents[j][0] != 0) {
        return Err("Krawczyk collar expects a dephased exponent matrix".to_string());
    }
    let center = EisensteinMatrix6 {
        entries: exponents.map(|row| row.map(|k| Eisenstein::omega_pow(usize::from(k)))),
    };
    if !column_gram_is_six_i(&center) {
        return Err("the proposed collar center does not have Gram matrix 6I".to_string());
    }
    if (97i128).pow(2) != 3 * (56i128).pow(2) + 1 {
        return Err("sqrt(3) witness 97/56 failed".to_string());
    }
    let y = left_inverse(&algebraic_jacobian(exponents))?;
    let y_norm = infinity_norm_upper(&y);
    let bounds = pi_rational_bounds();
    let radius = collar_radius();
    let forty = rat(40, 1);
    let kappa = &y_norm * &forty * &bounds.1 * &radius;
    let one = rat(1, 1);
    let contracts = &kappa < &one;
    let slope = if contracts {
        (&one - &kappa) * &rat(2, 1) * &bounds.0 / &y_norm
    } else {
        rat(0, 1)
    };
    Ok(TaoKrawczykBall {
        radius,
        y_infinity_norm_hi: y_norm,
        kappa_hi: kappa,
        defect_slope_lo: slope,
        contracts,
    })
}

fn column_inner(matrix: &EisensteinMatrix6, a: usize, b: usize) -> Eisenstein {
    let mut acc = Eisenstein::ZERO;
    for row in 0..6 {
        acc = acc.add(matrix.entries[row][a].conj().mul(matrix.entries[row][b]));
    }
    acc
}

/// Exact column gram of an Eisenstein Hadamard representative: \(6 I_6\).
pub fn column_gram_is_six_i(matrix: &EisensteinMatrix6) -> bool {
    (0..6).all(|a| {
        (0..6).all(|b| {
            let inner = column_inner(matrix, a, b);
            if a == b {
                inner == Eisenstein::new(6, 0)
            } else {
                inner == Eisenstein::ZERO
            }
        })
    })
}

/// Counts of the 400 corner values of \(R\).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CornerCensus {
    pub zeros: usize,
    pub value_243: usize,
    pub other: usize,
}

pub fn corner_census(matrix: &EisensteinMatrix6) -> CornerCensus {
    let values = matrix.all_400_corner_r_invariants();
    let zeros = values.iter().filter(|&&value| value == 0).count();
    let value_243 = values.iter().filter(|&&value| value == 243).count();
    CornerCensus {
        zeros,
        value_243,
        other: values.len() - zeros - value_243,
    }
}

/// One `balls.tsv` row. Hour columns stay text so the index parser never
/// introduces a binary floating type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrictSeedRow {
    pub ball: u32,
    pub verdict: String,
    pub scope: String,
    pub native_leaves: u64,
    pub normal_form_leaves: u64,
    pub outside: u64,
    pub deepest_level: u64,
    pub certificate_bytes: u64,
    pub sha256: String,
}

fn header_names_geometry(header: &str) -> bool {
    header.split('\t').any(|column| {
        let name = column.to_ascii_lowercase();
        name.contains("center")
            || name.contains("radius")
            || name.contains("theta")
            || name.contains("edge")
            || name.contains("color")
    })
}

fn parse_u64(field: &str, label: &str) -> Result<u64, String> {
    field
        .parse::<u64>()
        .map_err(|_| format!("invalid {label} field {field:?}"))
}

/// Read the five strict-seed rows from the audited twelve-column index.
pub fn parse_strict_seed_index(tsv: &str) -> Result<[StrictSeedRow; 5], String> {
    let mut lines = tsv.lines();
    let header = lines.next().ok_or_else(|| "empty balls index".to_string())?;
    if header != HEADER {
        return Err("balls.tsv header does not match the audited index schema".to_string());
    }
    if header_names_geometry(header) {
        return Err("index header contains geometry or coloring columns".to_string());
    }
    let mut found = Vec::new();
    for line in lines {
        if line.is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() != 12 {
            return Err(format!("index row has {} columns", cols.len()));
        }
        let ball = cols[0]
            .parse::<u32>()
            .map_err(|_| format!("invalid ball field {}", cols[0]))?;
        if !STRICT_SEEDS.contains(&ball) {
            continue;
        }
        let sha = cols[11];
        if sha.len() != 64 || !sha.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            return Err(format!("ball {ball} digest is not 64 hex characters"));
        }
        found.push(StrictSeedRow {
            ball,
            verdict: cols[1].to_string(),
            scope: cols[2].to_string(),
            native_leaves: parse_u64(cols[3], "native_leaves")?,
            normal_form_leaves: parse_u64(cols[4], "normal_form_leaves")?,
            outside: parse_u64(cols[5], "outside")?,
            deepest_level: parse_u64(cols[6], "deepest_level")?,
            certificate_bytes: parse_u64(cols[7], "certificate_bytes")?,
            sha256: sha.to_string(),
        });
    }
    if found.len() != STRICT_SEEDS.len() {
        return Err(format!(
            "expected {} strict-seed rows, found {}",
            STRICT_SEEDS.len(),
            found.len()
        ));
    }
    found.sort_by_key(|row| row.ball);
    if !found.iter().map(|row| row.ball).eq(STRICT_SEEDS) {
        return Err("strict seed IDs differ from the five audited rows".to_string());
    }
    found
        .try_into()
        .map_err(|_| "strict-seed row count mismatch".to_string())
}

/// A proper coloring with colors `{0,1,2,3,4}` makes every edge bichromatic.
/// Any graph that admits one has no subgraph \(K_6\).
pub fn proper_five_coloring(vertex_count: usize, edges: &[(usize, usize)], color: &[usize]) -> bool {
    if color.len() != vertex_count || color.iter().any(|&entry| entry >= 5) {
        return false;
    }
    edges.iter().all(|&(left, right)| {
        left < vertex_count && right < vertex_count && left != right && color[left] != color[right]
    })
}

/// The five index rows do not discharge a perturbed Stage-1/Stage-3 coloring.
///
/// Discharge would require a center, a radius, and a proper 5-coloring of a
/// graph built from those perturbed overlaps. [`StrictSeedRow`] has none of
/// those fields. Closed verdicts and digests stay index facts.
pub fn perturbed_seed_exclusion_discharged(_rows: &[StrictSeedRow; 5]) -> bool {
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn balls_tsv() -> String {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(
            "../../../../../experiments/product_paper_ripper/mub6_classification/evidence/balls.tsv",
        );
        std::fs::read_to_string(&path).unwrap_or_else(|err| panic!("read {}: {err}", path.display()))
    }

    #[test]
    fn tao_s6_krawczyk_ball_and_strict_seed_gate() {
        let mut nonzero_center = TAO_EXPONENT;
        nonzero_center[1][1] = (nonzero_center[1][1] + 1) % 3;
        assert!(certify_krawczyk_ball(&nonzero_center).is_err());
        let canonical = certify_krawczyk_ball(&TAO_EXPONENT).expect("canonical collar");
        assert_eq!(canonical.radius, rat(1, 1000));
        assert_eq!(canonical.y_infinity_norm_hi, rat(683, 168));
        assert!(canonical.contracts);
        assert!(canonical.kappa_hi < rat(1, 1));
        assert!(canonical.kappa_hi < rat(7513, 14700));
        assert!(canonical.defect_slope_lo > rat(1, 2));
        let pi_bounds = pi_rational_bounds();
        assert!(&pi_bounds.0 > &pi_elementary_lower());
        assert!(&pi_bounds.1 < &pi_elementary_upper());

        let permuted = certify_krawczyk_ball(&TAO_EXPONENT_PERMUTED).expect("permuted collar");
        assert!(permuted.contracts, "permuted kappa {}", permuted.kappa_hi);
        assert!(permuted.defect_slope_lo > rat(0, 1));

        let canonical_e = EisensteinMatrix6::tao_t6();
        let permuted_e = EisensteinMatrix6::tao_t6_permuted();
        assert!(column_gram_is_six_i(&canonical_e));
        assert!(column_gram_is_six_i(&permuted_e));
        assert_eq!(
            corner_census(&canonical_e),
            CornerCensus {
                zeros: 40,
                value_243: 360,
                other: 0,
            }
        );
        assert_eq!(
            corner_census(&permuted_e),
            CornerCensus {
                zeros: 40,
                value_243: 360,
                other: 0,
            }
        );
        let fourier = corner_census(&EisensteinMatrix6::fourier_f6());
        assert_eq!(fourier.zeros, 400);
        assert_eq!(fourier.value_243, 0);

        let rows = parse_strict_seed_index(&balls_tsv()).expect("strict-seed index");
        let index = balls_tsv();
        let duplicate = index.lines().map(|line| {
            line.strip_prefix("1923\t").map_or_else(|| line.to_owned(), |tail| format!("1912\t{tail}"))
        }).collect::<Vec<_>>().join("\n");
        assert!(parse_strict_seed_index(&duplicate).is_err());
        let expected = [
            (1912u32, 1u64, 0u64, 0u64, "059b8cf5971fc368441783064949747b3546d0b843b660d9896fc7c1bbbefa5c"),
            (1923, 1, 0, 0, "1ef27e27fdefe7fd555c46a1c234821ed2f9c189c8d21261d62e903c3295c0b6"),
            (2206, 0, 166, 1884160, "c4b90872aabbe688989097e2c3c0b4aa316d8975270df2533f8926e27742c7e1"),
            (2312, 0, 16, 747520, "51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc"),
            (2343, 0, 136, 1351680, "2803d45ac32b2c24b31796d12dbaf7ed91ab9a1ec8a220d57f135942ba9c55da"),
        ];
        for (row, (ball, native, leaves, bytes, sha)) in rows.iter().zip(expected) {
            assert_eq!(row.ball, ball);
            assert_eq!(row.verdict, "CLOSED");
            assert_eq!(row.scope, "all");
            assert_eq!(row.native_leaves, native);
            assert_eq!(row.normal_form_leaves, leaves);
            assert_eq!(row.outside, 0);
            assert_eq!(row.certificate_bytes, bytes);
            assert_eq!(row.sha256, sha);
        }
        assert!(!perturbed_seed_exclusion_discharged(&rows));
        assert!(!header_names_geometry(HEADER));

        let cycle: Vec<(usize, usize)> = (0..5).map(|i| (i, (i + 1) % 5)).collect();
        assert!(proper_five_coloring(5, &cycle, &[0, 1, 2, 3, 4]));
        let k6: Vec<(usize, usize)> = (0..6)
            .flat_map(|left| ((left + 1)..6).map(move |right| (left, right)))
            .collect();
        let mut coloring = [0usize; 6];
        let mut k6_colored = false;
        loop {
            if proper_five_coloring(6, &k6, &coloring) {
                k6_colored = true;
                break;
            }
            let mut digit = 0usize;
            loop {
                if digit == 6 {
                    break;
                }
                coloring[digit] += 1;
                if coloring[digit] < 5 {
                    break;
                }
                coloring[digit] = 0;
                digit += 1;
            }
            if digit == 6 {
                break;
            }
        }
        assert!(!k6_colored);
    }
}
