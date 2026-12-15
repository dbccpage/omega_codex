//! Tao \(S_6\) Krawczyk collar on the dephased 25-torus, and the five-seed index gate.
//!
//! `TAO_EXPONENT` is the repository's dephased representative of Tao's isolated
//! Hadamard matrix \(S_6 = T_6\). Its free phases are the \(5 \times 5\) block,
//! in cycles `exponent / 3`. The fifteen complex column inner products give
//! thirty real equations \(F\). Their Jacobian at \(S_6\) is \(2\pi J\), where
//! \(J\) has entries in \(\mathbb{Q}(\sqrt{3})\).
//!
//! The integer 40 is a row count applied to a per-entry change. At most ten
//! free partials appear in a row of \(J\). Pairs that touch the fixed first
//! column have fewer partials; the larger count covers them.
//!
//! Each partial is a cycle derivative. Two free phases move by at most \(r\)
//! in cycle units, so their relative angle moves by at most \(4\pi r\). The
//! chord bound \(|e^{i\alpha}-1| \le |\alpha|\) is what bounds that chord by
//! \(4\pi r\). The change of the cycle derivative is \(2\pi\) times the chord,
//! hence at most \(2\pi \cdot 4\pi r = 8\pi^2 r\). The chord bound is the
//! source of \(8\pi^2 r\). It is not the source of the integer 40. Two arc
//! lengths \(2\pi r\) are not \(8\pi^2 r\).
//!
//! \(J\) is \(DF/(2\pi)\), so one row of \(J\) moves by at most
//! \((10/(2\pi)) \cdot 8\pi^2 r = 40\pi r\). `certify_krawczyk_ball` sets
//! \(\kappa = 40 \cdot \pi_{\mathrm{hi}} \cdot \|Y_{\mathrm{alg}}\|_\infty \cdot r\)
//! with \(\pi_{\mathrm{hi}}\) from `pi_rational_bounds()` (Machin) and radius
//! \(r = 1/1000\). This \(\kappa\) is that row estimate times
//! \(\|Y_{\mathrm{alg}}\|_\infty\). The comparison \(\pi < 22/7\) then gives
//! \(\kappa \le 7513/14700 < 1\) at the canonical norm \(683/168\). That fraction
//! is an outer comparison, not the stored `kappa_hi`. The defect slope uses the
//! Machin lower bound on \(\pi\), not \(333/106\).
//!
//! Under this estimate, \(\kappa < 1\) bounds \(\|I - Y_{\mathrm{alg}} J(x)\|_\infty\).
//! With the defect slope above \(1/2\), the square map \(G = Y F\) has a unique
//! zero in the box, and so does \(F\). The Eisenstein gram shows the center is
//! a zero. `isolates_dephased_hadamard_center` returns those three checks. They
//! do not exclude a third basis, they do not color the five atlas seeds, and
//! they do not mint \(MUB(6)=3\).
//!
//! `balls.tsv` rows `{1912, 1923, 2206, 2312, 2343}` are an index. A proper
//! 5-coloring excludes a subgraph \(K_6\), but those rows do not carry centers,
//! radii, or edges. This module does not read the Arb replay or Stage C.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

use crate::n6_cover::hadamard::{Eisenstein, EisensteinMatrix6};
use crate::n6_cover::interval::pi_rational_bounds;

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
    match (later - earlier).rem_euclid(3) {
        0 => 0,
        1 => 1,
        _ => 2,
    }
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
            for (j, exp_row) in exponents.iter().enumerate().skip(1) {
                for k in 1..6 {
                    if k != a && k != b {
                        continue;
                    }
                    let variable = (j - 1) * 5 + (k - 1);
                    let (ur, ui) = omega_re_im(delta_mod3(exp_row[b], exp_row[a]));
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
    for (i, grow) in g.iter().enumerate() {
        let mut row = grow.clone();
        for j in 0..n {
            row.push(if i == j { QSqrt::one() } else { QSqrt::zero() });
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
    Ok(augmented.into_iter().map(|row| row[n..].to_vec()).collect())
}

fn left_inverse(jac: &[Vec<QSqrt>]) -> Result<Vec<Vec<QSqrt>>, String> {
    let g_inv = invert_25(&gram(jac))?;
    let mut y = vec![vec![QSqrt::zero(); 30]; 25];
    for (i, y_row) in y.iter_mut().enumerate() {
        for (j, y_entry) in y_row.iter_mut().enumerate() {
            *y_entry = g_inv[i]
                .iter()
                .zip(jac[j].iter())
                .fold(QSqrt::zero(), |acc, (g_entry, jac_entry)| {
                    acc.add(&g_entry.mul(jac_entry))
                });
        }
    }
    let jac_columns: Vec<Vec<QSqrt>> = (0..25)
        .map(|j| (0..30).map(|k| jac[k][j].clone()).collect())
        .collect();
    for (i, y_row) in y.iter().enumerate() {
        for (j, column) in jac_columns.iter().enumerate() {
            let mut acc = QSqrt::zero();
            for (k, y_entry) in y_row.iter().enumerate() {
                acc = acc.add(&y_entry.mul(&column[k]));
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
    if !column_gram_is_six_i(&eisenstein_from_exponents(exponents)) {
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
    let contracts = kappa < one;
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
    let header = lines
        .next()
        .ok_or_else(|| "empty balls index".to_string())?;
    if header_names_geometry(header) {
        return Err("index header contains geometry or coloring columns".to_string());
    }
    if header != HEADER {
        return Err("balls.tsv header does not match the audited index schema".to_string());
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
pub fn proper_five_coloring(
    vertex_count: usize,
    edges: &[(usize, usize)],
    color: &[usize],
) -> bool {
    if color.len() != vertex_count || color.iter().any(|&entry| entry >= 5) {
        return false;
    }
    edges.iter().all(|&(left, right)| {
        left < vertex_count && right < vertex_count && left != right && color[left] != color[right]
    })
}

/// Exhaustive search for a proper coloring by `{0,1,2,3,4}`.
///
/// `vertex_count` outside `1..=6` returns `false` without searching.
/// `5^6 = 15625` is the largest loop this runs.
pub fn admits_proper_five_coloring(vertex_count: usize, edges: &[(usize, usize)]) -> bool {
    if !(1..=6).contains(&vertex_count) {
        return false;
    }
    let mut color = [0usize; 6];
    loop {
        if proper_five_coloring(vertex_count, edges, &color[..vertex_count]) {
            return true;
        }
        let mut digit = 0usize;
        loop {
            if digit == vertex_count {
                return false;
            }
            color[digit] += 1;
            if color[digit] < 5 {
                break;
            }
            color[digit] = 0;
            digit += 1;
        }
    }
}

/// `true` when some coloring of `K_6` by `{0,1,2,3,4}` is proper.
///
/// The search is [`admits_proper_five_coloring`]. The five seed rows are not this graph.
pub fn k6_admits_proper_five_coloring() -> bool {
    let edges: Vec<(usize, usize)> = (0..6)
        .flat_map(|left| ((left + 1)..6).map(move |right| (left, right)))
        .collect();
    admits_proper_five_coloring(6, &edges)
}

fn eisenstein_from_exponents(exponents: &[[u8; 6]; 6]) -> EisensteinMatrix6 {
    EisensteinMatrix6 {
        entries: std::array::from_fn(|j| {
            std::array::from_fn(|k| Eisenstein::omega_pow(exponents[j][k] as usize))
        }),
    }
}

/// Returns true when the ball contracts, `defect_slope_lo > 1/2`, and
/// `column_gram_is_six_i` holds.
///
/// Contraction is `κ < 1` for the row estimate in the module comment,
/// `κ = 40 π_hi ||Y_alg||_∞ r`, whose per-entry change `8π² r` comes from the
/// chord bound. The conjunction is that check. It is not claimed to be
/// necessary. A singular Jacobian or a non-Hadamard center returns `false`.
/// The slope check is `> 1/2`, which is stricter than `> 0`.
pub fn isolates_dephased_hadamard_center(exponents: &[[u8; 6]; 6]) -> bool {
    let Ok(ball) = certify_krawczyk_ball(exponents) else {
        return false;
    };
    ball.contracts
        && ball.defect_slope_lo > rat(1, 2)
        && column_gram_is_six_i(&eisenstein_from_exponents(exponents))
}

/// What the five index rows supply.
///
/// `parsed_center_count` and `parsed_edge_count` count header columns whose
/// names contain those words. A positive count is not a center, a radius, or
/// an edge. `perturbed_exclusion_discharged` stays false: this gate does not
/// read a perturbed exclusion of the five seeds. The abstract `K_6`
/// obstruction is not applied to the atlas ids.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StrictSeedGate {
    pub balls: [u32; 5],
    pub rows_match_closed_scope_all: bool,
    pub parsed_center_count: u32,
    pub parsed_edge_count: u32,
    pub k6_admits_proper_five_coloring: bool,
    pub perturbed_exclusion_discharged: bool,
}

fn counted_header_columns(header: &str, needle: &str) -> u32 {
    u32::try_from(
        header
            .split('\t')
            .filter(|column| column.to_ascii_lowercase().contains(needle))
            .count(),
    )
    .unwrap_or_default()
}

pub fn strict_seed_gate(header: &str, rows: &[StrictSeedRow; 5]) -> StrictSeedGate {
    let rows_match_closed_scope_all = rows
        .iter()
        .zip(STRICT_SEEDS)
        .all(|(row, id)| row.ball == id && row.verdict == "CLOSED" && row.scope == "all");
    let parsed_center_count = counted_header_columns(header, "center");
    let parsed_edge_count = counted_header_columns(header, "edge");
    let k6_admits = k6_admits_proper_five_coloring();
    StrictSeedGate {
        balls: STRICT_SEEDS,
        rows_match_closed_scope_all,
        parsed_center_count,
        parsed_edge_count,
        k6_admits_proper_five_coloring: k6_admits,
        perturbed_exclusion_discharged: false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::n6_cover::hadamard::{TAO_EXPONENT, TAO_EXPONENT_PERMUTED};

    fn balls_tsv() -> String {
        let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let standalone = manifest_dir
            .parent()
            .map(|p| p.join("evidence/classification/balls.tsv"));
        let path = match standalone {
            Some(file) if file.is_file() => file,
            _ => manifest_dir
                .ancestors()
                .find_map(|p| {
                    let c = p.join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/balls.tsv");
                    c.is_file().then_some(c)
                })
                .unwrap_or_else(|| {
                    manifest_dir
                        .ancestors()
                        .find(|p| p.join("experiments/product_paper_ripper").is_dir())
                        .expect("repo root")
                        .join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub/documentation/mub6_classification/evidence/balls.tsv")
                }),
        };
        std::fs::read_to_string(&path)
            .unwrap_or_else(|err| panic!("read {}: {err}", path.display()))
    }

    #[test]
    fn tao_s6_krawczyk_ball_and_strict_seed_gate() {
        let canonical = certify_krawczyk_ball(&TAO_EXPONENT).expect("canonical collar");
        assert_eq!(canonical.radius, rat(1, 1000));
        assert_eq!(canonical.y_infinity_norm_hi, rat(683, 168));
        let pi_bounds = pi_rational_bounds();
        let forty = rat(40, 1);
        let two = rat(2, 1);
        let one = rat(1, 1);
        let canonical_kappa =
            &canonical.y_infinity_norm_hi * &forty * &pi_bounds.1 * &canonical.radius;
        let canonical_slope =
            (&one - &canonical_kappa) * &two * &pi_bounds.0 / &canonical.y_infinity_norm_hi;
        assert_eq!(canonical.kappa_hi, canonical_kappa);
        assert_eq!(canonical.defect_slope_lo, canonical_slope);
        assert!(canonical.contracts);
        assert!(canonical.kappa_hi < one);
        assert!(canonical.kappa_hi < rat(7513, 14700));
        assert!(canonical.defect_slope_lo > rat(1, 2));
        assert!(pi_bounds.0 > pi_elementary_lower());
        assert!(pi_bounds.1 < pi_elementary_upper());

        let permuted = certify_krawczyk_ball(&TAO_EXPONENT_PERMUTED).expect("permuted collar");
        let permuted_kappa =
            &permuted.y_infinity_norm_hi * &forty * &pi_bounds.1 * &permuted.radius;
        let permuted_slope =
            (&one - &permuted_kappa) * &two * &pi_bounds.0 / &permuted.y_infinity_norm_hi;
        assert_eq!(permuted.kappa_hi, permuted_kappa);
        assert_eq!(permuted.defect_slope_lo, permuted_slope);
        assert!(permuted.contracts, "permuted kappa {}", permuted.kappa_hi);
        assert!(permuted.defect_slope_lo > rat(1, 2));
        assert!(isolates_dephased_hadamard_center(&TAO_EXPONENT));
        assert!(isolates_dephased_hadamard_center(&TAO_EXPONENT_PERMUTED));
        let zero_exponents = [[0u8; 6]; 6];
        match certify_krawczyk_ball(&zero_exponents) {
            Err(err) => assert!(
                err.contains("singular")
                    || err.contains("left inverse")
                    || err.contains("zero")
                    || err.contains("6I"),
                "{err}"
            ),
            Ok(ball) => panic!(
                "expected Err for the all-zero exponents, got contracts {} kappa {}",
                ball.contracts, ball.kappa_hi
            ),
        }
        assert!(!column_gram_is_six_i(&eisenstein_from_exponents(
            &zero_exponents
        )));
        assert!(!isolates_dephased_hadamard_center(&zero_exponents));
        let mut not_dephased = TAO_EXPONENT;
        not_dephased[0][1] = 1;
        let dephased_err = certify_krawczyk_ball(&not_dephased).expect_err("non-dephased");
        assert!(dephased_err.contains("dephased"), "{dephased_err}");
        let mut nonzero_center = TAO_EXPONENT;
        nonzero_center[1][1] = (nonzero_center[1][1] + 1) % 3;
        let gram_err = certify_krawczyk_ball(&nonzero_center).expect_err("non-Hadamard center");
        assert!(gram_err.contains("6I"), "{gram_err}");

        let canonical_e = EisensteinMatrix6::tao_t6();
        let permuted_e = EisensteinMatrix6::tao_t6_permuted();
        assert!(column_gram_is_six_i(&canonical_e));
        assert!(column_gram_is_six_i(&permuted_e));
        for matrix in [&canonical_e, &permuted_e] {
            let values = matrix.all_400_corner_r_invariants();
            let zeros = values.iter().filter(|&&value| value == 0).count();
            let value_243 = values.iter().filter(|&&value| value == 243).count();
            assert_eq!(zeros, 40);
            assert_eq!(value_243, 360);
            assert_eq!(zeros + value_243, values.len());
        }
        let fourier_values = EisensteinMatrix6::fourier_f6().all_400_corner_r_invariants();
        assert_eq!(
            fourier_values.iter().filter(|&&value| value == 0).count(),
            400
        );
        assert_eq!(
            fourier_values.iter().filter(|&&value| value == 243).count(),
            0
        );

        let tsv = balls_tsv();
        let header = tsv.lines().next().expect("balls header");
        let rows = parse_strict_seed_index(&tsv).expect("strict-seed index");
        let expected = [
            (
                1912u32,
                1u64,
                0u64,
                0u64,
                0u64,
                "059b8cf5971fc368441783064949747b3546d0b843b660d9896fc7c1bbbefa5c",
            ),
            (
                1923,
                1,
                0,
                0,
                0,
                "1ef27e27fdefe7fd555c46a1c234821ed2f9c189c8d21261d62e903c3295c0b6",
            ),
            (
                2206,
                0,
                166,
                2,
                1884160,
                "c4b90872aabbe688989097e2c3c0b4aa316d8975270df2533f8926e27742c7e1",
            ),
            (
                2312,
                0,
                16,
                1,
                747520,
                "51469cd5125493d5af8f73ff0205b4acf455ee1d1e471fdc056941a20bdcadbc",
            ),
            (
                2343,
                0,
                136,
                2,
                1351680,
                "2803d45ac32b2c24b31796d12dbaf7ed91ab9a1ec8a220d57f135942ba9c55da",
            ),
        ];
        for (row, (ball, native, leaves, deepest, bytes, sha)) in rows.iter().zip(expected) {
            assert_eq!(row.ball, ball);
            assert_eq!(row.verdict, "CLOSED");
            assert_eq!(row.scope, "all");
            assert_eq!(row.native_leaves, native);
            assert_eq!(row.normal_form_leaves, leaves);
            assert_eq!(row.outside, 0);
            assert_eq!(row.deepest_level, deepest);
            assert_eq!(row.certificate_bytes, bytes);
            assert_eq!(row.sha256, sha);
        }
        let gate = strict_seed_gate(header, &rows);
        assert!(gate.rows_match_closed_scope_all);
        assert_eq!(gate.balls, STRICT_SEEDS);
        assert_eq!(gate.parsed_center_count, 0);
        assert_eq!(gate.parsed_edge_count, 0);
        assert!(!gate.k6_admits_proper_five_coloring);
        assert!(!gate.perturbed_exclusion_discharged);
        assert!(!header_names_geometry(HEADER));
        // Column counts on a synthetic header. Not a discharged seed exclusion.
        let synthetic_header = "center\tedge";
        let synthetic_rows = std::array::from_fn(|index| StrictSeedRow {
            ball: STRICT_SEEDS[index],
            verdict: "CLOSED".to_string(),
            scope: "all".to_string(),
            native_leaves: 0,
            normal_form_leaves: 0,
            outside: 0,
            deepest_level: 0,
            certificate_bytes: 0,
            sha256: "a".repeat(64),
        });
        let synthetic = strict_seed_gate(synthetic_header, &synthetic_rows);
        assert_eq!(synthetic.parsed_center_count, 1);
        assert_eq!(synthetic.parsed_edge_count, 1);
        assert!(synthetic.rows_match_closed_scope_all);
        assert!(!synthetic.k6_admits_proper_five_coloring);
        assert!(!synthetic.perturbed_exclusion_discharged);
        let geometry_err =
            parse_strict_seed_index("ball\tcenter\tedge\n").expect_err("geometry header");
        assert!(geometry_err.contains("geometry"), "{geometry_err}");
        let duplicate = tsv
            .lines()
            .map(|line| {
                line.strip_prefix("1923\t")
                    .map_or_else(|| line.to_owned(), |tail| format!("1912\t{tail}"))
            })
            .collect::<Vec<_>>()
            .join("\n");
        let duplicate_err = parse_strict_seed_index(&duplicate).expect_err("duplicate seed id");
        assert!(duplicate_err.contains("strict seed"), "{duplicate_err}");

        let cycle: Vec<(usize, usize)> = (0..5).map(|i| (i, (i + 1) % 5)).collect();
        assert!(proper_five_coloring(5, &cycle, &[0, 1, 2, 3, 4]));
        assert!(admits_proper_five_coloring(5, &cycle));
        assert!(admits_proper_five_coloring(6, &[]));
        assert!(!admits_proper_five_coloring(5, &[(0, 0)]));
        let k6: Vec<(usize, usize)> = (0..6)
            .flat_map(|left| ((left + 1)..6).map(move |right| (left, right)))
            .collect();
        assert!(!proper_five_coloring(6, &k6, &[0, 1, 2, 3, 4, 0]));
        assert!(!admits_proper_five_coloring(6, &k6));
        assert!(!k6_admits_proper_five_coloring());
    }
}
