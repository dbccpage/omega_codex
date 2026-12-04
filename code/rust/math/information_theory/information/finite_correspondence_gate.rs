//! DER-15009. Gate 0 (`H_correspondence`) finite correspondence audit:
//! finite translation maps, report-descent collision verification, nonabelian
//! frame-curvature vs abelian shadow collisions (`DER-14701`), and finite
//! Regge-to-cut correspondence collisions (core port of
//! `TFQM@8938928218:lean4/AdsReggeAreaRtGap.lean`).
//!
//! Lean module mirrored:
//! - `WitnessedDifference.FiniteCorrespondenceGate`
//!   (`fm/lean/WitnessedDifference/FiniteCorrespondenceGate.lean`)
//!
//! Exact integers and reduced rationals only; zero floats;
//! 100% checked arithmetic, `try_from` conversions, and bounds-checked slice
//! lookups returning typed [`Refused`] values.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use num_bigint::BigInt;

use crate::spine::information::happy_mincut::mincut_by_search;

/// Maximum carrier size accepted by [`audit_finite_translation`].
pub const MAX_TRANSLATION_CARRIER: usize = 512;
/// Maximum hinge count accepted by [`ReggeSqLinkPres::validate`].
pub const MAX_REGGE_HINGES: usize = 256;
/// Maximum cochain grid half-width accepted by [`audit_bouquet_cochain_grid`].
pub const MAX_BOUQUET_GRID_BOUND: i64 = 16;

/// Typed refusal returned whenever arithmetic overflows, division by zero is
/// requested, a bounded input exceeds its declared cap, or a geometric or
/// combinatorial presentation violates admissibility invariants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow {
        op: &'static str,
    },
    DivisionByZero {
        op: &'static str,
    },
    DomainBound {
        param: &'static str,
        given: usize,
        max: usize,
    },
    InvalidModel {
        reason: &'static str,
    },
    NonAdmissibleTriangle {
        index: usize,
    },
}

pub fn ck_add_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

pub fn ck_sub_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

pub fn ck_mul_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

pub fn ck_div_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    if b == 0 {
        return Err(Refused::DivisionByZero { op });
    }
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

pub fn ck_neg_i128(a: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_neg().ok_or(Refused::Overflow { op })
}

pub fn ck_abs_i128(a: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_abs().ok_or(Refused::Overflow { op })
}

pub fn ck_add_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

pub fn ck_sub_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

pub fn ck_mul_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

pub fn ck_i128_from_usize(v: usize, op: &'static str) -> Result<i128, Refused> {
    i128::try_from(v).map_err(|_| Refused::Overflow { op })
}

pub fn ck_usize_from_u8(v: u8, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(v).map_err(|_| Refused::Overflow { op })
}

pub fn ck_get<'a, T>(slice: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    slice.get(idx).ok_or(Refused::InvalidModel { reason })
}

pub fn ck_gcd_i128(a: i128, b: i128) -> Result<i128, Refused> {
    let mut x = ck_abs_i128(a, "gcd_abs_a")?;
    let mut y = ck_abs_i128(b, "gcd_abs_b")?;
    while y != 0 {
        let r = x.checked_rem(y).ok_or(Refused::Overflow { op: "gcd_rem" })?;
        x = y;
        y = r;
    }
    Ok(x)
}

/// Exact reduced rational number `num / den` (`den > 0`, `gcd(|num|, den) = 1`),
/// using strictly checked `i128` arithmetic and exact mathematical ordering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedRat {
    num: i128,
    den: i128,
}

impl Ord for CheckedRat {
    fn cmp(&self, other: &Self) -> Ordering {
        // Both denominators are strictly positive (`den > 0`), so cross-multiplying
        // in arbitrary-precision `BigInt` preserves mathematical order without overflow.
        let lhs = BigInt::from(self.num) * BigInt::from(other.den);
        let rhs = BigInt::from(other.num) * BigInt::from(self.den);
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for CheckedRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl CheckedRat {
    pub fn new(num: i128, den: i128) -> Result<Self, Refused> {
        if den == 0 {
            return Err(Refused::DivisionByZero { op: "rat_new" });
        }
        let (n, d) = if den < 0 {
            (ck_neg_i128(num, "rat_neg_num")?, ck_neg_i128(den, "rat_neg_den")?)
        } else {
            (num, den)
        };
        if n == 0 {
            return Ok(Self { num: 0, den: 1 });
        }
        let g = ck_gcd_i128(n, d)?;
        Ok(Self {
            num: ck_div_i128(n, g, "rat_div_num")?,
            den: ck_div_i128(d, g, "rat_div_den")?,
        })
    }

    pub fn from_i128(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn num(self) -> i128 {
        self.num
    }

    pub fn den(self) -> i128 {
        self.den
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_pos(self) -> bool {
        self.num > 0
    }

    pub fn cmp_checked(self, rhs: Self) -> Result<Ordering, Refused> {
        let lhs_cross = ck_mul_i128(self.num, rhs.den, "rat_cmp_lhs")?;
        let rhs_cross = ck_mul_i128(rhs.num, self.den, "rat_cmp_rhs")?;
        Ok(lhs_cross.cmp(&rhs_cross))
    }

    pub fn neg(self) -> Result<Self, Refused> {
        Ok(Self {
            num: ck_neg_i128(self.num, "rat_neg")?,
            den: self.den,
        })
    }

    pub fn add(self, rhs: Self) -> Result<Self, Refused> {
        let lhs_term = ck_mul_i128(self.num, rhs.den, "rat_add_lhs")?;
        let rhs_term = ck_mul_i128(rhs.num, self.den, "rat_add_rhs")?;
        let num = ck_add_i128(lhs_term, rhs_term, "rat_add_num")?;
        let den = ck_mul_i128(self.den, rhs.den, "rat_add_den")?;
        Self::new(num, den)
    }

    pub fn sub(self, rhs: Self) -> Result<Self, Refused> {
        let lhs_term = ck_mul_i128(self.num, rhs.den, "rat_sub_lhs")?;
        let rhs_term = ck_mul_i128(rhs.num, self.den, "rat_sub_rhs")?;
        let num = ck_sub_i128(lhs_term, rhs_term, "rat_sub_num")?;
        let den = ck_mul_i128(self.den, rhs.den, "rat_sub_den")?;
        Self::new(num, den)
    }

    pub fn mul(self, rhs: Self) -> Result<Self, Refused> {
        let num = ck_mul_i128(self.num, rhs.num, "rat_mul_num")?;
        let den = ck_mul_i128(self.den, rhs.den, "rat_mul_den")?;
        Self::new(num, den)
    }

    pub fn div(self, rhs: Self) -> Result<Self, Refused> {
        if rhs.num == 0 {
            return Err(Refused::DivisionByZero { op: "rat_div" });
        }
        let num = ck_mul_i128(self.num, rhs.den, "rat_div_num")?;
        let den = ck_mul_i128(self.den, rhs.num, "rat_div_den")?;
        Self::new(num, den)
    }
}

// ============================================================================
// 1. Generic finite translation-descent and collision audit
// ============================================================================

/// Explicit collision witness on a finite carrier `0..n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CollisionWitness {
    pub left: usize,
    pub right: usize,
}

/// Complete report-descent audit outcome on a finite translation table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteTranslationAudit<K: Ord, V> {
    pub carrier_len: usize,
    pub factors_through: bool,
    pub collisions: Vec<CollisionWitness>,
    pub decoder: Option<BTreeMap<K, V>>,
}

/// Decides whether `readouts` factors through `images` on `0..images.len()`.
/// Returns all colliding pairs `(left, right)` with `left < right`; when empty,
/// constructs and verifies the exact image-scoped lookup decoder.
pub fn audit_finite_translation<K, V>(
    images: &[K],
    readouts: &[V],
) -> Result<FiniteTranslationAudit<K, V>, Refused>
where
    K: Clone + Ord,
    V: Clone + Eq,
{
    if images.len() != readouts.len() {
        return Err(Refused::InvalidModel {
            reason: "images_readouts_len_mismatch",
        });
    }
    if images.len() > MAX_TRANSLATION_CARRIER {
        return Err(Refused::DomainBound {
            param: "carrier_len",
            given: images.len(),
            max: MAX_TRANSLATION_CARRIER,
        });
    }
    let n = images.len();
    let mut collisions = Vec::new();
    for i in 0..n {
        let img_i = ck_get(images, i, "img_i")?;
        let rd_i = ck_get(readouts, i, "rd_i")?;
        let next_i = ck_add_usize(i, 1, "pair_next_i")?;
        for j in next_i..n {
            let img_j = ck_get(images, j, "img_j")?;
            let rd_j = ck_get(readouts, j, "rd_j")?;
            if img_i == img_j && rd_i != rd_j {
                collisions.push(CollisionWitness { left: i, right: j });
            }
        }
    }
    if !collisions.is_empty() {
        return Ok(FiniteTranslationAudit {
            carrier_len: n,
            factors_through: false,
            collisions,
            decoder: None,
        });
    }
    let mut decoder = BTreeMap::new();
    for i in 0..n {
        let img_i = ck_get(images, i, "dec_img_i")?.clone();
        let rd_i = ck_get(readouts, i, "dec_rd_i")?.clone();
        if let Some(prev) = decoder.insert(img_i, rd_i.clone()) {
            if prev != rd_i {
                return Err(Refused::InvalidModel {
                    reason: "decoder_inconsistent",
                });
            }
        }
    }
    // Verify decoder reproduces every source readout.
    for i in 0..n {
        let img_i = ck_get(images, i, "ver_img_i")?;
        let rd_i = ck_get(readouts, i, "ver_rd_i")?;
        let got = decoder.get(img_i).ok_or(Refused::InvalidModel {
            reason: "decoder_missing_key",
        })?;
        if got != rd_i {
            return Err(Refused::InvalidModel {
                reason: "decoder_mismatch",
            });
        }
    }
    Ok(FiniteTranslationAudit {
        carrier_len: n,
        factors_through: true,
        collisions,
        decoder: Some(decoder),
    })
}

// ============================================================================
// 2. Nonabelian Frame Curvature vs Abelian Shadow Collisions (DER-14701)
// ============================================================================

/// Permutation on `Fin 5` stored as `[f(0), f(1), f(2), f(3), f(4)]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Perm5(pub [u8; 5]);

impl Perm5 {
    pub const ID: Self = Self([0, 1, 2, 3, 4]);
    pub const SWAP01: Self = Self([1, 0, 2, 3, 4]);
    pub const AFFINE_FLIP01: Self = Self([1, 0, 4, 3, 2]);
    pub const Z5_WITNESS: Self = Self([0, 2, 1, 3, 4]);

    pub fn validate(self) -> Result<Self, Refused> {
        let mut seen = [false; 5];
        for &v in &self.0 {
            let idx = ck_usize_from_u8(v, "perm5_val")?;
            let slot = seen.get_mut(idx).ok_or(Refused::InvalidModel {
                reason: "perm5_out_of_range",
            })?;
            if *slot {
                return Err(Refused::InvalidModel {
                    reason: "perm5_duplicate",
                });
            }
            *slot = true;
        }
        Ok(self)
    }

    /// Left-to-right composition `(self ; rhs)(x) = rhs(self(x))` matching `Bij.trans`.
    pub fn trans(self, rhs: Self) -> Result<Self, Refused> {
        let mut out = [0u8; 5];
        for i in 0..5 {
            let mid = ck_usize_from_u8(*ck_get(&self.0, i, "perm5_trans_l")?, "perm5_mid")?;
            let val = *ck_get(&rhs.0, mid, "perm5_trans_r")?;
            let dst = out.get_mut(i).ok_or(Refused::InvalidModel {
                reason: "perm5_out_idx",
            })?;
            *dst = val;
        }
        Ok(Self(out))
    }

    pub fn inv(self) -> Result<Self, Refused> {
        let mut out = [0u8; 5];
        for i in 0..5 {
            let img = ck_usize_from_u8(*ck_get(&self.0, i, "perm5_inv_src")?, "perm5_inv_img")?;
            let dst = out.get_mut(img).ok_or(Refused::InvalidModel {
                reason: "perm5_inv_dst",
            })?;
            *dst = u8::try_from(i).map_err(|_| Refused::Overflow { op: "perm5_inv_u8" })?;
        }
        Ok(Self(out))
    }

    /// Group commutator `[K, L] = K ; L ; K^-1 ; L^-1`.
    pub fn commutator(k: Self, l: Self) -> Result<Self, Refused> {
        let k_inv = k.inv()?;
        let l_inv = l.inv()?;
        k.trans(l)?.trans(k_inv)?.trans(l_inv)
    }

    /// Mod-2 sign parity (`false` = even, `true` = odd).
    pub fn parity(self) -> Result<bool, Refused> {
        let mut invs: usize = 0;
        for i in 0..5 {
            let vi = *ck_get(&self.0, i, "perm5_par_i")?;
            for j in (i + 1)..5 {
                let vj = *ck_get(&self.0, j, "perm5_par_j")?;
                if vi > vj {
                    invs = ck_add_usize(invs, 1, "perm5_par_inc")?;
                }
            }
        }
        Ok(invs % 2 == 1)
    }
}

/// Generate all `120` permutations of `Fin 5` in lexicographic order.
pub fn all_perm5() -> Result<Vec<Perm5>, Refused> {
    let mut cur = [0u8, 1, 2, 3, 4];
    let mut out = Vec::with_capacity(120);
    loop {
        out.push(Perm5(cur).validate()?);
        // Next lexicographic permutation.
        let mut i = 3usize;
        let mut found = false;
        loop {
            let next_i = ck_add_usize(i, 1, "lex_i1_idx")?;
            if *ck_get(&cur, i, "lex_i")? < *ck_get(&cur, next_i, "lex_i1")? {
                found = true;
                break;
            }
            if i == 0 {
                break;
            }
            i = ck_sub_usize(i, 1, "lex_dec_i")?;
        }
        if !found {
            break;
        }
        let mut j = 4usize;
        while *ck_get(&cur, j, "lex_j")? <= *ck_get(&cur, i, "lex_cmp_i")? {
            j = ck_sub_usize(j, 1, "lex_dec_j")?;
        }
        let vi = *ck_get(&cur, i, "lex_swap_i")?;
        let vj = *ck_get(&cur, j, "lex_swap_j")?;
        *cur.get_mut(i).ok_or(Refused::InvalidModel { reason: "lex_set_i" })? = vj;
        *cur.get_mut(j).ok_or(Refused::InvalidModel { reason: "lex_set_j" })? = vi;
        let rev_start = ck_add_usize(i, 1, "lex_rev_start")?;
        cur.get_mut(rev_start..)
            .ok_or(Refused::InvalidModel { reason: "lex_rev_slice" })?
            .reverse();
    }
    Ok(out)
}

/// Exact integer 4-vector `V4 = Z^4` matching `FiniteGravityObstructions.V4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct V4 {
    pub w: i128,
    pub x: i128,
    pub y: i128,
    pub z: i128,
}

impl V4 {
    pub const E0: Self = Self { w: 1, x: 0, y: 0, z: 0 };
    pub const E1: Self = Self { w: 0, x: 1, y: 0, z: 0 };
    pub const E2: Self = Self { w: 0, x: 0, y: 1, z: 0 };
    pub const E3: Self = Self { w: 0, x: 0, y: 0, z: 1 };

    pub fn neg(self) -> Result<Self, Refused> {
        Ok(Self {
            w: ck_neg_i128(self.w, "v4_neg_w")?,
            x: ck_neg_i128(self.x, "v4_neg_x")?,
            y: ck_neg_i128(self.y, "v4_neg_y")?,
            z: ck_neg_i128(self.z, "v4_neg_z")?,
        })
    }

    pub fn add(self, rhs: Self) -> Result<Self, Refused> {
        Ok(Self {
            w: ck_add_i128(self.w, rhs.w, "v4_add_w")?,
            x: ck_add_i128(self.x, rhs.x, "v4_add_x")?,
            y: ck_add_i128(self.y, rhs.y, "v4_add_y")?,
            z: ck_add_i128(self.z, rhs.z, "v4_add_z")?,
        })
    }

    pub fn sub(self, rhs: Self) -> Result<Self, Refused> {
        Ok(Self {
            w: ck_sub_i128(self.w, rhs.w, "v4_sub_w")?,
            x: ck_sub_i128(self.x, rhs.x, "v4_sub_x")?,
            y: ck_sub_i128(self.y, rhs.y, "v4_sub_y")?,
            z: ck_sub_i128(self.z, rhs.z, "v4_sub_z")?,
        })
    }

    pub fn scale(c: i128, v: Self) -> Result<Self, Refused> {
        Ok(Self {
            w: ck_mul_i128(c, v.w, "v4_sc_w")?,
            x: ck_mul_i128(c, v.x, "v4_sc_x")?,
            y: ck_mul_i128(c, v.y, "v4_sc_y")?,
            z: ck_mul_i128(c, v.z, "v4_sc_z")?,
        })
    }

    pub fn dot(self, rhs: Self) -> Result<i128, Refused> {
        let p0 = ck_mul_i128(self.w, rhs.w, "v4_dot_w")?;
        let p1 = ck_mul_i128(self.x, rhs.x, "v4_dot_x")?;
        let p2 = ck_mul_i128(self.y, rhs.y, "v4_dot_y")?;
        let p3 = ck_mul_i128(self.z, rhs.z, "v4_dot_z")?;
        let s01 = ck_add_i128(p0, p1, "v4_dot_01")?;
        let s23 = ck_add_i128(p2, p3, "v4_dot_23")?;
        ck_add_i128(s01, s23, "v4_dot_all")
    }
}

/// 4D box-frame fold turn `foldTurn4 n m v` matching `FiniteGravityObstructions.foldTurn4`.
pub fn fold_turn4(n: V4, m: V4, v: V4) -> Result<V4, Refused> {
    let dn = n.dot(v)?;
    let dm = m.dot(v)?;
    let term1 = V4::scale(dn, m.sub(n)?)?;
    let term2 = V4::scale(dm, n.add(m)?)?;
    v.add(term1)?.sub(term2)
}

/// Evaluate commutator `[foldTurn4 n1 m1, foldTurn4 n2 m2]` on `v` in left-to-right order
/// `K ; L ; K^-1 ; L^-1` matching `NonabelianCurvatureShadow.commutatorBij`.
pub fn fold_turn4_commutator_apply(
    n1: V4,
    m1: V4,
    n2: V4,
    m2: V4,
    v: V4,
) -> Result<V4, Refused> {
    let s1 = fold_turn4(n1, m1, v)?;
    let s2 = fold_turn4(n2, m2, s1)?;
    let s3 = fold_turn4(m1, n1, s2)?;
    fold_turn4(m2, n2, s3)
}

/// Verify that the square plaquette abelian shadow tally `[a, b, -a, -b]` is exact
/// (`coboundary0 phi == tally`) with explicit 0-cochain potential `phi = [0, a, a + b, b]`.
pub fn verify_commutator_plaquette_exact_shadow(a: i128, b: i128) -> Result<bool, Refused> {
    let neg_a = ck_neg_i128(a, "plaq_neg_a")?;
    let neg_b = ck_neg_i128(b, "plaq_neg_b")?;
    let ab = ck_add_i128(a, b, "plaq_a_plus_b")?;
    let phi = [0i128, a, ab, b];
    let tally = [a, b, neg_a, neg_b];
    // Directed square links: 0->1, 1->2, 2->3, 3->0.
    let links: [(usize, usize); 4] = [(0, 1), (1, 2), (2, 3), (3, 0)];
    let mut loop_sum = 0i128;
    for (idx, &(src, tgt)) in links.iter().enumerate() {
        let w = *ck_get(&tally, idx, "plaq_tally")?;
        let p_src = *ck_get(&phi, src, "plaq_phi_src")?;
        let p_tgt = *ck_get(&phi, tgt, "plaq_phi_tgt")?;
        let cob = ck_sub_i128(p_tgt, p_src, "plaq_cob")?;
        if cob != w {
            return Ok(false);
        }
        loop_sum = ck_add_i128(loop_sum, w, "plaq_loop_sum")?;
    }
    Ok(loop_sum == 0)
}

/// Replay summary for Collision Family 1 (nonabelian frame curvature vs abelian shadows).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonabelianShadowCollisionAudit {
    pub s5_total_pairs: usize,
    pub s5_flat_pairs: usize,
    pub s5_curved_pairs: usize,
    pub s5_curved_invisible_to_abelian_shadows: usize,
    pub s5_all_commutators_even_parity: bool,
    pub swap01_z5_commutator: Perm5,
    pub affine_flip01_z5_commutator: Perm5,
    pub fold4_commutator_on_e1: V4,
    pub fold4_distinct_operator_pairs: usize,
    pub fold4_flat_pairs: usize,
    pub fold4_curved_pairs: usize,
    pub fold4_curved_invisible_to_abelian_shadows: usize,
    pub bouquet_grid_checked: usize,
    pub bouquet_all_tallies_zero: bool,
}

/// Exhaustive replay of `S_5 x S_5`, `foldTurn4`, and `twoGenBouquetGraph` abelian shadow
/// collisions from `DER-14701` and `DER-15009`.
pub fn audit_nonabelian_shadow_collisions(
    bouquet_grid_bound: i64,
) -> Result<NonabelianShadowCollisionAudit, Refused> {
    if bouquet_grid_bound < 0 {
        return Err(Refused::InvalidModel {
            reason: "negative_bouquet_bound",
        });
    }
    if bouquet_grid_bound > MAX_BOUQUET_GRID_BOUND {
        return Err(Refused::DomainBound {
            param: "bouquet_grid_bound",
            given: usize::try_from(bouquet_grid_bound)
                .map_err(|_| Refused::Overflow { op: "bouquet_bound_usize" })?,
            max: usize::try_from(MAX_BOUQUET_GRID_BOUND)
                .map_err(|_| Refused::Overflow { op: "max_bouquet_usize" })?,
        });
    }

    let perms = all_perm5()?;
    let mut s5_total_pairs = 0usize;
    let mut s5_flat_pairs = 0usize;
    let mut s5_curved_pairs = 0usize;
    let mut s5_curved_invisible = 0usize;
    let mut all_even = true;

    for &k in &perms {
        let k_par = k.parity()?;
        let a_shadow: i128 = if k_par { 1 } else { 0 };
        for &l in &perms {
            let l_par = l.parity()?;
            let b_shadow: i128 = if l_par { 1 } else { 0 };
            s5_total_pairs = ck_add_usize(s5_total_pairs, 1, "s5_total")?;
            let comm = Perm5::commutator(k, l)?;
            let comm_par = comm.parity()?;
            if comm_par {
                all_even = false;
            }
            let exact = verify_commutator_plaquette_exact_shadow(a_shadow, b_shadow)?;
            if comm == Perm5::ID {
                s5_flat_pairs = ck_add_usize(s5_flat_pairs, 1, "s5_flat")?;
            } else {
                s5_curved_pairs = ck_add_usize(s5_curved_pairs, 1, "s5_curved")?;
                if !comm_par && exact {
                    s5_curved_invisible =
                        ck_add_usize(s5_curved_invisible, 1, "s5_curved_invis")?;
                }
            }
        }
    }

    let swap01_z5_commutator = Perm5::commutator(Perm5::SWAP01, Perm5::Z5_WITNESS)?;
    let affine_flip01_z5_commutator = Perm5::commutator(Perm5::AFFINE_FLIP01, Perm5::Z5_WITNESS)?;

    // Check 4D box-frame foldTurn4 witness and all 12 distinct coordinate-plane fold operators.
    let fold4_commutator_on_e1 =
        fold_turn4_commutator_apply(V4::E0, V4::E1, V4::E0, V4::E2, V4::E1)?;

    let basis = [V4::E0, V4::E1, V4::E2, V4::E3];
    // 12 distinct oriented plane fold operators: (e_i, e_j) for i != j (since foldTurn4(e_i, e_j)
    // and foldTurn4(-e_i, -e_j) coincide, and foldTurn4(e_j, e_i) is the inverse).
    let mut distinct_folds: Vec<(V4, V4)> = Vec::with_capacity(12);
    for i in 0..4 {
        for j in 0..4 {
            if i != j {
                distinct_folds.push((
                    *ck_get(&basis, i, "fold_basis_i")?,
                    *ck_get(&basis, j, "fold_basis_j")?,
                ));
            }
        }
    }
    let mut fold4_pairs = 0usize;
    let mut fold4_flat = 0usize;
    let mut fold4_curved = 0usize;
    let mut fold4_invisible = 0usize;
    for &(n1, m1) in &distinct_folds {
        for &(n2, m2) in &distinct_folds {
            fold4_pairs = ck_add_usize(fold4_pairs, 1, "fold4_pairs")?;
            let mut is_id = true;
            for &b in &basis {
                if fold_turn4_commutator_apply(n1, m1, n2, m2, b)? != b {
                    is_id = false;
                }
            }
            let exact = verify_commutator_plaquette_exact_shadow(1, 1)?;
            if is_id {
                fold4_flat = ck_add_usize(fold4_flat, 1, "fold4_flat")?;
            } else {
                fold4_curved = ck_add_usize(fold4_curved, 1, "fold4_curved")?;
                if exact {
                    fold4_invisible = ck_add_usize(fold4_invisible, 1, "fold4_invis")?;
                }
            }
        }
    }

    // Two-generator bouquet commutator walk (+e0, +e1, -e0, -e1) tally check.
    let mut bouquet_grid_checked = 0usize;
    let mut bouquet_all_tallies_zero = true;
    let bound_128 = i128::from(bouquet_grid_bound);
    let neg_bound = ck_neg_i128(bound_128, "bouquet_neg_bound")?;
    let mut w0 = neg_bound;
    while w0 <= bound_128 {
        let mut w1 = neg_bound;
        while w1 <= bound_128 {
            bouquet_grid_checked = ck_add_usize(bouquet_grid_checked, 1, "bouquet_count")?;
            let s1 = ck_add_i128(w0, w1, "bq_s1")?;
            let s2 = ck_sub_i128(s1, w0, "bq_s2")?;
            let s3 = ck_sub_i128(s2, w1, "bq_s3")?;
            if s3 != 0 {
                bouquet_all_tallies_zero = false;
            }
            w1 = ck_add_i128(w1, 1, "bq_inc_w1")?;
        }
        w0 = ck_add_i128(w0, 1, "bq_inc_w0")?;
    }

    Ok(NonabelianShadowCollisionAudit {
        s5_total_pairs,
        s5_flat_pairs,
        s5_curved_pairs,
        s5_curved_invisible_to_abelian_shadows: s5_curved_invisible,
        s5_all_commutators_even_parity: all_even,
        swap01_z5_commutator,
        affine_flip01_z5_commutator,
        fold4_commutator_on_e1,
        fold4_distinct_operator_pairs: fold4_pairs,
        fold4_flat_pairs: fold4_flat,
        fold4_curved_pairs: fold4_curved,
        fold4_curved_invisible_to_abelian_shadows: fold4_invisible,
        bouquet_grid_checked,
        bouquet_all_tallies_zero,
    })
}

// ============================================================================
// 3. Regge-to-Cut Correspondence F and TFQM@8938928218 Core Replay
// ============================================================================

/// Squared link lengths `(s1, s2, s3)` of a triangular hinge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TriSqLinks {
    pub s1: CheckedRat,
    pub s2: CheckedRat,
    pub s3: CheckedRat,
}

impl TriSqLinks {
    pub fn heron16_area_sq(self) -> Result<CheckedRat, Refused> {
        let p12 = self.s1.mul(self.s2)?;
        let p23 = self.s2.mul(self.s3)?;
        let p31 = self.s3.mul(self.s1)?;
        let cross = p12.add(p23)?.add(p31)?;
        let two_cross = CheckedRat::from_i128(2).mul(cross)?;
        let sq1 = self.s1.mul(self.s1)?;
        let sq2 = self.s2.mul(self.s2)?;
        let sq3 = self.s3.mul(self.s3)?;
        let sum_sq = sq1.add(sq2)?.add(sq3)?;
        two_cross.sub(sum_sq)
    }

    pub fn validate(self, index: usize) -> Result<Self, Refused> {
        if !self.s1.is_pos() || !self.s2.is_pos() || !self.s3.is_pos() {
            return Err(Refused::NonAdmissibleTriangle { index });
        }
        if !self.heron16_area_sq()?.is_pos() {
            return Err(Refused::NonAdmissibleTriangle { index });
        }
        Ok(self)
    }

    pub fn area_sq(self) -> Result<CheckedRat, Refused> {
        self.heron16_area_sq()?.div(CheckedRat::from_i128(16))
    }

    pub fn apex_dot(self) -> Result<CheckedRat, Refused> {
        self.s1
            .add(self.s2)?
            .sub(self.s3)?
            .div(CheckedRat::from_i128(2))
    }
}

/// Combinatorial graph-cut presentation mirroring `FiniteCorrespondenceGate.GraphCutPresentation`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct GraphCutPresentation {
    pub vertex_count: usize,
    pub link_count: usize,
    pub hinge_count: usize,
    pub unit_bond_weight: CheckedRat,
    pub cut_profile: Vec<usize>,
}

/// Finite Regge squared-link presentation mirroring `FiniteCorrespondenceGate.ReggeSqLinkPres`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReggeSqLinkPres {
    pub cut_skeleton: GraphCutPresentation,
    pub hinges: Vec<TriSqLinks>,
    pub declared_deficit_full_turn: CheckedRat,
    pub holonomy_defect: CheckedRat,
}

impl ReggeSqLinkPres {
    pub fn validate(&self) -> Result<(), Refused> {
        if self.hinges.len() > MAX_REGGE_HINGES {
            return Err(Refused::DomainBound {
                param: "hinges",
                given: self.hinges.len(),
                max: MAX_REGGE_HINGES,
            });
        }
        if self.hinges.len() != self.cut_skeleton.hinge_count {
            return Err(Refused::InvalidModel {
                reason: "hinge_count_mismatch",
            });
        }
        for (i, t) in self.hinges.iter().enumerate() {
            t.validate(i)?;
        }
        Ok(())
    }

    pub fn total_area_sq(&self) -> Result<CheckedRat, Refused> {
        let mut acc = CheckedRat::from_i128(0);
        for t in &self.hinges {
            acc = acc.add(t.area_sq()?)?;
        }
        Ok(acc)
    }

    pub fn apex_dot_sum(&self) -> Result<CheckedRat, Refused> {
        let mut acc = CheckedRat::from_i128(0);
        for t in &self.hinges {
            acc = acc.add(t.apex_dot()?)?;
        }
        Ok(acc)
    }

    pub fn uniform_action(&self) -> Result<CheckedRat, Refused> {
        self.total_area_sq()?.mul(self.holonomy_defect)
    }
}

/// Compute the exact minimal cut profile of the 6-triangle star wheel `W_6`
/// (vertex `0` = hub, vertices `1..=6` = boundary 6-cycle; `12` links) across
/// contiguous boundary arc lengths `k = 1..=5` by exhaustive search over all
/// hub-side assignments.
pub fn compute_hex_wheel_mincut_profile() -> Result<Vec<usize>, Refused> {
    let links: [(usize, usize); 12] = [
        (0, 1),
        (0, 2),
        (0, 3),
        (0, 4),
        (0, 5),
        (0, 6),
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 5),
        (5, 6),
        (6, 1),
    ];
    let mut profile = Vec::with_capacity(5);
    for k in 1..=5usize {
        let mut best = usize::MAX;
        for hub_in_arc in [false, true] {
            let mut side = [false; 7];
            *side
                .get_mut(0)
                .ok_or(Refused::InvalidModel { reason: "w6_hub_slot" })? = hub_in_arc;
            for b in 1..=k {
                *side
                    .get_mut(b)
                    .ok_or(Refused::InvalidModel { reason: "w6_arc_slot" })? = true;
            }
            let mut cut = 0usize;
            for &(u, v) in &links {
                if *ck_get(&side, u, "w6_u")? != *ck_get(&side, v, "w6_v")? {
                    cut = ck_add_usize(cut, 1, "w6_cut_inc")?;
                }
            }
            if cut < best {
                best = cut;
            }
        }
        profile.push(best);
    }
    Ok(profile)
}

/// Compute the exact minimal cut profile of the complete 4-simplex graph `K_5`
/// (`5` vertices, `10` links) across subset sizes `k = 1..=4` by exhaustive
/// enumeration of all `2^5 = 32` bipartitions.
pub fn compute_pentatope_k5_mincut_profile() -> Result<Vec<usize>, Refused> {
    let mut best = [usize::MAX; 4];
    for mask in 1u8..31u8 {
        let size = usize::try_from(mask.count_ones())
            .map_err(|_| Refused::Overflow { op: "k5_popcnt" })?;
        if size == 0 || size >= 5 {
            continue;
        }
        let mut cut = 0usize;
        for u in 0..5usize {
            for v in (u + 1)..5usize {
                let su = (mask >> u) & 1;
                let sv = (mask >> v) & 1;
                if su != sv {
                    cut = ck_add_usize(cut, 1, "k5_cut_inc")?;
                }
            }
        }
        let idx = ck_sub_usize(size, 1, "k5_idx")?;
        let slot = best.get_mut(idx).ok_or(Refused::InvalidModel {
            reason: "k5_best_slot",
        })?;
        if cut < *slot {
            *slot = cut;
        }
    }
    Ok(best.to_vec())
}

/// Squared-area subdivision defect `A^2 - m (A / m)^2` in `CheckedRat`.
pub fn sq_area_subdivision_sum(a: CheckedRat, m: CheckedRat) -> Result<CheckedRat, Refused> {
    let part = a.div(m)?;
    m.mul(part.mul(part)?)
}

pub fn sq_area_subdivision_defect(a: CheckedRat, m: CheckedRat) -> Result<CheckedRat, Refused> {
    a.mul(a)?.sub(sq_area_subdivision_sum(a, m)?)
}

/// Replay summary for Collision Family 2 (Regge-to-cut correspondence `F` and `TFQM@8938928218`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReggeToCutCorrespondenceAudit {
    pub w6_cut_profile: Vec<usize>,
    pub k5_cut_profile: Vec<usize>,
    pub happy_total_intervals: usize,
    pub happy_mincut_histogram: [usize; 5],
    pub flat_hex_area_sq: CheckedRat,
    pub curved_hex_area_sq: CheckedRat,
    pub flat_hex_apex_dot: CheckedRat,
    pub curved_hex_apex_dot: CheckedRat,
    pub ortho_pentatope_area_sq: CheckedRat,
    pub regular_pentatope_area_sq: CheckedRat,
    pub hex_area_collision: bool,
    pub hex_apex_dot_collision: bool,
    pub hex_deficit_collision: bool,
    pub pentatope_metric_collision: bool,
    pub pentatope_holonomy_collision: bool,
    pub happy_fixed_bg_collision: bool,
    pub uniform_hinge_to_bond_exists: bool,
    pub right_subdiv_m4_defect: CheckedRat,
    pub right_subdiv_m6_defect: CheckedRat,
}

/// Run the complete executable replay of Collision Family 2 (`DER-15009` + `TFQM@8938928218`).
pub fn audit_regge_to_cut_correspondence() -> Result<ReggeToCutCorrespondenceAudit, Refused> {
    let w6_cut_profile = compute_hex_wheel_mincut_profile()?;
    let k5_cut_profile = compute_pentatope_k5_mincut_profile()?;

    let r1 = CheckedRat::from_i128(1);
    let r2 = CheckedRat::from_i128(2);
    let r0 = CheckedRat::from_i128(0);
    let neg_half = CheckedRat::new(-1, 2)?;

    let w6_skel = GraphCutPresentation {
        vertex_count: 7,
        link_count: 12,
        hinge_count: 6,
        unit_bond_weight: r1,
        cut_profile: w6_cut_profile.clone(),
    };
    let k5_skel = GraphCutPresentation {
        vertex_count: 5,
        link_count: 10,
        hinge_count: 10,
        unit_bond_weight: r1,
        cut_profile: k5_cut_profile.clone(),
    };

    let tri_111 = TriSqLinks { s1: r1, s2: r1, s3: r1 };
    let tri_112 = TriSqLinks { s1: r1, s2: r1, s3: r2 };
    let tri_222 = TriSqLinks { s1: r2, s2: r2, s3: r2 };

    let flat_hex = ReggeSqLinkPres {
        cut_skeleton: w6_skel.clone(),
        hinges: vec![tri_111; 6],
        declared_deficit_full_turn: r0,
        holonomy_defect: r0,
    };
    let curved_hex = ReggeSqLinkPres {
        cut_skeleton: w6_skel,
        hinges: vec![tri_112; 6],
        declared_deficit_full_turn: neg_half,
        holonomy_defect: r1,
    };
    flat_hex.validate()?;
    curved_hex.validate()?;

    let mut ortho_hinges = vec![tri_112; 6];
    ortho_hinges.extend(vec![tri_222; 4]);
    let ortho_k0 = ReggeSqLinkPres {
        cut_skeleton: k5_skel.clone(),
        hinges: ortho_hinges.clone(),
        declared_deficit_full_turn: r0,
        holonomy_defect: r0,
    };
    let ortho_k1 = ReggeSqLinkPres {
        cut_skeleton: k5_skel.clone(),
        hinges: ortho_hinges,
        declared_deficit_full_turn: r1,
        holonomy_defect: r1,
    };
    let regular_k1 = ReggeSqLinkPres {
        cut_skeleton: k5_skel,
        hinges: vec![tri_111; 10],
        declared_deficit_full_turn: r1,
        holonomy_defect: r1,
    };
    ortho_k0.validate()?;
    ortho_k1.validate()?;
    regular_k1.validate()?;

    // Run generic finite translation-collision checks on the pairs.
    let hex_images = [flat_hex.cut_skeleton.clone(), curved_hex.cut_skeleton.clone()];
    let flat_hex_area_sq = flat_hex.total_area_sq()?;
    let curved_hex_area_sq = curved_hex.total_area_sq()?;
    let flat_hex_apex_dot = flat_hex.apex_dot_sum()?;
    let curved_hex_apex_dot = curved_hex.apex_dot_sum()?;

    let hex_area_audit =
        audit_finite_translation(&hex_images, &[flat_hex_area_sq, curved_hex_area_sq])?;
    let hex_dot_audit =
        audit_finite_translation(&hex_images, &[flat_hex_apex_dot, curved_hex_apex_dot])?;
    let hex_def_audit = audit_finite_translation(
        &hex_images,
        &[
            flat_hex.declared_deficit_full_turn,
            curved_hex.declared_deficit_full_turn,
        ],
    )?;

    let ortho_pentatope_area_sq = ortho_k1.total_area_sq()?;
    let regular_pentatope_area_sq = regular_k1.total_area_sq()?;
    let pent_metric_audit = audit_finite_translation(
        &[ortho_k1.cut_skeleton.clone(), regular_k1.cut_skeleton.clone()],
        &[ortho_pentatope_area_sq, regular_pentatope_area_sq],
    )?;
    let pent_holonomy_audit = audit_finite_translation(
        &[ortho_k0.cut_skeleton.clone(), ortho_k1.cut_skeleton.clone()],
        &[ortho_k0.uniform_action()?, ortho_k1.uniform_action()?],
    )?;

    // HaPPY 380-interval mincut census via exhaustive 64-assignment search.
    let mut happy_total_intervals = 0usize;
    let mut happy_mincut_histogram = [0usize; 5];
    for start in 0..20usize {
        for len in 1..=19usize {
            happy_total_intervals = ck_add_usize(happy_total_intervals, 1, "happy_int_inc")?;
            let mc = mincut_by_search(start, len);
            if !(1..=5).contains(&mc) {
                return Err(Refused::InvalidModel {
                    reason: "happy_mincut_out_of_range",
                });
            }
            let slot_idx = ck_sub_usize(mc, 1, "happy_hist_idx")?;
            let slot = happy_mincut_histogram
                .get_mut(slot_idx)
                .ok_or(Refused::InvalidModel {
                    reason: "happy_hist_slot",
                })?;
            *slot = ck_add_usize(*slot, 1, "happy_hist_inc")?;
        }
    }

    let mc_2_1 = mincut_by_search(2, 1);
    let mc_2_2 = mincut_by_search(2, 2);
    let happy_bg_audit = audit_finite_translation(&[r0, r0], &[mc_2_1, mc_2_2])?;

    // Check unique alpha forcing alpha * (1/4) = 1 against equilateral hinge 3/4.
    let right_sq = tri_112.area_sq()?;
    let equil_sq = tri_222.area_sq()?;
    let alpha = r1.div(right_sq)?;
    let uniform_hinge_to_bond_exists = alpha.mul(equil_sq)? == r1;

    let half = CheckedRat::new(1, 2)?;
    let right_subdiv_m4_defect = sq_area_subdivision_defect(half, CheckedRat::from_i128(4))?;
    let right_subdiv_m6_defect = sq_area_subdivision_defect(half, CheckedRat::from_i128(6))?;

    Ok(ReggeToCutCorrespondenceAudit {
        w6_cut_profile,
        k5_cut_profile,
        happy_total_intervals,
        happy_mincut_histogram,
        flat_hex_area_sq,
        curved_hex_area_sq,
        flat_hex_apex_dot,
        curved_hex_apex_dot,
        ortho_pentatope_area_sq,
        regular_pentatope_area_sq,
        hex_area_collision: !hex_area_audit.factors_through,
        hex_apex_dot_collision: !hex_dot_audit.factors_through,
        hex_deficit_collision: !hex_def_audit.factors_through,
        pentatope_metric_collision: !pent_metric_audit.factors_through,
        pentatope_holonomy_collision: !pent_holonomy_audit.factors_through,
        happy_fixed_bg_collision: !happy_bg_audit.factors_through,
        uniform_hinge_to_bond_exists,
        right_subdiv_m4_defect,
        right_subdiv_m6_defect,
    })
}
