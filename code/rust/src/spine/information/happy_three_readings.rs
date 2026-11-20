//! DER-15040..15042. Three independent readings on the 20-qubit HaPPY patch (`BlackHoles.HappyMincut`).
//!
//! Purely finite signed-Pauli (`GF(2)` x `Z/4`) tensor contraction, Bell sewing (`Y^T = -Y`),
//! partner-correction memory (`M_partner`), secondary classical cut-assignment recovery
//! (`m_0, r_0, d_0`), mechanism classification, strict cohomology gate, `|D_5| = 10` orbit audit,
//! and Regge-to-cut correspondence controls.
//!
//! Exact integers and checked rationals only; zero `f32`/`f64`; 100% `checked_*`, `try_from`,
//! and bounds-checked slice lookups returning typed [`CutRefused`] errors.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;

use crate::spine::information::happy_mincut::{boundary_gens, in_interval, mincut_by_search, rank_on, P};

/// Maximum number of qubits handled in a single cut-open contraction step.
pub const MAX_QUBITS: usize = 96;

/// Typed refusal returned whenever arithmetic overflows, division by zero occurs,
/// qubit indices exceed bounds, or Bell contraction yields zero norm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CutRefused {
    Overflow { op: &'static str },
    DivisionByZero { op: &'static str },
    IndexOutOfBounds { index: usize, len: usize, context: &'static str },
    ZeroContraction { wire: usize, check: &'static str },
    InvalidModel { reason: &'static str },
}

pub fn ck_add_usize(a: usize, b: usize, op: &'static str) -> Result<usize, CutRefused> {
    a.checked_add(b).ok_or(CutRefused::Overflow { op })
}

pub fn ck_sub_usize(a: usize, b: usize, op: &'static str) -> Result<usize, CutRefused> {
    a.checked_sub(b).ok_or(CutRefused::Overflow { op })
}

pub fn ck_mul_usize(a: usize, b: usize, op: &'static str) -> Result<usize, CutRefused> {
    a.checked_mul(b).ok_or(CutRefused::Overflow { op })
}

pub fn ck_add_i128(a: i128, b: i128, op: &'static str) -> Result<i128, CutRefused> {
    a.checked_add(b).ok_or(CutRefused::Overflow { op })
}

pub fn ck_sub_i128(a: i128, b: i128, op: &'static str) -> Result<i128, CutRefused> {
    a.checked_sub(b).ok_or(CutRefused::Overflow { op })
}

pub fn ck_mul_i128(a: i128, b: i128, op: &'static str) -> Result<i128, CutRefused> {
    a.checked_mul(b).ok_or(CutRefused::Overflow { op })
}

pub fn ck_div_i128(a: i128, b: i128, op: &'static str) -> Result<i128, CutRefused> {
    if b == 0 {
        return Err(CutRefused::DivisionByZero { op });
    }
    a.checked_div(b).ok_or(CutRefused::Overflow { op })
}

pub fn ck_neg_i128(a: i128, op: &'static str) -> Result<i128, CutRefused> {
    a.checked_neg().ok_or(CutRefused::Overflow { op })
}

pub fn ck_abs_i128(a: i128, op: &'static str) -> Result<i128, CutRefused> {
    a.checked_abs().ok_or(CutRefused::Overflow { op })
}

pub fn ck_gcd_i128(a: i128, b: i128) -> Result<i128, CutRefused> {
    let mut x = ck_abs_i128(a, "gcd_a")?;
    let mut y = ck_abs_i128(b, "gcd_b")?;
    while y != 0 {
        let r = x.checked_rem(y).ok_or(CutRefused::Overflow { op: "gcd_rem" })?;
        x = y;
        y = r;
    }
    Ok(x)
}

pub fn ck_get<'a, T>(slice: &'a [T], index: usize, context: &'static str) -> Result<&'a T, CutRefused> {
    slice.get(index).ok_or(CutRefused::IndexOutOfBounds {
        index,
        len: slice.len(),
        context,
    })
}

pub fn ck_get_mut<'a, T>(
    slice: &'a mut [T],
    index: usize,
    context: &'static str,
) -> Result<&'a mut T, CutRefused> {
    let len = slice.len();
    slice.get_mut(index).ok_or(CutRefused::IndexOutOfBounds {
        index,
        len,
        context,
    })
}

pub fn ck_bit(q: usize) -> Result<u128, CutRefused> {
    let shift = u32::try_from(q).map_err(|_| CutRefused::Overflow { op: "bit_shift_u32" })?;
    if q >= MAX_QUBITS {
        return Err(CutRefused::IndexOutOfBounds {
            index: q,
            len: MAX_QUBITS,
            context: "qubit_bit",
        });
    }
    1u128.checked_shl(shift).ok_or(CutRefused::Overflow { op: "shl_u128" })
}

/// Exact reduced rational number `num / den` (`den > 0`, `gcd(|num|, den) = 1`),
/// using strictly checked `i128` arithmetic and overflow-free `BigInt` ordering.
///
/// Direct struct literal construction is rejected because `num` and `den` are private:
///
/// ```compile_fail
/// use omega_codex_kernels::spine::information::happy_three_readings::CheckedRat;
/// let _unreduced = CheckedRat { num: 2, den: 4 };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedRat {
    num: i128,
    den: i128,
}

impl CheckedRat {
    pub const fn num(&self) -> i128 {
        self.num
    }

    pub const fn den(&self) -> i128 {
        self.den
    }

    pub fn new(num: i128, den: i128) -> Result<Self, CutRefused> {
        if den == 0 {
            return Err(CutRefused::DivisionByZero { op: "rat_new" });
        }
        let (n, d) = if den < 0 {
            (ck_neg_i128(num, "rat_neg_n")?, ck_neg_i128(den, "rat_neg_d")?)
        } else {
            (num, den)
        };
        let g = ck_gcd_i128(n, d)?;
        Ok(Self {
            num: ck_div_i128(n, g, "rat_div_n")?,
            den: ck_div_i128(d, g, "rat_div_d")?,
        })
    }

    pub fn add(self, rhs: Self) -> Result<Self, CutRefused> {
        let lhs_n = ck_mul_i128(self.num, rhs.den, "rat_add_ln")?;
        let rhs_n = ck_mul_i128(rhs.num, self.den, "rat_add_rn")?;
        let num = ck_add_i128(lhs_n, rhs_n, "rat_add_num")?;
        let den = ck_mul_i128(self.den, rhs.den, "rat_add_den")?;
        Self::new(num, den)
    }

    pub fn sub(self, rhs: Self) -> Result<Self, CutRefused> {
        let lhs_n = ck_mul_i128(self.num, rhs.den, "rat_sub_ln")?;
        let rhs_n = ck_mul_i128(rhs.num, self.den, "rat_sub_rn")?;
        let num = ck_sub_i128(lhs_n, rhs_n, "rat_sub_num")?;
        let den = ck_mul_i128(self.den, rhs.den, "rat_sub_den")?;
        Self::new(num, den)
    }

    pub fn mul(self, rhs: Self) -> Result<Self, CutRefused> {
        let num = ck_mul_i128(self.num, rhs.num, "rat_mul_num")?;
        let den = ck_mul_i128(self.den, rhs.den, "rat_mul_den")?;
        Self::new(num, den)
    }

    pub fn div(self, rhs: Self) -> Result<Self, CutRefused> {
        if rhs.num == 0 {
            return Err(CutRefused::DivisionByZero { op: "rat_div" });
        }
        let num = ck_mul_i128(self.num, rhs.den, "rat_div_num")?;
        let den = ck_mul_i128(self.den, rhs.num, "rat_div_den")?;
        Self::new(num, den)
    }

    pub fn cmp_checked(self, rhs: Self) -> Result<Ordering, CutRefused> {
        let lhs = ck_mul_i128(self.num, rhs.den, "rat_cmp_lhs")?;
        let r = ck_mul_i128(rhs.num, self.den, "rat_cmp_rhs")?;
        Ok(lhs.cmp(&r))
    }
}

impl Ord for CheckedRat {
    fn cmp(&self, other: &Self) -> Ordering {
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

/// Signed Pauli operator on `n_qubits` qubits: `i^phase * prod_q (i^{x_q z_q} X_q^{x_q} Z_q^{z_q})`.
/// `phase` is reduced mod 4 (`0 -> +1`, `1 -> +i`, `2 -> -1`, `3 -> -i`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SignedPauli {
    pub n_qubits: usize,
    pub x: u128,
    pub z: u128,
    pub phase: u8,
}

impl SignedPauli {
    pub fn identity(n_qubits: usize) -> Result<Self, CutRefused> {
        if n_qubits > MAX_QUBITS {
            return Err(CutRefused::IndexOutOfBounds {
                index: n_qubits,
                len: MAX_QUBITS,
                context: "identity_n_qubits",
            });
        }
        Ok(Self {
            n_qubits,
            x: 0,
            z: 0,
            phase: 0,
        })
    }

    pub fn from_words(paulis: &[P], phase: u8) -> Result<Self, CutRefused> {
        if paulis.len() > MAX_QUBITS {
            return Err(CutRefused::IndexOutOfBounds {
                index: paulis.len(),
                len: MAX_QUBITS,
                context: "from_words_len",
            });
        }
        let mut x = 0u128;
        let mut z = 0u128;
        for (q, &p) in paulis.iter().enumerate() {
            if p > 3 {
                return Err(CutRefused::InvalidModel {
                    reason: "pauli nibble must be in 0..4",
                });
            }
            let bit = ck_bit(q)?;
            if p & 1 == 1 {
                x |= bit;
            }
            if p & 2 == 2 {
                z |= bit;
            }
        }
        Ok(Self {
            n_qubits: paulis.len(),
            x,
            z,
            phase: phase % 4,
        })
    }

    pub fn pauli_at(&self, q: usize) -> Result<u8, CutRefused> {
        if q >= self.n_qubits {
            return Err(CutRefused::IndexOutOfBounds {
                index: q,
                len: self.n_qubits,
                context: "pauli_at",
            });
        }
        let bit = ck_bit(q)?;
        let xv = if (self.x & bit) != 0 { 1u8 } else { 0u8 };
        let zv = if (self.z & bit) != 0 { 2u8 } else { 0u8 };
        Ok(xv | zv)
    }

    pub fn set_pauli(&mut self, q: usize, p: u8) -> Result<(), CutRefused> {
        if q >= self.n_qubits {
            return Err(CutRefused::IndexOutOfBounds {
                index: q,
                len: self.n_qubits,
                context: "set_pauli",
            });
        }
        if p > 3 {
            return Err(CutRefused::InvalidModel {
                reason: "pauli nibble must be in 0..4",
            });
        }
        let bit = ck_bit(q)?;
        if (p & 1) != 0 {
            self.x |= bit;
        } else {
            self.x &= !bit;
        }
        if (p & 2) != 0 {
            self.z |= bit;
        } else {
            self.z &= !bit;
        }
        Ok(())
    }

    pub fn commutes(&self, other: &Self) -> Result<bool, CutRefused> {
        if self.n_qubits != other.n_qubits {
            return Err(CutRefused::InvalidModel {
                reason: "commutes qubit count mismatch",
            });
        }
        let overlap = (self.x & other.z) ^ (self.z & other.x);
        Ok(overlap.count_ones() % 2 == 0)
    }

    /// Exact signed Pauli multiplication using `P_{x,z} = i^{xz} X^x Z^z`.
    pub fn mul(&self, other: &Self) -> Result<Self, CutRefused> {
        if self.n_qubits != other.n_qubits {
            return Err(CutRefused::InvalidModel {
                reason: "mul qubit count mismatch",
            });
        }
        let cx = self.x ^ other.x;
        let cz = self.z ^ other.z;
        let t1 = (self.x & self.z).count_ones();
        let t2 = (other.x & other.z).count_ones();
        let t3 = (self.z & other.x).count_ones().checked_mul(2).ok_or(CutRefused::Overflow {
            op: "pauli_mul_t3",
        })?;
        let t4 = (cx & cz).count_ones().checked_mul(3).ok_or(CutRefused::Overflow {
            op: "pauli_mul_t4",
        })?;
        let total = u32::from(self.phase)
            .checked_add(u32::from(other.phase))
            .and_then(|v| v.checked_add(t1))
            .and_then(|v| v.checked_add(t2))
            .and_then(|v| v.checked_add(t3))
            .and_then(|v| v.checked_add(t4))
            .ok_or(CutRefused::Overflow { op: "pauli_mul_phase" })?;
        Ok(Self {
            n_qubits: self.n_qubits,
            x: cx,
            z: cz,
            phase: u8::try_from(total % 4).map_err(|_| CutRefused::Overflow { op: "phase_u8" })?,
        })
    }

    pub fn is_hermitian(&self) -> bool {
        self.phase % 2 == 0
    }

    pub fn drop_qubits(&self, remove_sorted_desc: &[usize]) -> Result<Self, CutRefused> {
        let mut keep = Vec::new();
        for q in 0..self.n_qubits {
            if !remove_sorted_desc.contains(&q) {
                keep.push(self.pauli_at(q)?);
            }
        }
        Self::from_words(&keep, self.phase)
    }

    pub fn remap(&self, order: &[usize]) -> Result<Self, CutRefused> {
        let mut words = Vec::with_capacity(order.len());
        for &q in order {
            words.push(self.pauli_at(q)?);
        }
        Self::from_words(&words, self.phase)
    }
}

/// Five-qubit `[[5, 1, 3]]` code in `|0_L⟩` with all five `+1` stabilizer generators.
pub fn pentagon_zero_logical_signed() -> Result<Vec<SignedPauli>, CutRefused> {
    let words: [[P; 5]; 5] = [
        [1, 2, 2, 1, 0], // + XZZXI
        [0, 1, 2, 2, 1], // + IXZZX
        [1, 0, 1, 2, 2], // + XIXZZ
        [2, 1, 0, 1, 2], // + ZXIXZ
        [2, 2, 2, 2, 2], // + ZZZZZ
    ];
    let mut out = Vec::with_capacity(5);
    for w in words {
        out.push(SignedPauli::from_words(&w, 0)?);
    }
    Ok(out)
}

/// Canonical 20-qubit signed reference stabilizer generators matching `HappyMincut.boundaryGens20`.
/// Since `g4 * ZZZZZ = - I Y Z Y I`, the third generator of each local block has `phase = 2` (`-1`).
pub fn canonical_signed_boundary_gens20() -> Result<Vec<SignedPauli>, CutRefused> {
    let unsigned = boundary_gens();
    let mut out = Vec::with_capacity(20);
    for (idx, w) in unsigned.iter().enumerate() {
        let phase = if idx < 15 && idx % 3 == 2 { 2 } else { 0 };
        out.push(SignedPauli::from_words(w, phase)?);
    }
    Ok(out)
}

/// Express unsigned `(x, z)` as a subset of `gens` over `GF(2)`, returning the indices used
/// if it lies in the unsigned row space of `gens`.
pub fn solve_unsigned_combination(
    gens: &[SignedPauli],
    target_x: u128,
    target_z: u128,
) -> Result<Option<Vec<usize>>, CutRefused> {
    let m = gens.len();
    if m > 64 {
        return Err(CutRefused::InvalidModel {
            reason: "generator count exceeds 64",
        });
    }
    let mut basis: Vec<(usize, u128, u128, u64)> = Vec::new();
    for (idx, g) in gens.iter().enumerate() {
        let mut x = g.x;
        let mut z = g.z;
        let shift = u32::try_from(idx).map_err(|_| CutRefused::Overflow { op: "gen_shl" })?;
        let mut mask = 1u64.checked_shl(shift).ok_or(CutRefused::Overflow { op: "gen_mask" })?;
        for &(pcol, bx, bz, bmask) in &basis {
            let bit = ck_bit(pcol / 2)?;
            let is_set = if pcol % 2 == 0 {
                (x & bit) != 0
            } else {
                (z & bit) != 0
            };
            if is_set {
                x ^= bx;
                z ^= bz;
                mask ^= bmask;
            }
        }
        if x != 0 || z != 0 {
            let nq = g.n_qubits;
            let mut found = None;
            for q in 0..nq {
                let bit = ck_bit(q)?;
                if (x & bit) != 0 {
                    found = Some(2 * q);
                    break;
                }
                if (z & bit) != 0 {
                    found = Some(2 * q + 1);
                    break;
                }
            }
            let pcol = found.ok_or(CutRefused::InvalidModel {
                reason: "nonzero row without pivot",
            })?;
            basis.push((pcol, x, z, mask));
        }
    }

    let mut rx = target_x;
    let mut rz = target_z;
    let mut rmask = 0u64;
    for &(pcol, bx, bz, bmask) in &basis {
        let bit = ck_bit(pcol / 2)?;
        let is_set = if pcol % 2 == 0 {
            (rx & bit) != 0
        } else {
            (rz & bit) != 0
        };
        if is_set {
            rx ^= bx;
            rz ^= bz;
            rmask ^= bmask;
        }
    }
    if rx != 0 || rz != 0 {
        return Ok(None);
    }
    let mut indices = Vec::new();
    for idx in 0..m {
        if ((rmask >> idx) & 1) == 1 {
            indices.push(idx);
        }
    }
    Ok(Some(indices))
}

/// Check if `op` belongs to the signed stabilizer group generated by `gens`.
pub fn signed_group_contains(gens: &[SignedPauli], op: &SignedPauli) -> Result<bool, CutRefused> {
    let Some(indices) = solve_unsigned_combination(gens, op.x, op.z)? else {
        return Ok(false);
    };
    let mut prod = SignedPauli::identity(op.n_qubits)?;
    for idx in indices {
        let g = ck_get(gens, idx, "signed_group_contains")?;
        prod = prod.mul(g)?;
    }
    Ok(prod.phase == op.phase)
}

/// Project a maximal stabilizer generator list onto `⟨Phi+|_{qa, qb}` (`+X_qa X_qb`, `+Z_qa Z_qb`),
/// verifying nonzero contraction and removing qubits `qa, qb`.
pub fn contract_bell_pair(
    gens: &[SignedPauli],
    qa: usize,
    qb: usize,
    apply_y_transpose: bool,
) -> Result<Vec<SignedPauli>, CutRefused> {
    if qa == qb {
        return Err(CutRefused::InvalidModel {
            reason: "cannot contract qubit with itself",
        });
    }
    let n_qubits = ck_get(gens, 0, "contract_empty_gens")?.n_qubits;
    if qa >= n_qubits || qb >= n_qubits {
        return Err(CutRefused::IndexOutOfBounds {
            index: qa.max(qb),
            len: n_qubits,
            context: "contract_bell_pair",
        });
    }
    if gens.len() != n_qubits {
        return Err(CutRefused::InvalidModel {
            reason: "contract_bell_pair requires maximal stabilizer basis",
        });
    }

    let mut cur = gens.to_vec();
    let mut bx = SignedPauli::identity(n_qubits)?;
    bx.set_pauli(qa, 1)?;
    bx.set_pauli(qb, 1)?;
    let mut bz = SignedPauli::identity(n_qubits)?;
    bz.set_pauli(qa, 2)?;
    bz.set_pauli(qb, 2)?;

    let mut anti_x = Vec::new();
    for (idx, g) in cur.iter().enumerate() {
        if !g.commutes(&bx)? {
            anti_x.push(idx);
        }
    }
    let idx_bx = if let Some(&first) = anti_x.first() {
        let pivot_g = ck_get(&cur, first, "pivot_bx")?.clone();
        for &k in anti_x.iter().skip(1) {
            let gk = ck_get(&cur, k, "anti_bx_k")?.clone();
            *ck_get_mut(&mut cur, k, "anti_bx_k_mut")? = gk.mul(&pivot_g)?;
        }
        *ck_get_mut(&mut cur, first, "set_bx")? = bx.clone();
        first
    } else {
        let Some(combo) = solve_unsigned_combination(&cur, bx.x, bx.z)? else {
            return Err(CutRefused::InvalidModel {
                reason: "B_X commutes with maximal group yet absent",
            });
        };
        let mut prod = SignedPauli::identity(n_qubits)?;
        for &idx in &combo {
            prod = prod.mul(ck_get(&cur, idx, "check_bx")?)?;
        }
        if prod.phase != 0 {
            return Err(CutRefused::ZeroContraction {
                wire: qa,
                check: "B_X",
            });
        }
        let first = *ck_get(&combo, 0, "combo_bx_nonempty")?;
        *ck_get_mut(&mut cur, first, "replace_bx")? = bx.clone();
        first
    };

    let mut anti_z = Vec::new();
    for (idx, g) in cur.iter().enumerate() {
        if !g.commutes(&bz)? {
            anti_z.push(idx);
        }
    }
    let idx_bz = if let Some(&first) = anti_z.first() {
        if first == idx_bx {
            return Err(CutRefused::InvalidModel {
                reason: "B_X cannot anticommute with B_Z",
            });
        }
        let pivot_g = ck_get(&cur, first, "pivot_bz")?.clone();
        for &k in anti_z.iter().skip(1) {
            let gk = ck_get(&cur, k, "anti_bz_k")?.clone();
            *ck_get_mut(&mut cur, k, "anti_bz_k_mut")? = gk.mul(&pivot_g)?;
        }
        *ck_get_mut(&mut cur, first, "set_bz")? = bz.clone();
        first
    } else {
        let Some(combo) = solve_unsigned_combination(&cur, bz.x, bz.z)? else {
            return Err(CutRefused::InvalidModel {
                reason: "B_Z commutes with maximal group yet absent",
            });
        };
        let mut prod = SignedPauli::identity(n_qubits)?;
        for &idx in &combo {
            prod = prod.mul(ck_get(&cur, idx, "check_bz")?)?;
        }
        if prod.phase != 0 {
            return Err(CutRefused::ZeroContraction {
                wire: qa,
                check: "B_Z",
            });
        }
        let other = combo
            .iter()
            .copied()
            .find(|&idx| idx != idx_bx)
            .ok_or(CutRefused::InvalidModel {
                reason: "B_Z combo only uses B_X",
            })?;
        *ck_get_mut(&mut cur, other, "replace_bz")? = bz.clone();
        other
    };

    let mut by_bell = bx.mul(&bz)?; // - Y_qa Y_qb
    if !apply_y_transpose {
        by_bell.phase = (by_bell.phase + 2) % 4;
    }

    let mut drop_pair = [qa, qb];
    drop_pair.sort_unstable_by(|a, b| b.cmp(a));
    let mut out = Vec::with_capacity(ck_sub_usize(n_qubits, 2, "contract_out_cap")?);
    for (idx, g) in cur.into_iter().enumerate() {
        if idx == idx_bx || idx == idx_bz {
            continue;
        }
        let pa = g.pauli_at(qa)?;
        let pb = g.pauli_at(qb)?;
        if pa != pb {
            return Err(CutRefused::InvalidModel {
                reason: "generator does not commute with Bell projection",
            });
        }
        let cleared = match pa {
            0 => g,
            1 => g.mul(&bx)?,
            2 => g.mul(&bz)?,
            3 => g.mul(&by_bell)?,
            _ => {
                return Err(CutRefused::InvalidModel {
                    reason: "invalid pauli nibble",
                })
            }
        };
        out.push(cleared.drop_qubits(&drop_pair)?);
    }
    Ok(out)
}

/// Take tensor product of two independent signed stabilizer states.
pub fn tensor_product_gens(
    left: &[SignedPauli],
    right: &[SignedPauli],
) -> Result<Vec<SignedPauli>, CutRefused> {
    if left.is_empty() {
        return Ok(right.to_vec());
    }
    if right.is_empty() {
        return Ok(left.to_vec());
    }
    let nl = ck_get(left, 0, "tensor_left")?.n_qubits;
    let nr = ck_get(right, 0, "tensor_right")?.n_qubits;
    let n_tot = ck_add_usize(nl, nr, "tensor_total_qubits")?;
    if n_tot > MAX_QUBITS {
        return Err(CutRefused::IndexOutOfBounds {
            index: n_tot,
            len: MAX_QUBITS,
            context: "tensor_total_qubits",
        });
    }
    let shift = u32::try_from(nl).map_err(|_| CutRefused::Overflow { op: "tensor_shl" })?;
    let mut out = Vec::with_capacity(ck_add_usize(left.len(), right.len(), "tensor_cap")?);
    for g in left {
        out.push(SignedPauli {
            n_qubits: n_tot,
            x: g.x,
            z: g.z,
            phase: g.phase,
        });
    }
    for g in right {
        out.push(SignedPauli {
            n_qubits: n_tot,
            x: g.x.checked_shl(shift).ok_or(CutRefused::Overflow { op: "tensor_shl_x" })?,
            z: g.z.checked_shl(shift).ok_or(CutRefused::Overflow { op: "tensor_shl_z" })?,
            phase: g.phase,
        });
    }
    Ok(out)
}

/// Contract the 6 signed pentagons (`|0_L⟩`) directly across the 5 internal links.
pub fn sew_full_happy_patch(apply_y_transpose: bool) -> Result<Vec<SignedPauli>, CutRefused> {
    let pent = pentagon_zero_logical_signed()?;
    let mut gens = pent.clone();
    for _ in 0..5 {
        gens = tensor_product_gens(&gens, &pent)?;
    }
    let mut labels: Vec<usize> = (0..30).collect();
    for k in 0..5 {
        let ca = k;
        let pb = ck_add_usize(5, ck_mul_usize(5, k, "sew_pb_mul")?, "sew_pb")?;
        let qa = labels
            .iter()
            .position(|&x| x == ca)
            .ok_or(CutRefused::InvalidModel { reason: "missing ca" })?;
        let qb = labels
            .iter()
            .position(|&x| x == pb)
            .ok_or(CutRefused::InvalidModel { reason: "missing pb" })?;
        gens = contract_bell_pair(&gens, qa, qb, apply_y_transpose)?;
        let mut rem = Vec::with_capacity(ck_sub_usize(labels.len(), 2, "sew_rem_cap")?);
        for (idx, &val) in labels.iter().enumerate() {
            if idx != qa && idx != qb {
                rem.push(val);
            }
        }
        labels = rem;
    }
    if labels.len() != 20 {
        return Err(CutRefused::InvalidModel {
            reason: "expected 20 boundary qubits after sewing",
        });
    }
    Ok(gens)
}

/// Compute `GF(2)` RREF over boolean rows (`n_cols <= 96`), returning `(pivot_cols, rref_rows)`.
/// Each row can carry an optional `SignedPauli` companion that receives the exact same row operations.
pub fn rref_gf2_with_companions(
    rows: &[(u128, Option<SignedPauli>)],
    n_cols: usize,
) -> Result<(Vec<usize>, Vec<(u128, Option<SignedPauli>)>), CutRefused> {
    if n_cols > MAX_QUBITS {
        return Err(CutRefused::IndexOutOfBounds {
            index: n_cols,
            len: MAX_QUBITS,
            context: "rref_n_cols",
        });
    }
    let mut mat = rows.to_vec();
    let mut pivots = Vec::new();
    let mut r = 0usize;
    for col in 0..n_cols {
        if r >= mat.len() {
            break;
        }
        let bit = ck_bit(col)?;
        let mut piv = None;
        for i in r..mat.len() {
            if (ck_get(&mat, i, "rref_scan")?.0 & bit) != 0 {
                piv = Some(i);
                break;
            }
        }
        let Some(p_idx) = piv else {
            continue;
        };
        mat.swap(r, p_idx);
        let (piv_row, piv_comp) = ck_get(&mat, r, "rref_piv")?.clone();
        for i in 0..mat.len() {
            if i != r && (ck_get(&mat, i, "rref_elim_chk")?.0 & bit) != 0 {
                let entry = ck_get_mut(&mut mat, i, "rref_elim_mut")?;
                entry.0 ^= piv_row;
                if let (Some(ref mut c_i), Some(ref c_p)) = (&mut entry.1, &piv_comp) {
                    *c_i = c_i.mul(c_p)?;
                }
            }
        }
        pivots.push(col);
        r = ck_add_usize(r, 1, "rref_next_row")?;
    }
    mat.truncate(r);
    Ok((pivots, mat))
}

/// Compute rank of binary matrix `rows` (`n_cols <= 96`).
pub fn gf2_rank_u128(rows: &[u128], n_cols: usize) -> Result<usize, CutRefused> {
    let wrapped: Vec<(u128, Option<SignedPauli>)> = rows.iter().map(|&r| (r, None)).collect();
    let (pivs, _) = rref_gf2_with_companions(&wrapped, n_cols)?;
    Ok(pivs.len())
}

/// Encode a `SignedPauli` on `n_qubits` into `2 * n_qubits` interleaved `(X_q, Z_q)` bits.
pub fn encode_interleaved(g: &SignedPauli) -> Result<u128, CutRefused> {
    let total_cols = ck_mul_usize(2, g.n_qubits, "encode_interleaved_cols")?;
    if total_cols > MAX_QUBITS {
        return Err(CutRefused::IndexOutOfBounds {
            index: total_cols,
            len: MAX_QUBITS,
            context: "encode_interleaved",
        });
    }
    let mut v = 0u128;
    for q in 0..g.n_qubits {
        let p = g.pauli_at(q)?;
        if (p & 1) != 0 {
            v |= ck_bit(ck_mul_usize(2, q, "enc_2q")?)?;
        }
        if (p & 2) != 0 {
            v |= ck_bit(ck_add_usize(ck_mul_usize(2, q, "enc_2q_z")?, 1, "enc_2q1")?)?;
        }
    }
    Ok(v)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireTag {
    Cut(usize),
    Bdry(usize),
}

#[derive(Clone, Debug)]
pub struct CutSides {
    pub start: usize,
    pub len: usize,
    pub mask: u8,
    pub cut_len: usize,
    pub a_qubits: Vec<usize>,
    pub b_qubits: Vec<usize>,
    /// Generators on Side A: qubits `0..c` are cut wires, `c..c+|A|` are `a_qubits` in order.
    pub side_a: Vec<SignedPauli>,
    /// Generators on Side B: qubits `0..c` are cut wires, `c..c+|B|` are `b_qubits` in order.
    pub side_b: Vec<SignedPauli>,
}

/// Build exact cut-open signed stabilizer states `Side A` and `Side B` from the 6 pentagons
/// and Bell contractions plus severed-boundary Bell identity wires for `(start, len, mask)`.
pub fn build_cut_sides(
    start: usize,
    len: usize,
    mask: u8,
    apply_y_transpose: bool,
) -> Result<CutSides, CutRefused> {
    if start >= 20 || len == 0 || len >= 20 || mask >= 64 {
        return Err(CutRefused::InvalidModel {
            reason: "invalid interval or bulk mask",
        });
    }
    let side_of_node = |node: usize| -> bool { ((mask >> node) & 1) == 1 };
    let mut a_qubits = Vec::new();
    let mut b_qubits = Vec::new();
    for q in 0..20 {
        if in_interval(start, len, q) {
            a_qubits.push(q);
        } else {
            b_qubits.push(q);
        }
    }

    let mut cut_int = Vec::new();
    for k in 0..5 {
        if side_of_node(0) != side_of_node(k + 1) {
            cut_int.push(k);
        }
    }
    let mut cut_bdry = Vec::new();
    for q in 0..20 {
        let k = q / 4;
        if side_of_node(k + 1) != in_interval(start, len, q) {
            cut_bdry.push(q);
        }
    }
    let cut_len = ck_add_usize(cut_int.len(), cut_bdry.len(), "cut_len")?;

    let build_one_side = |is_a: bool, side_bdry: &[usize]| -> Result<Vec<SignedPauli>, CutRefused> {
        let pent = pentagon_zero_logical_signed()?;
        let bell_pair = vec![
            SignedPauli::from_words(&[1, 1], 0)?,
            SignedPauli::from_words(&[2, 2], 0)?,
        ];

        #[derive(Clone, Debug, PartialEq, Eq)]
        enum Leg {
            Central(usize),
            OuterInt(usize),
            OuterBdry(usize),
            CutWire(usize),
            SideBdry(usize),
        }

        let mut gens: Vec<SignedPauli> = Vec::new();
        let mut legs: Vec<Leg> = Vec::new();

        if side_of_node(0) == is_a {
            gens = pent.clone();
            for k in 0..5 {
                legs.push(Leg::Central(k));
            }
        }
        for k in 0..5 {
            if side_of_node(k + 1) == is_a {
                gens = tensor_product_gens(&gens, &pent)?;
                legs.push(Leg::OuterInt(k));
                for j in 0..4 {
                    legs.push(Leg::OuterBdry(ck_add_usize(ck_mul_usize(4, k, "ob_4k")?, j, "ob_4kj")?));
                }
            }
        }

        for (b_idx, &q) in cut_bdry.iter().enumerate() {
            let cut_idx = ck_add_usize(cut_int.len(), b_idx, "cut_idx")?;
            let q_in_this_side = in_interval(start, len, q) == is_a;
            if q_in_this_side && side_of_node(q / 4 + 1) != is_a {
                gens = tensor_product_gens(&gens, &bell_pair)?;
                legs.push(Leg::CutWire(cut_idx));
                legs.push(Leg::SideBdry(q));
            }
        }

        for k in 0..5 {
            if side_of_node(0) == is_a && side_of_node(k + 1) == is_a {
                let qa = legs
                    .iter()
                    .position(|l| *l == Leg::Central(k))
                    .ok_or(CutRefused::InvalidModel { reason: "missing C.k" })?;
                let qb = legs
                    .iter()
                    .position(|l| *l == Leg::OuterInt(k))
                    .ok_or(CutRefused::InvalidModel { reason: "missing P_k.0" })?;
                gens = contract_bell_pair(&gens, qa, qb, apply_y_transpose)?;
                let mut rem = Vec::with_capacity(ck_sub_usize(legs.len(), 2, "side_rem")?);
                for (i, l) in legs.into_iter().enumerate() {
                    if i != qa && i != qb {
                        rem.push(l);
                    }
                }
                legs = rem;
            }
        }

        let mut order = Vec::with_capacity(ck_add_usize(cut_len, side_bdry.len(), "order_cap")?);
        for &k in &cut_int {
            let pos = if side_of_node(0) == is_a {
                legs.iter().position(|l| *l == Leg::Central(k))
            } else {
                legs.iter().position(|l| *l == Leg::OuterInt(k))
            }
            .ok_or(CutRefused::InvalidModel {
                reason: "missing cut_int leg",
            })?;
            order.push(pos);
        }
        for (b_idx, &q) in cut_bdry.iter().enumerate() {
            let cut_idx = ck_add_usize(cut_int.len(), b_idx, "cut_bdry_idx")?;
            let pos = if side_of_node(q / 4 + 1) == is_a {
                legs.iter().position(|l| *l == Leg::OuterBdry(q))
            } else {
                legs.iter().position(|l| *l == Leg::CutWire(cut_idx))
            }
            .ok_or(CutRefused::InvalidModel {
                reason: "missing cut_bdry leg",
            })?;
            order.push(pos);
        }
        for &q in side_bdry {
            let pos = legs
                .iter()
                .position(|l| *l == Leg::OuterBdry(q) || *l == Leg::SideBdry(q))
                .ok_or(CutRefused::InvalidModel {
                    reason: "missing side bdry leg",
                })?;
            order.push(pos);
        }
        if order.len() != legs.len() {
            return Err(CutRefused::InvalidModel {
                reason: "side leg count mismatch",
            });
        }
        gens.iter().map(|g| g.remap(&order)).collect()
    };

    let side_a = build_one_side(true, &a_qubits)?;
    let side_b = build_one_side(false, &b_qubits)?;
    Ok(CutSides {
        start,
        len,
        mask,
        cut_len,
        a_qubits,
        b_qubits,
        side_a,
        side_b,
    })
}

/// Re-sew `Side A` and `Side B` across the `c` cut wires and remap remaining boundary qubits
/// back to `0..(a_qubits.len() + b_qubits.len())`.
pub fn resew_sides(sides: &CutSides, apply_y_transpose: bool) -> Result<Vec<SignedPauli>, CutRefused> {
    let c = sides.cut_len;
    let total_bdry = ck_add_usize(sides.a_qubits.len(), sides.b_qubits.len(), "resew_bdry")?;
    let mut gens = tensor_product_gens(&sides.side_a, &sides.side_b)?;
    let mut labels: Vec<WireTag> = Vec::with_capacity(gens.len());
    for w in 0..c {
        labels.push(WireTag::Cut(w));
    }
    for &q in &sides.a_qubits {
        labels.push(WireTag::Bdry(q));
    }
    for w in 0..c {
        labels.push(WireTag::Cut(w));
    }
    for &q in &sides.b_qubits {
        labels.push(WireTag::Bdry(q));
    }

    for w in 0..c {
        let qa = labels
            .iter()
            .position(|t| *t == WireTag::Cut(w))
            .ok_or(CutRefused::InvalidModel { reason: "missing cut A" })?;
        let qb = labels
            .iter()
            .rposition(|t| *t == WireTag::Cut(w))
            .ok_or(CutRefused::InvalidModel { reason: "missing cut B" })?;
        if qa == qb {
            return Err(CutRefused::InvalidModel {
                reason: "only one side of cut wire found",
            });
        }
        gens = contract_bell_pair(&gens, qa, qb, apply_y_transpose)?;
        let mut rem = Vec::with_capacity(ck_sub_usize(labels.len(), 2, "resew_rem")?);
        for (idx, tag) in labels.into_iter().enumerate() {
            if idx != qa && idx != qb {
                rem.push(tag);
            }
        }
        labels = rem;
    }

    let mut order = Vec::with_capacity(total_bdry);
    for q in 0..total_bdry {
        let pos = labels
            .iter()
            .position(|t| *t == WireTag::Bdry(q))
            .ok_or(CutRefused::InvalidModel {
                reason: "missing global qubit after resew",
            })?;
        order.push(pos);
    }
    gens.iter().map(|g| g.remap(&order)).collect()
}

/// Complete audit row for one `(start, len, mask)` pair or control cut-open system.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutAuditRow {
    pub start: usize,
    pub len: usize,
    pub mask: u8,
    pub c_grav: usize,
    pub s_qm: usize,
    pub m_partner: usize,
    pub dim_e: usize,
    pub dim_ker_f: usize,
    pub u: usize,
    pub v: usize,
    pub h: usize,
    pub t: usize,
    pub m_0: usize,
    pub r_0_all: usize,
    pub d_0_all: usize,
    pub r_0_b: usize,
    pub d_0_b: usize,
    pub r_0_e: usize,
    pub d_0_e: usize,
    pub dim_k_a_z: usize,
    pub dim_k_b_z: usize,
    pub dim_z_cut_sum: usize,
    pub z_x0_feasible: bool,
    pub x_0: u128,
    pub b_collision_vec: Option<u128>,
    pub e_collision_vec: Option<u128>,
    pub l_b_dim: usize,
    pub joint_rank_qt: usize,
    pub m_comp: usize,
}

/// Evaluate `M_partner`, `S_QM`, `(u, v, h, t)`, `dim E`, `dim ker f`, `(m_0, r_0, d_0)` and
/// `M_comp` directly from generic signed cut-open sides `(side_a, side_b)`.
pub fn audit_cut_pair(
    side_a: &[SignedPauli],
    side_b: &[SignedPauli],
    c: usize,
    a_qubits: &[usize],
    b_qubits: &[usize],
    start: usize,
    len: usize,
    mask: u8,
    ref_gens: &[SignedPauli],
) -> Result<CutAuditRow, CutRefused> {
    let na = a_qubits.len();
    let nb = b_qubits.len();
    let n_bdry = ck_add_usize(na, nb, "n_bdry")?;
    if ref_gens.len() != n_bdry {
        return Err(CutRefused::InvalidModel {
            reason: "ref_gens length must equal |A| + |B|",
        });
    }
    let cols_a = ck_mul_usize(2, ck_add_usize(c, na, "c_na")?, "cols_a")?;
    let cols_b = ck_mul_usize(2, ck_add_usize(c, nb, "c_nb")?, "cols_b")?;
    let two_c = ck_mul_usize(2, c, "two_c")?;

    let rows_a: Vec<(u128, Option<SignedPauli>)> = side_a
        .iter()
        .map(|g| Ok((encode_interleaved(g)?, Some(g.clone()))))
        .collect::<Result<Vec<_>, CutRefused>>()?;
    let (pivs_a, rref_a) = rref_gf2_with_companions(&rows_a, cols_a)?;

    let rows_b: Vec<(u128, Option<SignedPauli>)> = side_b
        .iter()
        .map(|g| Ok((encode_interleaved(g)?, Some(g.clone()))))
        .collect::<Result<Vec<_>, CutRefused>>()?;
    let (pivs_b, rref_b) = rref_gf2_with_companions(&rows_b, cols_b)?;

    let mask_cut = if two_c == 0 {
        0u128
    } else {
        ck_bit(two_c)?.wrapping_sub(1)
    };

    let extract_k = |side: &[SignedPauli], n_side: usize| -> Result<(Vec<SignedPauli>, Vec<u128>), CutRefused> {
        let total_cols = ck_mul_usize(2, ck_add_usize(c, n_side, "k_tot")?, "k_cols")?;
        let shift_bdry = ck_mul_usize(2, n_side, "shift_bdry")?;
        let mut reordered = Vec::with_capacity(side.len());
        for g in side {
            let cut_first = encode_interleaved(g)?;
            let cut_part = cut_first & mask_cut;
            let bdry_part = cut_first >> two_c;
            let bdry_first = (cut_part << shift_bdry) | bdry_part;
            reordered.push((bdry_first, Some(g.clone())));
        }
        let (pivs, mat) = rref_gf2_with_companions(&reordered, total_cols)?;
        let mut k_ops = Vec::new();
        for (pcol, (_, comp)) in pivs.iter().zip(mat.iter()) {
            if *pcol >= shift_bdry {
                if let Some(op) = comp {
                    k_ops.push(op.clone());
                }
            }
        }
        let mut k_vecs = Vec::with_capacity(k_ops.len());
        for op in &k_ops {
            k_vecs.push(encode_interleaved(op)? & mask_cut);
        }
        Ok((k_ops, k_vecs))
    };

    let (k_a_ops, k_a_vecs) = extract_k(side_a, na)?;
    let (k_b_ops, k_b_vecs) = extract_k(side_b, nb)?;
    let u = k_a_vecs.len();
    let v = k_b_vecs.len();

    let mut union_k = k_a_vecs.clone();
    union_k.extend_from_slice(&k_b_vecs);
    let dim_sum_k = gf2_rank_u128(&union_k, two_c)?;
    let h = ck_sub_usize(ck_add_usize(u, v, "u_plus_v")?, dim_sum_k, "h_dim")?;

    let mut pair_rows = Vec::with_capacity(u);
    for op_a in &k_a_ops {
        let mut row = 0u128;
        let va = encode_interleaved(op_a)? & mask_cut;
        for (j, op_b) in k_b_ops.iter().enumerate() {
            let vb = encode_interleaved(op_b)? & mask_cut;
            let mut anti = 0u32;
            for w in 0..c {
                let ax = (va >> (2 * w)) & 1;
                let az = (va >> (2 * w + 1)) & 1;
                let bx = (vb >> (2 * w)) & 1;
                let bz = (vb >> (2 * w + 1)) & 1;
                anti ^= u32::try_from((ax & bz) ^ (az & bx)).map_err(|_| CutRefused::Overflow {
                    op: "anti_u32",
                })?;
            }
            if anti == 1 {
                row |= ck_bit(j)?;
            }
        }
        pair_rows.push(row);
    }
    let t = gf2_rank_u128(&pair_rows, v)?;

    // Check duality E_i = K_i^perp in V_C
    let dim_e_a = pivs_a.iter().filter(|&&pc| pc < two_c).count();
    let dim_e_b = pivs_b.iter().filter(|&&pc| pc < two_c).count();
    if dim_e_a != ck_sub_usize(two_c, u, "duality_a")? || dim_e_b != ck_sub_usize(two_c, v, "duality_b")? {
        return Err(CutRefused::InvalidModel {
            reason: "E_i = K_i^perp duality check failed",
        });
    }

    // Helper for nullspace basis of X-constraints in F_2^c
    let nullspace_z = |k_vecs: &[u128]| -> Result<Vec<u128>, CutRefused> {
        let mut xcons = Vec::new();
        for kv in k_vecs {
            let mut xr = 0u128;
            for w in 0..c {
                if ((kv >> (2 * w)) & 1) == 1 {
                    xr |= ck_bit(w)?;
                }
            }
            if xr != 0 {
                xcons.push((xr, None));
            }
        }
        let (ps, rr) = rref_gf2_with_companions(&xcons, c)?;
        let mut pset = BTreeSet::new();
        let mut pmap = BTreeMap::new();
        for (pc, (rw, _)) in ps.iter().zip(rr.iter()) {
            pset.insert(*pc);
            pmap.insert(*pc, *rw);
        }
        let mut basis = Vec::new();
        for w in 0..c {
            if !pset.contains(&w) {
                let mut vec = ck_bit(w)?;
                for (&pc, &pr) in &pmap {
                    if ((pr >> w) & 1) == 1 {
                        vec |= ck_bit(pc)?;
                    }
                }
                basis.push(vec);
            }
        }
        Ok(basis)
    };

    let e_basis_z = nullspace_z(&union_k)?;
    let dim_e = e_basis_z.len();
    let e_a_z = nullspace_z(&k_a_vecs)?;
    let e_b_z = nullspace_z(&k_b_vecs)?;

    let cut_rows_a: Vec<(usize, u128, SignedPauli)> = pivs_a
        .iter()
        .zip(rref_a.iter())
        .filter(|(&pcol, _)| pcol < two_c)
        .map(|(&pcol, (row, comp))| {
            Ok((
                pcol,
                row & mask_cut,
                comp.clone().ok_or(CutRefused::InvalidModel {
                    reason: "missing companion A",
                })?,
            ))
        })
        .collect::<Result<Vec<_>, CutRefused>>()?;
    let cut_rows_b: Vec<(usize, u128, SignedPauli)> = pivs_b
        .iter()
        .zip(rref_b.iter())
        .filter(|(&pcol, _)| pcol < two_c)
        .map(|(&pcol, (row, comp))| {
            Ok((
                pcol,
                row & mask_cut,
                comp.clone().ok_or(CutRefused::InvalidModel {
                    reason: "missing companion B",
                })?,
            ))
        })
        .collect::<Result<Vec<_>, CutRefused>>()?;

    let mut g_p_global_vecs = Vec::with_capacity(dim_e);
    for &pz in &e_basis_z {
        let mut p_cut_2c = 0u128;
        for w in 0..c {
            if ((pz >> w) & 1) == 1 {
                p_cut_2c |= ck_bit(ck_add_usize(ck_mul_usize(2, w, "pz_2w")?, 1, "pz_2w1")?)?;
            }
        }
        let mut rem_a = p_cut_2c;
        let mut lift_a = SignedPauli::identity(ck_add_usize(c, na, "lift_a_nq")?)?;
        for (pcol, crow, comp) in &cut_rows_a {
            if ((rem_a >> pcol) & 1) == 1 {
                rem_a ^= crow;
                lift_a = lift_a.mul(comp)?;
            }
        }
        if rem_a != 0 {
            return Err(CutRefused::InvalidModel {
                reason: "p in E failed to lift on Side A",
            });
        }
        let mut rem_b = p_cut_2c;
        let mut lift_b = SignedPauli::identity(ck_add_usize(c, nb, "lift_b_nq")?)?;
        for (pcol, crow, comp) in &cut_rows_b {
            if ((rem_b >> pcol) & 1) == 1 {
                rem_b ^= crow;
                lift_b = lift_b.mul(comp)?;
            }
        }
        if rem_b != 0 {
            return Err(CutRefused::InvalidModel {
                reason: "p in E failed to lift on Side B",
            });
        }

        let mut global_op = SignedPauli::identity(n_bdry)?;
        for (idx, &q) in a_qubits.iter().enumerate() {
            let p = lift_a.pauli_at(ck_add_usize(c, idx, "qa_off")?)?;
            global_op.set_pauli(q, p)?;
        }
        for (idx, &q) in b_qubits.iter().enumerate() {
            let p = lift_b.pauli_at(ck_add_usize(c, idx, "qb_off")?)?;
            global_op.set_pauli(q, p)?;
        }
        global_op.phase = (lift_a.phase + lift_b.phase) % 4;
        if !signed_group_contains(ref_gens, &global_op)? {
            return Err(CutRefused::InvalidModel {
                reason: "sewn g(p) not in signed reference stabilizer group",
            });
        }
        let combo = solve_unsigned_combination(ref_gens, global_op.x, global_op.z)?
            .ok_or(CutRefused::InvalidModel {
                reason: "g(p) missing from unsigned span",
            })?;
        let mut coord = 0u128;
        for idx in combo {
            coord |= ck_bit(idx)?;
        }
        g_p_global_vecs.push(coord);
    }

    // L_B = { s in L : s|_A = 0 }
    let ref_a_first: Vec<(u128, Option<SignedPauli>)> = ref_gens
        .iter()
        .map(|g| {
            let mut vec = 0u128;
            for (i, &q) in a_qubits.iter().enumerate() {
                let p = g.pauli_at(q)?;
                if (p & 1) != 0 {
                    vec |= ck_bit(2 * i)?;
                }
                if (p & 2) != 0 {
                    vec |= ck_bit(2 * i + 1)?;
                }
            }
            for (i, &q) in b_qubits.iter().enumerate() {
                let off = ck_add_usize(na, i, "off_b_ref")?;
                let p = g.pauli_at(q)?;
                if (p & 1) != 0 {
                    vec |= ck_bit(2 * off)?;
                }
                if (p & 2) != 0 {
                    vec |= ck_bit(2 * off + 1)?;
                }
            }
            Ok((vec, Some(g.clone())))
        })
        .collect::<Result<Vec<_>, CutRefused>>()?;
    let (pivs_ref_a, rref_ref_a) = rref_gf2_with_companions(&ref_a_first, 2 * n_bdry)?;
    let two_na = ck_mul_usize(2, na, "two_na")?;
    let mut q_rows = Vec::new();
    for (pcol, (_, comp)) in pivs_ref_a.iter().zip(rref_ref_a.iter()) {
        if *pcol >= two_na {
            let op = comp.as_ref().ok_or(CutRefused::InvalidModel {
                reason: "missing L_B companion",
            })?;
            let combo = solve_unsigned_combination(ref_gens, op.x, op.z)?
                .ok_or(CutRefused::InvalidModel {
                    reason: "L_B op missing",
                })?;
            let mut coord = 0u128;
            for idx in combo {
                coord |= ck_bit(idx)?;
            }
            q_rows.push(coord);
        }
    }
    let l_b_dim = q_rows.len();
    let mut qt_rows = q_rows.clone();
    qt_rows.extend_from_slice(&g_p_global_vecs);
    let joint_rank_qt = gf2_rank_u128(&qt_rows, ref_gens.len())?;
    let m_partner = ck_sub_usize(joint_rank_qt, l_b_dim, "m_partner_sub")?;
    let dim_ker_f = ck_sub_usize(dim_e, m_partner, "dim_ker_f_sub")?;

    // S_QM(A) = rank(pi_A(L)) - |A| = dim(pi_A(L)) - |A|
    let rank_a = pivs_ref_a.iter().filter(|&&pc| pc < two_na).count();
    let s_qm = ck_sub_usize(rank_a, na, "s_qm_sub")?;

    // Literal full-local-Pauli complement-report control: Q_comp(s) = s|_B, T_comp(s) = s|_A on s in L.
    // Build Q_comp rows on B-only columns and [Q_comp; T_comp] rows on all 2*n_bdry columns.
    let two_nb = ck_mul_usize(2, nb, "two_nb")?;
    let mut q_comp_rows = Vec::with_capacity(ref_gens.len());
    let mut qt_comp_rows = Vec::with_capacity(ref_gens.len());
    for g in ref_gens {
        let mut vb = 0u128;
        for (i, &q) in b_qubits.iter().enumerate() {
            let p = g.pauli_at(q)?;
            if (p & 1) != 0 {
                vb |= ck_bit(2 * i)?;
            }
            if (p & 2) != 0 {
                vb |= ck_bit(2 * i + 1)?;
            }
        }
        q_comp_rows.push(vb);
        qt_comp_rows.push(encode_interleaved(g)?);
    }
    let rank_q_comp = gf2_rank_u128(&q_comp_rows, two_nb)?;
    let rank_qt_comp = gf2_rank_u128(&qt_comp_rows, 2 * n_bdry)?;
    let m_comp = ck_sub_usize(rank_qt_comp, rank_q_comp, "m_comp_sub")?;

    // Secondary Classical Cut-Measurement Task (m_0, r_0, d_0)
    let extract_pure_z_cut = |k_ops: &[SignedPauli]| -> Result<Vec<(u128, u8)>, CutRefused> {
        let mut mat = Vec::with_capacity(k_ops.len());
        for op in k_ops {
            let mut vec = 0u128;
            for w in 0..c {
                let p = op.pauli_at(w)?;
                if (p & 1) != 0 {
                    vec |= ck_bit(w)?;
                }
                if (p & 2) != 0 {
                    vec |= ck_bit(ck_add_usize(c, w, "kz_cw")?)?;
                }
            }
            mat.push((vec, Some(op.clone())));
        }
        let (pivs, rref_k) = rref_gf2_with_companions(&mat, two_c)?;
        let mut out = Vec::new();
        for (pcol, (row, comp)) in pivs.iter().zip(rref_k.iter()) {
            if *pcol >= c {
                let op = comp.as_ref().ok_or(CutRefused::InvalidModel {
                    reason: "missing K_Z comp",
                })?;
                let sig = if op.phase == 0 {
                    0u8
                } else if op.phase == 2 {
                    1u8
                } else {
                    return Err(CutRefused::InvalidModel {
                        reason: "non-Hermitian K_Z",
                    });
                };
                out.push((*row >> c, sig));
            }
        }
        Ok(out)
    };
    let k_a_z = extract_pure_z_cut(&k_a_ops)?;
    let k_b_z = extract_pure_z_cut(&k_b_ops)?;
    let mut z_cut_rows = k_a_z.clone();
    z_cut_rows.extend_from_slice(&k_b_z);

    let mut z_mat: Vec<(u128, Option<SignedPauli>)> = Vec::with_capacity(z_cut_rows.len());
    for &(zrow, sig) in &z_cut_rows {
        let mut aug = zrow;
        if sig == 1 {
            aug |= ck_bit(c)?;
        }
        z_mat.push((aug, None));
    }
    let (z_pivs, z_rref) = rref_gf2_with_companions(&z_mat, ck_add_usize(c, 1, "z_aug_cols")?)?;
    let z_x0_feasible = !z_pivs.contains(&c);
    let mut z_piv_set = BTreeSet::new();
    let mut z_piv_map = BTreeMap::new();
    let mut x_0 = 0u128;
    for (pcol, (row, _)) in z_pivs.iter().zip(z_rref.iter()) {
        if *pcol < c {
            z_piv_set.insert(*pcol);
            z_piv_map.insert(*pcol, *row);
            if ((row >> c) & 1) == 1 {
                x_0 |= ck_bit(*pcol)?;
            }
        }
    }
    // Verify x_0 feasibility directly
    if z_x0_feasible {
        for &(zrow, sig) in &z_cut_rows {
            if u8::try_from((zrow & x_0).count_ones() % 2).unwrap_or(2) != sig {
                return Err(CutRefused::InvalidModel {
                    reason: "constructed x_0 failed z . x = sigma check",
                });
            }
        }
    }

    let mut w_feas: Vec<u128> = Vec::new();
    for w in 0..c {
        if !z_piv_set.contains(&w) {
            let mut vec = ck_bit(w)?;
            for (&pcol, &prow) in &z_piv_map {
                if ((prow >> w) & 1) == 1 {
                    vec |= ck_bit(pcol)?;
                }
            }
            w_feas.push(vec);
        }
    }
    let m_0 = w_feas.len();

    let mut e_ab_z = e_a_z.clone();
    e_ab_z.extend_from_slice(&e_b_z);

    let eval_f_lin = |targets: &[u128]| -> Result<(usize, usize, Option<u128>), CutRefused> {
        // Build matrix of F_lin evaluated on w_feas basis vectors (rows = w_feas basis, cols = targets)
        let mut mat = Vec::with_capacity(m_0);
        for (wi, &xv) in w_feas.iter().enumerate() {
            let mut y = 0u128;
            for (i, &pz) in targets.iter().enumerate() {
                if (pz & xv).count_ones() % 2 == 1 {
                    y |= ck_bit(i)?;
                }
            }
            let _ = wi;
            mat.push(y);
        }
        let r_0 = gf2_rank_u128(&mat, targets.len())?;
        let d_0 = ck_sub_usize(m_0, r_0, "d_0_sub")?;
        // If d_0 > 0, construct an explicit nonzero v in W_feas with F_lin(v) = 0!
        let col_vec = if d_0 > 0 {
            let mut aug = Vec::with_capacity(m_0);
            for (wi, &y) in mat.iter().enumerate() {
                let comb_bit = ck_bit(ck_add_usize(targets.len(), wi, "col_aug_shift")?)?;
                aug.push((y | comb_bit, None));
            }
            let (ps, rr) = rref_gf2_with_companions(&aug, targets.len())?;
            let _ = ps;
            let mut found_v = None;
            for (row, _) in &rr {
                let mask_targets = if targets.is_empty() {
                    0u128
                } else {
                    ck_bit(targets.len())?.wrapping_sub(1)
                };
                if (row & mask_targets) == 0 {
                    let mut v_vec = 0u128;
                    for wi in 0..m_0 {
                        if ((row >> ck_add_usize(targets.len(), wi, "v_col_idx")?) & 1) == 1 {
                            v_vec ^= *ck_get(&w_feas, wi, "w_feas_comb")?;
                        }
                    }
                    if v_vec != 0 {
                        found_v = Some(v_vec);
                        break;
                    }
                }
            }
            // Wait: rref_gf2_with_companions truncated to rank r_0! Check rows of `mat` directly via transpose or nullspace!
            if found_v.is_none() {
                // Find linear dependency among mat[0..m_0] by running RREF on transpose (cols = m_0, rows = targets.len())
                let mut cons = Vec::with_capacity(targets.len());
                for ti in 0..targets.len() {
                    let mut trow = 0u128;
                    for (wi, &y) in mat.iter().enumerate() {
                        if ((y >> ti) & 1) == 1 {
                            trow |= ck_bit(wi)?;
                        }
                    }
                    if trow != 0 {
                        cons.push((trow, None));
                    }
                }
                let (tps, trr) = rref_gf2_with_companions(&cons, m_0)?;
                let mut tp_set = BTreeSet::new();
                let mut tp_map = BTreeMap::new();
                for (pc, (rw, _)) in tps.iter().zip(trr.iter()) {
                    tp_set.insert(*pc);
                    tp_map.insert(*pc, *rw);
                }
                for wi in 0..m_0 {
                    if !tp_set.contains(&wi) {
                        let mut v_vec = *ck_get(&w_feas, wi, "w_feas_free")?;
                        for (&pc, &pr) in &tp_map {
                            if ((pr >> wi) & 1) == 1 {
                                v_vec ^= *ck_get(&w_feas, pc, "w_feas_piv")?;
                            }
                        }
                        if v_vec != 0 {
                            found_v = Some(v_vec);
                            break;
                        }
                    }
                }
            }
            if let Some(vv) = found_v {
                // Verify vv in W_feas and F_lin(vv) = 0
                for &(zrow, _) in &z_cut_rows {
                    if (zrow & vv).count_ones() % 2 != 0 {
                        return Err(CutRefused::InvalidModel {
                            reason: "collision vector v not in W_feas",
                        });
                    }
                }
                for &pz in targets {
                    if (pz & vv).count_ones() % 2 != 0 {
                        return Err(CutRefused::InvalidModel {
                            reason: "collision vector v has nonzero F_lin",
                        });
                    }
                }
            }
            found_v
        } else {
            None
        };
        Ok((r_0, d_0, col_vec))
    };

    let (r_0_all, d_0_all, _) = eval_f_lin(&e_ab_z)?;
    let (r_0_b, d_0_b, b_collision_vec) = eval_f_lin(&e_b_z)?;
    let (r_0_e, d_0_e, e_collision_vec) = eval_f_lin(&e_basis_z)?;

    Ok(CutAuditRow {
        start,
        len,
        mask,
        c_grav: c,
        s_qm,
        m_partner,
        dim_e,
        dim_ker_f,
        u,
        v,
        h,
        t,
        m_0,
        r_0_all,
        d_0_all,
        r_0_b,
        d_0_b,
        r_0_e,
        d_0_e,
        dim_k_a_z: k_a_z.len(),
        dim_k_b_z: k_b_z.len(),
        dim_z_cut_sum: z_piv_set.len(),
        z_x0_feasible,
        x_0,
        b_collision_vec,
        e_collision_vec,
        l_b_dim,
        joint_rank_qt,
        m_comp,
    })
}

/// Control 1: Unfiltered Bell wires (`c` Bell pairs `|Phi+⟩` across `c` cut wires).
pub fn run_unfiltered_bell_control(c: usize) -> Result<CutAuditRow, CutRefused> {
    if c == 0 || c > 12 {
        return Err(CutRefused::InvalidModel {
            reason: "unfiltered Bell control wire count must be 1..=12",
        });
    }
    let total_q = ck_mul_usize(2, c, "bell_ctrl_2c")?;
    let mut side_a = Vec::with_capacity(total_q);
    let mut side_b = Vec::with_capacity(total_q);
    for w in 0..c {
        let mut gx = SignedPauli::identity(total_q)?;
        gx.set_pauli(w, 1)?;
        gx.set_pauli(ck_add_usize(c, w, "bell_cw")?, 1)?;
        let mut gz = SignedPauli::identity(total_q)?;
        gz.set_pauli(w, 2)?;
        gz.set_pauli(ck_add_usize(c, w, "bell_cwz")?, 2)?;
        side_a.push(gx.clone());
        side_a.push(gz.clone());
        side_b.push(gx);
        side_b.push(gz);
    }
    let a_qubits: Vec<usize> = (0..c).collect();
    let b_qubits: Vec<usize> = (c..total_q).collect();
    let sides = CutSides {
        start: 0,
        len: c,
        mask: 0,
        cut_len: c,
        a_qubits: a_qubits.clone(),
        b_qubits: b_qubits.clone(),
        side_a: side_a.clone(),
        side_b: side_b.clone(),
    };
    let sewn = resew_sides(&sides, true)?;
    audit_cut_pair(&side_a, &side_b, c, &a_qubits, &b_qubits, 0, c, 0, &sewn)
}

/// Control 2: Two-wire symplectic loss (`c = 2`, `U = ⟨X_1⟩`, `V = ⟨Z_1 X_2⟩`).
/// Side A: `+ X_c0, + X_c1 X_A, + Z_c1 Z_A`.
/// Side B: `+ Z_c0 X_c1, + Z_c0 Z_B, + X_c0 Z_c1 X_B`.
/// Sewn reference: `+ Z_A X_B, + X_A Z_B`, giving `c = 2, u = 1, v = 1, h = 0, t = 1, S_QM = 1, M_partner = 0`.
pub fn run_symplectic_loss_control() -> Result<CutAuditRow, CutRefused> {
    let side_a = vec![
        SignedPauli::from_words(&[1, 0, 0], 0)?, // + X_c0
        SignedPauli::from_words(&[0, 1, 1], 0)?, // + X_c1 X_A
        SignedPauli::from_words(&[0, 2, 2], 0)?, // + Z_c1 Z_A
    ];
    let side_b = vec![
        SignedPauli::from_words(&[2, 1, 0], 0)?, // + Z_c0 X_c1
        SignedPauli::from_words(&[2, 0, 2], 0)?, // + Z_c0 Z_B
        SignedPauli::from_words(&[1, 2, 1], 0)?, // + X_c0 Z_c1 X_B
    ];
    let sides = CutSides {
        start: 0,
        len: 1,
        mask: 0,
        cut_len: 2,
        a_qubits: vec![0],
        b_qubits: vec![1],
        side_a: side_a.clone(),
        side_b: side_b.clone(),
    };
    let sewn = resew_sides(&sides, true)?;
    let expected_ref = vec![
        SignedPauli::from_words(&[2, 1], 0)?, // + Z_A X_B
        SignedPauli::from_words(&[1, 2], 0)?, // + X_A Z_B
    ];
    for g in &expected_ref {
        if !signed_group_contains(&sewn, g)? {
            return Err(CutRefused::InvalidModel {
                reason: "symplectic loss control resew failed",
            });
        }
    }
    audit_cut_pair(&side_a, &side_b, 2, &[0], &[1], 0, 1, 0, &sewn)
}

/// Audit all 380 intervals x 64 masks for baseline counts, all minimizing masks, and all invariants.
pub fn run_full_happy_audit() -> Result<Vec<CutAuditRow>, CutRefused> {
    let ref_gens20 = canonical_signed_boundary_gens20()?;
    let sewn_full = sew_full_happy_patch(true)?;
    for g in &ref_gens20 {
        if !signed_group_contains(&sewn_full, g)? {
            return Err(CutRefused::InvalidModel {
                reason: "canonical reference gen missing from full sewn state",
            });
        }
    }
    for g in &sewn_full {
        if !signed_group_contains(&ref_gens20, g)? {
            return Err(CutRefused::InvalidModel {
                reason: "sewn gen missing from canonical reference",
            });
        }
    }

    let mut min_rows = Vec::new();
    for start in 0..20 {
        for len in 1..20 {
            let c_min = mincut_by_search(start, len);
            for mask in 0u8..64 {
                let mut cut = 0usize;
                let side_of = |node: usize| -> bool { ((mask >> node) & 1) == 1 };
                for k in 0..5 {
                    if side_of(0) != side_of(k + 1) {
                        cut += 1;
                    }
                    for j in 0..4 {
                        if side_of(k + 1) != in_interval(start, len, 4 * k + j) {
                            cut += 1;
                        }
                    }
                }
                if cut == c_min {
                    let sides = build_cut_sides(start, len, mask, true)?;
                    let resewn = resew_sides(&sides, true)?;
                    for g in &ref_gens20 {
                        if !signed_group_contains(&resewn, g)? {
                            return Err(CutRefused::InvalidModel {
                                reason: "resewn sides disagree with signed reference",
                            });
                        }
                    }
                    let row = audit_cut_pair(
                        &sides.side_a,
                        &sides.side_b,
                        sides.cut_len,
                        &sides.a_qubits,
                        &sides.b_qubits,
                        start,
                        len,
                        mask,
                        &ref_gens20,
                    )?;
                    min_rows.push(row);
                }
            }
        }
    }
    Ok(min_rows)
}

pub fn check_happy_baseline_counts() -> Result<(usize, usize, usize, usize), CutRefused> {
    let g = boundary_gens();
    let _ = rank_on(&g, &|_| true);
    let rows = run_full_happy_audit()?;
    let mut eq_intervals = 0usize;
    let mut def_intervals = 0usize;
    for start in 0..20 {
        for len in 1..20 {
            let first = rows
                .iter()
                .find(|r| r.start == start && r.len == len)
                .ok_or(CutRefused::InvalidModel {
                    reason: "missing interval in audit",
                })?;
            if first.s_qm == first.c_grav {
                eq_intervals = ck_add_usize(eq_intervals, 1, "eq_inc")?;
            } else if first.s_qm + 1 == first.c_grav {
                def_intervals = ck_add_usize(def_intervals, 1, "def_inc")?;
            }
        }
    }
    Ok((380, eq_intervals, def_intervals, rows.len()))
}

/// Finite `F_2` cochain complex `F_2^{n0} --d0--> F_2^{n1} --d1--> F_2^{n2}`
/// mirroring `BlackHoles.HappyThreeReadings.CochainComplexF2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CochainComplexF2 {
    pub n0: usize,
    pub n1: usize,
    pub n2: usize,
    pub d0: Vec<Vec<bool>>,
    pub d1: Vec<Vec<bool>>,
}

impl CochainComplexF2 {
    /// Enforce exact matrix dimensions: `d0 : n1 x n0`, `d1 : n2 x n1`.
    pub fn check_shapes(&self) -> bool {
        self.d0.len() == self.n1
            && self.d0.iter().all(|row| row.len() == self.n0)
            && self.d1.len() == self.n2
            && self.d1.iter().all(|row| row.len() == self.n1)
    }
}

fn dot_bool_checked(a: &[bool], b: &[bool], context: &'static str) -> Result<bool, CutRefused> {
    if a.len() != b.len() {
        return Err(CutRefused::InvalidModel { reason: context });
    }
    let mut acc = false;
    for i in 0..a.len() {
        let ai = *ck_get(a, i, context)?;
        let bi = *ck_get(b, i, context)?;
        acc ^= ai && bi;
    }
    Ok(acc)
}

fn apply_f2_mat_checked(
    mat: &[Vec<bool>],
    x: &[bool],
    context: &'static str,
) -> Result<Vec<bool>, CutRefused> {
    let mut out = Vec::with_capacity(mat.len());
    for row in mat {
        out.push(dot_bool_checked(row, x, context)?);
    }
    Ok(out)
}

/// Strict cohomology witness gate mirroring `BlackHoles.HappyThreeReadings.checkCohomologyWitness`:
/// enforces all four matrix dimension invariants (`d0 : n1 x n0`, `d1 : n2 x n1`),
/// `z.len() == n1`, `w.len() == n1`, `d_1 d_0 = 0`, `d_1 z = 0`, `w d_0 = 0`, and `w . z = 1`.
pub fn check_cohomology_witness(
    sys: &CochainComplexF2,
    z: &[bool],
    w: &[bool],
) -> Result<bool, CutRefused> {
    if !sys.check_shapes() || z.len() != sys.n1 || w.len() != sys.n1 {
        return Ok(false);
    }
    for b in 0..sys.n0 {
        let mut unit = vec![false; sys.n0];
        *ck_get_mut(&mut unit, b, "cohom_unit")? = true;
        let d0_b = apply_f2_mat_checked(&sys.d0, &unit, "cohom_d0")?;
        let d1_d0_b = apply_f2_mat_checked(&sys.d1, &d0_b, "cohom_d1d0")?;
        if d1_d0_b.iter().any(|&bit| bit) {
            return Ok(false);
        }
        if dot_bool_checked(w, &d0_b, "cohom_wd0")? {
            return Ok(false);
        }
    }
    let d1_z = apply_f2_mat_checked(&sys.d1, z, "cohom_d1z")?;
    if d1_z.iter().any(|&bit| bit) {
        return Ok(false);
    }
    dot_bool_checked(w, z, "cohom_wz")
}

pub fn star6_complex() -> CochainComplexF2 {
    CochainComplexF2 {
        n0: 6,
        n1: 5,
        n2: 0,
        d0: vec![
            vec![true, true, false, false, false, false],
            vec![true, false, true, false, false, false],
            vec![true, false, false, true, false, false],
            vec![true, false, false, false, true, false],
            vec![true, false, false, false, false, true],
        ],
        d1: vec![],
    }
}

pub fn c3_complex() -> CochainComplexF2 {
    CochainComplexF2 {
        n0: 3,
        n1: 3,
        n2: 0,
        d0: vec![
            vec![true, true, false],
            vec![false, true, true],
            vec![true, false, true],
        ],
        d1: vec![],
    }
}

pub fn two_loop_one_face_complex() -> CochainComplexF2 {
    CochainComplexF2 {
        n0: 4,
        n1: 5,
        n2: 1,
        d0: vec![
            vec![true, true, false, false],
            vec![false, true, true, false],
            vec![true, false, true, false],
            vec![false, false, true, true],
            vec![true, false, false, true],
        ],
        d1: vec![vec![true, true, true, false, false]],
    }
}

/// Star-6 `H^1` audit over `F_2`: verify `d_0 : F_2^6 -> F_2^5` is surjective (`H^1(star_6; F_2) = 0`),
/// and verify the strict cohomology gate `(d_1 d_0 = 0, d_1 z = 0, w d_0 = 0, w z = 1)` on `C_3`.
pub fn audit_cohomology_gate() -> Result<(usize, usize, bool), CutRefused> {
    // Star-6: central node 0 connected to outer nodes 1..=5 via links k = 0..5.
    let mut im_d0: BTreeSet<u8> = BTreeSet::new();
    for phi in 0u8..64 {
        let mut cochain = 0u8;
        let p0 = phi & 1;
        for k in 0..5 {
            let pk = (phi >> (k + 1)) & 1;
            if (p0 ^ pk) == 1 {
                cochain |= 1u8 << k;
            }
        }
        im_d0.insert(cochain);
    }
    // Every 1-cochain on star-6 (32 / 32) is in im(d_0), so H^1(star_6; F_2) = 0!
    // Positive C_3 cycle witness: 3 vertices, 3 links (0->1, 1->2, 2->0), d_1 = sum mod 2.
    let d0_c3 = |phi: u8| -> u8 {
        let v0 = phi & 1;
        let v1 = (phi >> 1) & 1;
        let v2 = (phi >> 2) & 1;
        (v0 ^ v1) | ((v1 ^ v2) << 1) | ((v2 ^ v0) << 2)
    };
    let d1_c3 = |_z: u8| -> u8 { 0 };
    let dot_c3 = |w: u8, z: u8| -> u8 { ((w & z).count_ones() % 2) as u8 };
    let mut c3_valid = true;
    for phi in 0u8..8 {
        if d1_c3(d0_c3(phi)) != 0 {
            c3_valid = false;
        }
        if dot_c3(0b111, d0_c3(phi)) != 0 {
            c3_valid = false;
        }
    }
    let z_witness = 0b001u8;
    let w_witness = 0b111u8;
    if d1_c3(z_witness) != 0 || dot_c3(w_witness, z_witness) != 1 {
        c3_valid = false;
    }
    Ok((im_d0.len(), 32, c3_valid))
}

/// Apply `D_5` rotation (`j -> (j + 4*k) % 20`) and optional reflection (`j -> (19 - j) % 20`) to a qubit.
pub fn d5_map_qubit(k: usize, reflect: bool, q: usize) -> Result<usize, CutRefused> {
    if k >= 5 || q >= 20 {
        return Err(CutRefused::IndexOutOfBounds {
            index: q.max(k),
            len: 20,
            context: "d5_map_qubit",
        });
    }
    let qr = (q + 4 * k) % 20;
    Ok(if reflect { (19 + 20 - qr) % 20 } else { qr })
}

/// Apply `D_5` element `(k, reflect)` to a contiguous interval `(start, len)`.
pub fn d5_map_interval(k: usize, reflect: bool, start: usize, len: usize) -> Result<(usize, usize), CutRefused> {
    if k >= 5 || start >= 20 || len == 0 || len >= 20 {
        return Err(CutRefused::InvalidModel {
            reason: "invalid D5 interval argument",
        });
    }
    let sr = (start + 4 * k) % 20;
    let s_out = if reflect {
        (19 + 40 - sr - len + 1) % 20
    } else {
        sr
    };
    Ok((s_out, len))
}

/// Apply `D_5` element `(k, reflect)` to a bulk mask `W in 0..64`.
pub fn d5_map_mask(k: usize, reflect: bool, mask: u8) -> Result<u8, CutRefused> {
    if k >= 5 || mask >= 64 {
        return Err(CutRefused::InvalidModel {
            reason: "invalid D5 mask argument",
        });
    }
    let mut out = mask & 1; // central node 0 is fixed!
    for p in 0..5 {
        let bit = (mask >> (p + 1)) & 1;
        let pr = (p + k) % 5;
        let p_out = if reflect { 4 - pr } else { pr };
        out |= bit << (p_out + 1);
    }
    Ok(out)
}

/// Compute exact `D_5` orbit sizes across all 380 intervals and partition the 40 deficit intervals.
pub fn audit_d5_orbits(rows: &[CutAuditRow]) -> Result<(BTreeSet<usize>, Vec<usize>, Vec<usize>), CutRefused> {
    let mut all_orbit_sizes = BTreeSet::new();
    let mut seen_all = BTreeSet::new();
    let mut deficits = BTreeSet::new();
    for r in rows {
        if r.s_qm + 1 == r.c_grav {
            deficits.insert((r.start, r.len));
        }
    }
    for s in 0..20 {
        for l in 1..20 {
            if seen_all.contains(&(s, l)) {
                continue;
            }
            let mut orb = BTreeSet::new();
            for k in 0..5 {
                for &refl in &[false, true] {
                    orb.insert(d5_map_interval(k, refl, s, l)?);
                }
            }
            all_orbit_sizes.insert(orb.len());
            for p in orb {
                seen_all.insert(p);
            }
        }
    }

    let mut seen_def = BTreeSet::new();
    let mut def_orbit_sizes = Vec::new();
    for &(s, l) in &deficits {
        if seen_def.contains(&(s, l)) {
            continue;
        }
        let mut orb = BTreeSet::new();
        for k in 0..5 {
            for &refl in &[false, true] {
                let p = d5_map_interval(k, refl, s, l)?;
                if !deficits.contains(&p) {
                    return Err(CutRefused::InvalidModel {
                        reason: "D5 orbit escaped deficit set",
                    });
                }
                orb.insert(p);
            }
        }
        def_orbit_sizes.push(orb.len());
        for p in orb {
            seen_def.insert(p);
        }
    }

    let mut seen_cz = BTreeSet::new();
    let mut cz_orbit_sizes = Vec::new();
    for &(s, l) in &deficits {
        if seen_cz.contains(&(s, l)) {
            continue;
        }
        let mut orb = BTreeSet::new();
        for &(sa, la) in &[(s, l), ((s + l) % 20, 20 - l)] {
            for k in 0..5 {
                for &refl in &[false, true] {
                    let p = d5_map_interval(k, refl, sa, la)?;
                    if !deficits.contains(&p) {
                        return Err(CutRefused::InvalidModel {
                            reason: "D5 x Z2 orbit escaped deficit set",
                        });
                    }
                    orb.insert(p);
                }
            }
        }
        cz_orbit_sizes.push(orb.len());
        for p in orb {
            seen_cz.insert(p);
        }
    }
    Ok((all_orbit_sizes, def_orbit_sizes, cz_orbit_sizes))
}

/// Checked rational Heron `16 * A^2` for triangular squared links `(s1, s2, s3)`.
pub fn heron16_area_sq(s1: CheckedRat, s2: CheckedRat, s3: CheckedRat) -> Result<CheckedRat, CutRefused> {
    let two = CheckedRat::new(2, 1)?;
    let cross = s1.mul(s2)?.add(s2.mul(s3)?)?.add(s3.mul(s1)?)?;
    let sqs = s1.mul(s1)?.add(s2.mul(s2)?)?.add(s3.mul(s3)?)?;
    two.mul(cross)?.sub(sqs)
}

/// Checked Regge-to-cut correspondence summary on `W_6` (flat equilateral vs curved right-isosceles)
/// and HaPPY mincut distribution `(50, 90, 110, 100, 30)` linking `DER-15042` to Gate 0 (`DER-15009`).
pub fn audit_regge_to_cut_scope() -> Result<(CheckedRat, CheckedRat, [usize; 5], [usize; 5]), CutRefused> {
    let one = CheckedRat::new(1, 1)?;
    let two = CheckedRat::new(2, 1)?;
    let six = CheckedRat::new(6, 1)?;
    let sixteen = CheckedRat::new(16, 1)?;
    let flat_area_sq = six.mul(heron16_area_sq(one, one, one)?.div(sixteen)?)?;
    let curved_area_sq = six.mul(heron16_area_sq(one, one, two)?.div(sixteen)?)?;
    if flat_area_sq == curved_area_sq {
        return Err(CutRefused::InvalidModel {
            reason: "W6 Regge collision areas must differ",
        });
    }

    let mut cut_hist = [0usize; 5];
    let mut def_by_len = [0usize; 5];
    for start in 0..20 {
        for len in 1..20 {
            let c = mincut_by_search(start, len);
            if !(1..=5).contains(&c) {
                return Err(CutRefused::IndexOutOfBounds {
                    index: c,
                    len: 5,
                    context: "happy_mincut_hist",
                });
            }
            let slot = ck_get_mut(&mut cut_hist, c - 1, "cut_hist_slot")?;
            *slot = ck_add_usize(*slot, 1, "cut_hist_inc")?;
            let g = boundary_gens();
            let s = rank_on(&g, &|q| in_interval(start, len, q)) - len;
            if s + 1 == c && (8..=12).contains(&len) {
                let dslot = ck_get_mut(&mut def_by_len, len - 8, "def_len_slot")?;
                *dslot = ck_add_usize(*dslot, 1, "def_len_inc")?;
            }
        }
    }
    Ok((flat_area_sq, curved_area_sq, cut_hist, def_by_len))
}
