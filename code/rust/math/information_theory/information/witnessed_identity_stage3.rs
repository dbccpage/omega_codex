//! DER-14300, DER-14301, and DER-14302. Stage 3 finite checks for the witnessed
//! presentation 1-groupoid and 2-path interchange (`OWE-30`), heterogeneous
//! carrier-crossing readout transport and `DER-13002` orbit-report descent
//! (`OWE-29`), and finite presentation h-level / automorphism-group censuses
//! pricing `OWE-350` across `DiffObs` (`DER-700`/`DER-701`) and unary
//! `OmegaCodex.Presentation` (`DER-600`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.WitnessedIdentityGroupoid`
//!   (`fm/lean/Math/WitnessedDifference/WitnessedIdentityGroupoid.lean`)
//! - `WitnessedDifference.ReadoutPathDescent`
//!   (`fm/lean/Math/WitnessedDifference/ReadoutPathDescent.lean`)
//! - `WitnessedDifference.WitnessedUnivalencePrice`
//!   (`fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean`)
//!
//! Legacy source: none. Integers only where finite carrier sizes, indices, or
//! census counts are checked, zero floats, 100% checked arithmetic and `try_from`
//! conversions returning [`Refused`].

use std::collections::{BTreeMap, BTreeSet};

use crate::spine::identity::FinPres;
use crate::spine::information::report_descent::descent_check;

/// Typed refusal returned whenever an integer operation overflows, a conversion
/// leaves its target width, a bounded census parameter exceeds its declared cap,
/// or a finite presentation / path input violates representation invariants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow { op: &'static str },
    DomainBound { param: &'static str, given: usize, max: usize },
    InvalidModel { reason: &'static str },
}

/// Checked `usize` addition with explicit refusal tag.
pub fn ck_add(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` subtraction with explicit refusal tag.
pub fn ck_sub(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` multiplication with explicit refusal tag.
pub fn ck_mul(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` division with explicit refusal tag.
pub fn ck_div(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` remainder with explicit refusal tag.
pub fn ck_rem(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` exponentiation with explicit refusal tag.
pub fn ck_pow(base: usize, exp: u32, op: &'static str) -> Result<usize, Refused> {
    base.checked_pow(exp).ok_or(Refused::Overflow { op })
}

/// Checked `usize -> u32` conversion with explicit refusal tag.
pub fn ck_u32(val: usize, op: &'static str) -> Result<u32, Refused> {
    u32::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u32 -> usize` conversion with explicit refusal tag.
pub fn ck_usize_from_u32(val: u32, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> i64` conversion with explicit refusal tag.
pub fn ck_i64_from_usize(val: usize, op: &'static str) -> Result<i64, Refused> {
    i64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u32` left shift with explicit refusal tag (rejecting both shift-width
/// overflow and nonzero high-bit truncation).
pub fn ck_shl_u32(val: u32, shift: u32, op: &'static str) -> Result<u32, Refused> {
    if shift >= u32::BITS || (val != 0 && shift > val.leading_zeros()) {
        return Err(Refused::Overflow { op });
    }
    val.checked_shl(shift).ok_or(Refused::Overflow { op })
}

/// Checked `u32` right shift with explicit refusal tag.
pub fn ck_shr_u32(val: u32, shift: u32, op: &'static str) -> Result<u32, Refused> {
    val.checked_shr(shift).ok_or(Refused::Overflow { op })
}

/// Checked factorial `n!` on bounded finite carrier sizes.
pub fn ck_factorial(n: usize) -> Result<usize, Refused> {
    let mut acc: usize = 1;
    let mut k: usize = 1;
    while k <= n {
        acc = ck_mul(acc, k, "ck_factorial mul")?;
        k = ck_add(k, 1, "ck_factorial step")?;
    }
    Ok(acc)
}

fn slice_ref<'a, T>(xs: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    xs.get(idx).ok_or(Refused::InvalidModel { reason })
}

fn slice_copy<T: Copy>(xs: &[T], idx: usize, reason: &'static str) -> Result<T, Refused> {
    xs.get(idx).copied().ok_or(Refused::InvalidModel { reason })
}

fn slice_mut<'a, T>(
    xs: &'a mut [T],
    idx: usize,
    reason: &'static str,
) -> Result<&'a mut T, Refused> {
    xs.get_mut(idx).ok_or(Refused::InvalidModel { reason })
}

fn set_slot<T>(xs: &mut [T], idx: usize, val: T, reason: &'static str) -> Result<(), Refused> {
    let slot = slice_mut(xs, idx, reason)?;
    *slot = val;
    Ok(())
}

/// Identity map `[0, 1, ..., k - 1]` on `0..k` (`k <= 16`).
pub fn identity_perm(k: usize) -> Result<Vec<usize>, Refused> {
    if k > 16 {
        return Err(Refused::DomainBound { param: "perm_size", given: k, max: 16 });
    }
    let mut out = Vec::with_capacity(k);
    for i in 0..k {
        out.push(i);
    }
    Ok(out)
}

/// Verify that `f` is a bijection on `0..k`.
pub fn is_checked_permutation(f: &[usize], k: usize) -> Result<bool, Refused> {
    if k > 32 {
        return Err(Refused::DomainBound { param: "perm_size", given: k, max: 32 });
    }
    if f.len() != k {
        return Ok(false);
    }
    let mut seen = vec![false; k];
    for &j in f {
        if j >= k {
            return Ok(false);
        }
        if slice_copy(&seen, j, "is_checked_permutation seen")? {
            return Ok(false);
        }
        set_slot(&mut seen, j, true, "is_checked_permutation mark")?;
    }
    Ok(true)
}

/// Checked inverse of a permutation `f` on `0..f.len()`.
pub fn invert_perm(f: &[usize]) -> Result<Vec<usize>, Refused> {
    let k = f.len();
    if !is_checked_permutation(f, k)? {
        return Err(Refused::InvalidModel { reason: "invert_perm requires a permutation" });
    }
    let mut out = vec![0usize; k];
    for (i, &j) in f.iter().enumerate() {
        set_slot(&mut out, j, i, "invert_perm write")?;
    }
    Ok(out)
}

/// Checked composition `x -> g[f[x]]` (first `f`, then `g`) on `0..f.len()`.
pub fn compose_perm(f: &[usize], g: &[usize]) -> Result<Vec<usize>, Refused> {
    let k = f.len();
    if g.len() != k {
        return Err(Refused::InvalidModel { reason: "compose_perm domain mismatch" });
    }
    if !is_checked_permutation(f, k)? || !is_checked_permutation(g, k)? {
        return Err(Refused::InvalidModel { reason: "compose_perm requires permutations" });
    }
    let mut out = Vec::with_capacity(k);
    for &i in f {
        let gi = slice_copy(g, i, "compose_perm lookup")?;
        out.push(gi);
    }
    Ok(out)
}

/// All permutations of `0..k` in lexicographic order (`k <= 6`).
pub fn checked_permutations(k: usize) -> Result<Vec<Vec<usize>>, Refused> {
    if k > 6 {
        return Err(Refused::DomainBound { param: "perm_k", given: k, max: 6 });
    }
    let total = ck_factorial(k)?;
    let mut out = Vec::with_capacity(total);
    let mut prefix = Vec::with_capacity(k);
    let mut used = vec![false; k];

    fn rec(
        k: usize,
        prefix: &mut Vec<usize>,
        used: &mut [bool],
        out: &mut Vec<Vec<usize>>,
    ) -> Result<(), Refused> {
        if prefix.len() == k {
            out.push(prefix.clone());
            return Ok(());
        }
        for i in 0..k {
            if !slice_copy(used, i, "checked_permutations used")? {
                set_slot(used, i, true, "checked_permutations mark")?;
                prefix.push(i);
                rec(k, prefix, used, out)?;
                prefix.pop();
                set_slot(used, i, false, "checked_permutations unmark")?;
            }
        }
        Ok(())
    }

    rec(k, &mut prefix, &mut used, &mut out)?;
    if out.len() != total {
        return Err(Refused::InvalidModel { reason: "checked_permutations count mismatch" });
    }
    Ok(out)
}

// ============================================================================
// 1. Finite Presentation Censuses & h-Level Histograms (`DER-14302`)
// ============================================================================

/// The 8 reviewed `(n, m) -> (presentations, rigid, classes, max_aut)` rows of
/// `crate::spine::identity` (`DER-700`/`DER-701`).
pub const REVIEWED_DIFF_OBS_BOUNDS: [((usize, usize), (usize, usize, usize, usize)); 8] = [
    ((1, 1), (1, 1, 1, 1)),
    ((1, 2), (4, 4, 2, 1)),
    ((1, 3), (12, 6, 3, 2)),
    ((2, 1), (1, 0, 1, 2)),
    ((2, 2), (20, 8, 8, 2)),
    ((2, 3), (156, 72, 21, 4)),
    ((3, 1), (1, 0, 1, 6)),
    ((3, 2), (522, 420, 55, 6)),
];

/// Filter on the readout zero-mask `Zero subseteq 0..m` during `DiffObs` enumeration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroMaskFilter {
    /// All zero masks `0 .. 2^m` (masks with `popcount == 0` yield zero lawful tables for `n >= 1`).
    AllMasks,
    /// Proper non-empty zero subsets `1 <= zero_popcount < m` (`Zero` neither empty nor all of `0..m`).
    ProperZeroOnly,
}

/// Finite `DiffObs` presentation on carrier `0..n` and readout alphabet `0..m`
/// using 100% checked arithmetic and bounds checks.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Stage3DiffObs {
    pub n: usize,
    pub m: usize,
    pub delta: Vec<usize>,
    pub zero: u32,
}

impl Stage3DiffObs {
    /// Construct and validate a finite `DiffObs` representation (checks well-formedness,
    /// not equivalence laws; call [`Stage3DiffObs::is_lawful`] for `DiffObs` laws).
    pub fn new_checked(
        n: usize,
        m: usize,
        delta: Vec<usize>,
        zero: u32,
    ) -> Result<Stage3DiffObs, Refused> {
        let p = Stage3DiffObs { n, m, delta, zero };
        if !p.is_well_formed()? {
            return Err(Refused::InvalidModel {
                reason: "Stage3DiffObs failed well-formedness invariants",
            });
        }
        Ok(p)
    }

    /// Representation invariants: `1 <= n <= 6`, `1 <= m <= 31`, `delta.len() == n * n`,
    /// every cell `< m`, and no `zero` bit set at or above `m`.
    pub fn is_well_formed(&self) -> Result<bool, Refused> {
        if self.n == 0 || self.n > 6 || self.m == 0 || self.m > 31 {
            return Ok(false);
        }
        let expected_cells = ck_mul(self.n, self.n, "Stage3DiffObs cells")?;
        if self.delta.len() != expected_cells {
            return Ok(false);
        }
        if self.delta.iter().any(|&v| v >= self.m) {
            return Ok(false);
        }
        let m_u32 = ck_u32(self.m, "Stage3DiffObs m u32")?;
        let upper = ck_shr_u32(self.zero, m_u32, "Stage3DiffObs zero upper")?;
        Ok(upper == 0)
    }

    /// Read `delta[t, k]` with checked row-major offset.
    pub fn cell(&self, t: usize, k: usize) -> Result<usize, Refused> {
        if t >= self.n || k >= self.n {
            return Err(Refused::InvalidModel { reason: "Stage3DiffObs cell index out of range" });
        }
        let row_off = ck_mul(t, self.n, "Stage3DiffObs row_off")?;
        let idx = ck_add(row_off, k, "Stage3DiffObs cell idx")?;
        slice_copy(&self.delta, idx, "Stage3DiffObs delta lookup")
    }

    /// Test whether readout `w` lies in `Zero`.
    pub fn is_zero(&self, w: usize) -> Result<bool, Refused> {
        if w >= self.m {
            return Err(Refused::InvalidModel {
                reason: "Stage3DiffObs readout symbol out of range",
            });
        }
        let shift = ck_u32(w, "Stage3DiffObs is_zero shift")?;
        let shifted = ck_shr_u32(self.zero, shift, "Stage3DiffObs is_zero shr")?;
        Ok((shifted & 1) == 1)
    }

    /// Number of readout symbols in `Zero`.
    pub fn zero_popcount(&self) -> Result<usize, Refused> {
        ck_usize_from_u32(self.zero.count_ones(), "Stage3DiffObs zero_popcount")
    }

    /// Check reflexivity, symmetry, and transitivity of `ZeroRel(t, k)`.
    pub fn is_lawful(&self) -> Result<bool, Refused> {
        if !self.is_well_formed()? {
            return Ok(false);
        }
        for t in 0..self.n {
            let d_tt = self.cell(t, t)?;
            if !self.is_zero(d_tt)? {
                return Ok(false);
            }
            for k in 0..self.n {
                let z_tk = self.is_zero(self.cell(t, k)?)?;
                let z_kt = self.is_zero(self.cell(k, t)?)?;
                if z_tk != z_kt {
                    return Ok(false);
                }
                if z_tk {
                    for u in 0..self.n {
                        let z_ku = self.is_zero(self.cell(k, u)?)?;
                        let z_tu = self.is_zero(self.cell(t, u)?)?;
                        if z_ku && !z_tu {
                            return Ok(false);
                        }
                    }
                }
            }
        }
        Ok(true)
    }

    /// Transport `self` along carrier permutation `car` and readout permutation `res`.
    pub fn image_checked(&self, car: &[usize], res: &[usize]) -> Result<Stage3DiffObs, Refused> {
        if !self.is_well_formed()? {
            return Err(Refused::InvalidModel { reason: "image_checked on malformed DiffObs" });
        }
        if !is_checked_permutation(car, self.n)? || !is_checked_permutation(res, self.m)? {
            return Err(Refused::InvalidModel {
                reason: "image_checked requires carrier and readout permutations",
            });
        }
        let cells = ck_mul(self.n, self.n, "image_checked cells")?;
        let mut delta = vec![0usize; cells];
        for t in 0..self.n {
            let ct = slice_copy(car, t, "image_checked car[t]")?;
            let row_off = ck_mul(ct, self.n, "image_checked row_off")?;
            for k in 0..self.n {
                let ck = slice_copy(car, k, "image_checked car[k]")?;
                let dst = ck_add(row_off, ck, "image_checked dst")?;
                let old_sym = self.cell(t, k)?;
                let new_sym = slice_copy(res, old_sym, "image_checked res[sym]")?;
                set_slot(&mut delta, dst, new_sym, "image_checked write delta")?;
            }
        }
        let mut zero = 0u32;
        for w in 0..self.m {
            if self.is_zero(w)? {
                let rw = slice_copy(res, w, "image_checked res[w]")?;
                let rw_u32 = ck_u32(rw, "image_checked rw u32")?;
                let bit = ck_shl_u32(1, rw_u32, "image_checked bit")?;
                zero |= bit;
            }
        }
        Ok(Stage3DiffObs { n: self.n, m: self.m, delta, zero })
    }

    /// All automorphisms `(car, res)` of `self`.
    pub fn automorphisms_checked(&self) -> Result<Vec<(Vec<usize>, Vec<usize>)>, Refused> {
        if !self.is_well_formed()? {
            return Err(Refused::InvalidModel {
                reason: "automorphisms_checked on malformed DiffObs",
            });
        }
        let cars = checked_permutations(self.n)?;
        let ress = checked_permutations(self.m)?;
        let mut out = Vec::new();
        for car in &cars {
            for res in &ress {
                let img = self.image_checked(car, res)?;
                if img == *self {
                    out.push((car.clone(), res.clone()));
                }
            }
        }
        Ok(out)
    }

    /// Convert to [`FinPres`] in `crate::spine::identity` for direct parity checks.
    pub fn to_spine_fin_pres(&self) -> FinPres {
        FinPres {
            n: self.n,
            m: self.m,
            delta: self.delta.clone(),
            zero: self.zero,
        }
    }
}

/// The `xor` observer on `{0, 1}` (`DER-701` `xorObs`): `delta = xor`, `zero = {0}`.
pub fn stage3_xor_obs() -> Stage3DiffObs {
    Stage3DiffObs {
        n: 2,
        m: 2,
        delta: vec![0, 1, 1, 0],
        zero: 0b01,
    }
}

/// The `offImageObs` fixture (`DER-700`): `n = 1`, `m = 4` (`Bool x Bool` coded `2a + b`),
/// `delta = [0]`, `zero = {0, 1}` (first bit `0`).
pub fn stage3_off_image_obs() -> Stage3DiffObs {
    Stage3DiffObs {
        n: 1,
        m: 4,
        delta: vec![0],
        zero: 0b0011,
    }
}

/// Rigid asymmetric `DiffObs` fixture on `n = 2, m = 2` matching Lean `asymTwoObs`:
/// `delta = [[0, 0], [0, 1]]` (`x && y`), `zero = 0b11` (`Zero` holds on `{0, 1}`).
/// Only `(1, 1)` carries readout `1`, fixing carrier `1` and readout `1`, so `|Aut(P)| == 1`.
pub fn stage3_rigid_asym_obs() -> Stage3DiffObs {
    Stage3DiffObs {
        n: 2,
        m: 2,
        delta: vec![0, 0, 0, 1],
        zero: 0b11,
    }
}

/// Proper-zero rigid `DiffObs` fixture on `n = 2, m = 3`:
/// `delta = [[0, 0], [0, 1]]`, `zero = 0b011` (`Zero = {0, 1}`, `R \ Zero = {2}`).
/// Readout symbol multiplicities `(3, 1, 0)` force `res = id`, and unique `(1, 1) -> 1`
/// forces `car = id`, yielding `|Aut(P)| == 1` with `1 <= zero_popcount < 3`.
pub fn stage3_proper_zero_rigid_obs() -> Stage3DiffObs {
    Stage3DiffObs {
        n: 2,
        m: 3,
        delta: vec![0, 0, 0, 1],
        zero: 0b011,
    }
}

/// Enumerate all set partitions (equivalence relations) of `0..n` as restricted
/// growth strings `rgs` (`rgs[0] == 0`, `rgs[i] <= 1 + max_{j < i} rgs[j]`).
pub fn enumerate_set_partitions(n: usize) -> Result<Vec<Vec<usize>>, Refused> {
    if n == 0 || n > 6 {
        return Err(Refused::DomainBound { param: "partition_n", given: n, max: 6 });
    }
    let mut acc: Vec<(Vec<usize>, usize)> = vec![(vec![0], 0)];
    for _pos in 1..n {
        let mut next_acc = Vec::new();
        for (prefix, max_lbl) in &acc {
            let limit = ck_add(*max_lbl, 1, "enumerate_set_partitions limit")?;
            for lbl in 0..=limit {
                let cap = ck_add(prefix.len(), 1, "enumerate_set_partitions cap")?;
                let mut ext = Vec::with_capacity(cap);
                ext.extend_from_slice(prefix);
                ext.push(lbl);
                let next_max = if lbl > *max_lbl { lbl } else { *max_lbl };
                next_acc.push((ext, next_max));
            }
        }
        acc = next_acc;
    }
    Ok(acc.into_iter().map(|(rgs, _)| rgs).collect())
}

fn fill_diff_obs_slots(
    n: usize,
    m: usize,
    zero: u32,
    same_cells: &[usize],
    zero_syms: &[usize],
    diff_cells: &[usize],
    nonzero_syms: &[usize],
    same_pos: usize,
    diff_pos: usize,
    buf: &mut [usize],
    out: &mut Vec<Stage3DiffObs>,
) -> Result<(), Refused> {
    if same_pos < same_cells.len() {
        let slot = slice_copy(same_cells, same_pos, "fill_diff_obs_slots same slot")?;
        let next_pos = ck_add(same_pos, 1, "fill_diff_obs_slots same step")?;
        for &sym in zero_syms {
            set_slot(buf, slot, sym, "fill_diff_obs_slots write same")?;
            fill_diff_obs_slots(
                n,
                m,
                zero,
                same_cells,
                zero_syms,
                diff_cells,
                nonzero_syms,
                next_pos,
                diff_pos,
                buf,
                out,
            )?;
        }
        return Ok(());
    }
    if diff_pos < diff_cells.len() {
        let slot = slice_copy(diff_cells, diff_pos, "fill_diff_obs_slots diff slot")?;
        let next_pos = ck_add(diff_pos, 1, "fill_diff_obs_slots diff step")?;
        for &sym in nonzero_syms {
            set_slot(buf, slot, sym, "fill_diff_obs_slots write diff")?;
            fill_diff_obs_slots(
                n,
                m,
                zero,
                same_cells,
                zero_syms,
                diff_cells,
                nonzero_syms,
                same_pos,
                next_pos,
                buf,
                out,
            )?;
        }
        return Ok(());
    }
    out.push(Stage3DiffObs {
        n,
        m,
        delta: buf.to_vec(),
        zero,
    });
    Ok(())
}

/// Fast equivalence-relation-guided enumerator for lawful `DiffObs` presentations on
/// carrier `0..n` and readouts `0..m` under `filter`.
///
/// Every lawful `DiffObs` induces a unique partition of `0..n` via `ZeroRel`, maps
/// intra-block pairs into `Zero`, and maps inter-block pairs into `R \ Zero`.
pub fn enumerate_lawful_diff_obs(
    n: usize,
    m: usize,
    filter: ZeroMaskFilter,
) -> Result<Vec<Stage3DiffObs>, Refused> {
    const MAX_ENUM_PRESENTATIONS: usize = 300_000;
    if n == 0 || n > 4 {
        return Err(Refused::DomainBound { param: "n", given: n, max: 4 });
    }
    if m == 0 || m > 4 {
        return Err(Refused::DomainBound { param: "m", given: m, max: 4 });
    }
    let partitions = enumerate_set_partitions(n)?;
    let cells = ck_mul(n, n, "enumerate_lawful_diff_obs cells")?;
    let m_u32 = ck_u32(m, "enumerate_lawful_diff_obs m u32")?;
    let mask_limit = ck_shl_u32(1, m_u32, "enumerate_lawful_diff_obs mask_limit")?;

    // Precompute (same_cells, diff_cells) for each equivalence partition of `0..n`.
    let mut part_cells: Vec<(Vec<usize>, Vec<usize>)> = Vec::with_capacity(partitions.len());
    for rgs in &partitions {
        let mut same_cells = Vec::new();
        let mut diff_cells = Vec::new();
        for t in 0..n {
            let rt = slice_copy(rgs, t, "enumerate_lawful_diff_obs rt")?;
            let row_off = ck_mul(t, n, "enumerate_lawful_diff_obs row_off")?;
            for k in 0..n {
                let rk = slice_copy(rgs, k, "enumerate_lawful_diff_obs rk")?;
                let idx = ck_add(row_off, k, "enumerate_lawful_diff_obs idx")?;
                if rt == rk {
                    same_cells.push(idx);
                } else {
                    diff_cells.push(idx);
                }
            }
        }
        part_cells.push((same_cells, diff_cells));
    }

    let mut out: Vec<Stage3DiffObs> = Vec::new();
    let mut buf = vec![0usize; cells];

    for zero in 0..mask_limit {
        let pop = ck_usize_from_u32(zero.count_ones(), "enumerate_lawful_diff_obs pop")?;
        if filter == ZeroMaskFilter::ProperZeroOnly && (pop == 0 || pop >= m) {
            continue;
        }
        if pop == 0 {
            // For n >= 1, reflexivity requires Zero(delta(0, 0)), so empty Zero has 0 lawful tables.
            continue;
        }
        let mut zero_syms = Vec::new();
        let mut nonzero_syms = Vec::new();
        for w in 0..m {
            let shift = ck_u32(w, "enumerate_lawful_diff_obs shift")?;
            let bit = ck_shr_u32(zero, shift, "enumerate_lawful_diff_obs shr")?;
            if (bit & 1) == 1 {
                zero_syms.push(w);
            } else {
                nonzero_syms.push(w);
            }
        }

        for (same_cells, diff_cells) in &part_cells {
            if !diff_cells.is_empty() && nonzero_syms.is_empty() {
                continue;
            }
            let same_exp = ck_u32(same_cells.len(), "same_exp")?;
            let diff_exp = ck_u32(diff_cells.len(), "diff_exp")?;
            let same_ways = ck_pow(zero_syms.len(), same_exp, "same_ways")?;
            let diff_ways = ck_pow(nonzero_syms.len(), diff_exp, "diff_ways")?;
            let block_ways = ck_mul(same_ways, diff_ways, "block_ways")?;
            let projected = ck_add(out.len(), block_ways, "projected_total")?;
            if projected > MAX_ENUM_PRESENTATIONS {
                return Err(Refused::DomainBound {
                    param: "diff_obs_presentations",
                    given: projected,
                    max: MAX_ENUM_PRESENTATIONS,
                });
            }
            fill_diff_obs_slots(
                n,
                m,
                zero,
                same_cells,
                &zero_syms,
                diff_cells,
                &nonzero_syms,
                0,
                0,
                &mut buf,
                &mut out,
            )?;
        }
    }

    out.sort();
    Ok(out)
}

/// Brute-force reference enumerator scanning all `m^(n*n) * 2^m` candidate tables
/// on small bounds (`m^(n*n) <= 20,000`) to cross-check [`enumerate_lawful_diff_obs`].
pub fn enumerate_lawful_diff_obs_bruteforce(
    n: usize,
    m: usize,
    filter: ZeroMaskFilter,
) -> Result<Vec<Stage3DiffObs>, Refused> {
    if n == 0 || n > 3 || m == 0 || m > 3 {
        return Err(Refused::DomainBound { param: "bruteforce_nm", given: ck_max(n, m), max: 3 });
    }
    let cells = ck_mul(n, n, "bruteforce cells")?;
    let cells_u32 = ck_u32(cells, "bruteforce cells u32")?;
    let total_tables = ck_pow(m, cells_u32, "bruteforce total_tables")?;
    if total_tables > 20_000 {
        return Err(Refused::DomainBound {
            param: "bruteforce_tables",
            given: total_tables,
            max: 20_000,
        });
    }
    let m_u32 = ck_u32(m, "bruteforce m u32")?;
    let mask_limit = ck_shl_u32(1, m_u32, "bruteforce mask_limit")?;
    let mut out = Vec::new();
    for code in 0..total_tables {
        let mut delta = vec![0usize; cells];
        let mut c = code;
        for idx in 0..cells {
            let rem = ck_rem(c, m, "bruteforce rem")?;
            c = ck_div(c, m, "bruteforce div")?;
            set_slot(&mut delta, idx, rem, "bruteforce delta slot")?;
        }
        for zero in 0..mask_limit {
            let pop = ck_usize_from_u32(zero.count_ones(), "bruteforce pop")?;
            if filter == ZeroMaskFilter::ProperZeroOnly && (pop == 0 || pop >= m) {
                continue;
            }
            let p = Stage3DiffObs { n, m, delta: delta.clone(), zero };
            if p.is_lawful()? {
                out.push(p);
            }
        }
    }
    out.sort();
    Ok(out)
}

fn ck_max(a: usize, b: usize) -> usize {
    if a >= b { a } else { b }
}

/// Exact h-level and automorphism-group histogram row at a fixed `(n, m)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PresentationHLevelCensus {
    pub n: usize,
    pub m: usize,
    pub proper_zero_only: bool,
    pub total_presentations: usize,
    /// Number of set-level (0-truncated / rigid) presentations (`|Aut(P)| == 1`).
    pub set_count: usize,
    /// Number of non-set (strict 1-groupoid) presentations (`|Aut(P)| > 1`).
    pub non_set_count: usize,
    /// Number of isomorphism classes (`PresClass` orbits).
    pub iso_classes: usize,
    /// Largest automorphism group size seen (`0` when `total_presentations == 0`).
    pub max_aut: usize,
    /// Exact histogram mapping `|Aut(P)| -> number of presentations`.
    pub aut_histogram: BTreeMap<usize, usize>,
}

fn assert_strictly_sorted<T: Ord>(items: &[T], reason: &'static str) -> Result<(), Refused> {
    let mut i: usize = 1;
    while i < items.len() {
        let prev_idx = ck_sub(i, 1, "assert_strictly_sorted prev")?;
        let prev = slice_ref(items, prev_idx, reason)?;
        let curr = slice_ref(items, i, reason)?;
        if prev >= curr {
            return Err(Refused::InvalidModel { reason });
        }
        i = ck_add(i, 1, "assert_strictly_sorted step")?;
    }
    Ok(())
}

fn histogram_add(
    hist: &mut BTreeMap<usize, usize>,
    key: usize,
    delta_count: usize,
) -> Result<(), Refused> {
    let prev = match hist.get(&key) {
        Some(&v) => v,
        None => 0,
    };
    let next = ck_add(prev, delta_count, "histogram_add")?;
    hist.insert(key, next);
    Ok(())
}

/// Compute the exact [`PresentationHLevelCensus`] for `DiffObs` at `(n, m)` under `filter`,
/// verifying duplicate-freedom, `S_n x S_m` closure, and Orbit-Stabilizer on every class.
pub fn diff_obs_hlevel_census(
    n: usize,
    m: usize,
    filter: ZeroMaskFilter,
) -> Result<PresentationHLevelCensus, Refused> {
    let all = enumerate_lawful_diff_obs(n, m, filter)?;
    assert_strictly_sorted(&all, "enumerate_lawful_diff_obs must produce unique sorted items")?;

    let cars = checked_permutations(n)?;
    let ress = checked_permutations(m)?;
    let group_order = ck_mul(cars.len(), ress.len(), "diff_obs_hlevel_census group_order")?;

    let total_presentations = all.len();
    let mut visited = vec![false; total_presentations];
    let mut set_count: usize = 0;
    let mut non_set_count: usize = 0;
    let mut iso_classes: usize = 0;
    let mut max_aut: usize = 0;
    let mut aut_histogram: BTreeMap<usize, usize> = BTreeMap::new();

    for idx in 0..total_presentations {
        if slice_copy(&visited, idx, "diff_obs_hlevel_census visited")? {
            continue;
        }
        let rep = slice_ref(&all, idx, "diff_obs_hlevel_census rep")?;
        let mut aut_size: usize = 0;
        let mut orbit_indices: BTreeSet<usize> = BTreeSet::new();

        for car in &cars {
            for res in &ress {
                let img = rep.image_checked(car, res)?;
                if img == *rep {
                    aut_size = ck_add(aut_size, 1, "diff_obs_hlevel_census aut_size")?;
                }
                if img < *rep {
                    return Err(Refused::InvalidModel {
                        reason: "first unvisited orbit element must be canonical minimum",
                    });
                }
                let pos = all.binary_search(&img).map_err(|_| Refused::InvalidModel {
                    reason: "S_n x S_m image of lawful DiffObs missing from enumerated set",
                })?;
                orbit_indices.insert(pos);
            }
        }

        let orbit_len = orbit_indices.len();
        if ck_mul(orbit_len, aut_size, "diff_obs orbit_stabilizer")? != group_order {
            return Err(Refused::InvalidModel {
                reason: "Orbit-Stabilizer identity violated on DiffObs class",
            });
        }
        for &orb_idx in &orbit_indices {
            set_slot(&mut visited, orb_idx, true, "diff_obs_hlevel_census mark orbit")?;
        }
        if aut_size == 1 {
            set_count = ck_add(set_count, orbit_len, "diff_obs set_count")?;
        } else {
            non_set_count = ck_add(non_set_count, orbit_len, "diff_obs non_set_count")?;
        }
        iso_classes = ck_add(iso_classes, 1, "diff_obs iso_classes")?;
        max_aut = ck_max(max_aut, aut_size);
        histogram_add(&mut aut_histogram, aut_size, orbit_len)?;
    }

    if ck_add(set_count, non_set_count, "diff_obs set + non_set")? != total_presentations {
        return Err(Refused::InvalidModel {
            reason: "set_count + non_set_count diverged from total_presentations",
        });
    }

    Ok(PresentationHLevelCensus {
        n,
        m,
        proper_zero_only: filter == ZeroMaskFilter::ProperZeroOnly,
        total_presentations,
        set_count,
        non_set_count,
        iso_classes,
        max_aut,
        aut_histogram,
    })
}

/// Run the full Stage 3 `DiffObs` h-level census suite:
/// - All `(n, m)` in `(1..=3, 1..=3)`, `(4, 1)`, `(4, 2)` under [`ZeroMaskFilter::AllMasks`],
/// - Plus proper-zero `(4, 3)` (`1 <= zero_popcount < 3`) under [`ZeroMaskFilter::ProperZeroOnly`].
pub fn run_stage3_diff_obs_census_suite() -> Result<Vec<PresentationHLevelCensus>, Refused> {
    let specs: [((usize, usize), ZeroMaskFilter); 12] = [
        ((1, 1), ZeroMaskFilter::AllMasks),
        ((1, 2), ZeroMaskFilter::AllMasks),
        ((1, 3), ZeroMaskFilter::AllMasks),
        ((2, 1), ZeroMaskFilter::AllMasks),
        ((2, 2), ZeroMaskFilter::AllMasks),
        ((2, 3), ZeroMaskFilter::AllMasks),
        ((3, 1), ZeroMaskFilter::AllMasks),
        ((3, 2), ZeroMaskFilter::AllMasks),
        ((3, 3), ZeroMaskFilter::AllMasks),
        ((4, 1), ZeroMaskFilter::AllMasks),
        ((4, 2), ZeroMaskFilter::AllMasks),
        ((4, 3), ZeroMaskFilter::ProperZeroOnly),
    ];
    let mut rows = Vec::with_capacity(specs.len());
    for ((n, m), filter) in specs {
        rows.push(diff_obs_hlevel_census(n, m, filter)?);
    }
    Ok(rows)
}

/// Unary `OmegaCodex.Presentation` (`DER-600`): finite state carrier `0..n`, single
/// context step `act : 0..n -> 0..n`, and state readout `observe : 0..n -> 0..m`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnaryPresentation {
    pub n: usize,
    pub m: usize,
    pub act: Vec<usize>,
    pub observe: Vec<usize>,
}

impl UnaryPresentation {
    /// Representation invariants: `1 <= n <= 6`, `1 <= m <= 6`, `act` maps `0..n -> 0..n`,
    /// and `observe` maps `0..n -> 0..m`.
    pub fn is_well_formed(&self) -> bool {
        self.n >= 1
            && self.n <= 6
            && self.m >= 1
            && self.m <= 6
            && self.act.len() == self.n
            && self.observe.len() == self.n
            && self.act.iter().all(|&y| y < self.n)
            && self.observe.iter().all(|&r| r < self.m)
    }

    /// Push `self` forward along carrier permutation `car` (`0..n`) and readout
    /// permutation `res` (`0..m`):
    /// `Q.act[car[x]] = car[self.act[x]]` and `Q.observe[car[x]] = res[self.observe[x]]`.
    pub fn image_checked(
        &self,
        car: &[usize],
        res: &[usize],
    ) -> Result<UnaryPresentation, Refused> {
        if !self.is_well_formed() {
            return Err(Refused::InvalidModel {
                reason: "UnaryPresentation::image_checked on malformed presentation",
            });
        }
        if !is_checked_permutation(car, self.n)? || !is_checked_permutation(res, self.m)? {
            return Err(Refused::InvalidModel {
                reason: "UnaryPresentation::image_checked requires permutations",
            });
        }
        let mut act = vec![0usize; self.n];
        let mut observe = vec![0usize; self.n];
        for x in 0..self.n {
            let cx = slice_copy(car, x, "UnaryPresentation car[x]")?;
            let ax = slice_copy(&self.act, x, "UnaryPresentation act[x]")?;
            let cax = slice_copy(car, ax, "UnaryPresentation car[act[x]]")?;
            let ox = slice_copy(&self.observe, x, "UnaryPresentation observe[x]")?;
            let rox = slice_copy(res, ox, "UnaryPresentation res[observe[x]]")?;
            set_slot(&mut act, cx, cax, "UnaryPresentation write act")?;
            set_slot(&mut observe, cx, rox, "UnaryPresentation write observe")?;
        }
        Ok(UnaryPresentation {
            n: self.n,
            m: self.m,
            act,
            observe,
        })
    }
}

fn enumerate_functions(domain: usize, codomain: usize) -> Result<Vec<Vec<usize>>, Refused> {
    if domain == 0 || domain > 5 || codomain == 0 || codomain > 5 {
        return Err(Refused::DomainBound {
            param: "fn_space_dim",
            given: ck_max(domain, codomain),
            max: 5,
        });
    }
    let dom_u32 = ck_u32(domain, "enumerate_functions dom u32")?;
    let total = ck_pow(codomain, dom_u32, "enumerate_functions total")?;
    let mut acc: Vec<Vec<usize>> = vec![Vec::new()];
    for _pos in 0..domain {
        let next_len = ck_mul(acc.len(), codomain, "enumerate_functions next_len")?;
        let mut next = Vec::with_capacity(next_len);
        for prefix in &acc {
            for val in 0..codomain {
                let cap = ck_add(prefix.len(), 1, "enumerate_functions cap")?;
                let mut row = Vec::with_capacity(cap);
                row.extend_from_slice(prefix);
                row.push(val);
                next.push(row);
            }
        }
        acc = next;
    }
    if acc.len() != total {
        return Err(Refused::InvalidModel { reason: "enumerate_functions count mismatch" });
    }
    Ok(acc)
}

/// Enumerate all `(n * m)^n` unary `OmegaCodex.Presentation` records at `(n, m)`
/// in lexicographic order (`1 <= n <= 4`, `1 <= m <= 4`).
pub fn enumerate_unary_presentations(
    n: usize,
    m: usize,
) -> Result<Vec<UnaryPresentation>, Refused> {
    if n == 0 || n > 4 {
        return Err(Refused::DomainBound { param: "unary_n", given: n, max: 4 });
    }
    if m == 0 || m > 4 {
        return Err(Refused::DomainBound { param: "unary_m", given: m, max: 4 });
    }
    let acts = enumerate_functions(n, n)?;
    let observes = enumerate_functions(n, m)?;
    let total = ck_mul(acts.len(), observes.len(), "enumerate_unary_presentations total")?;
    let mut out = Vec::with_capacity(total);
    for act in &acts {
        for observe in &observes {
            out.push(UnaryPresentation {
                n,
                m,
                act: act.clone(),
                observe: observe.clone(),
            });
        }
    }
    assert_strictly_sorted(&out, "enumerate_unary_presentations must be strictly sorted")?;
    Ok(out)
}

fn unary_census_from_group(
    n: usize,
    m: usize,
    all: &[UnaryPresentation],
    cars: &[Vec<usize>],
    ress: &[Vec<usize>],
) -> Result<PresentationHLevelCensus, Refused> {
    let total_presentations = all.len();
    let group_order = ck_mul(cars.len(), ress.len(), "unary_census group_order")?;
    let mut visited = vec![false; total_presentations];
    let mut set_count: usize = 0;
    let mut non_set_count: usize = 0;
    let mut iso_classes: usize = 0;
    let mut max_aut: usize = 0;
    let mut aut_histogram: BTreeMap<usize, usize> = BTreeMap::new();

    for idx in 0..total_presentations {
        if slice_copy(&visited, idx, "unary_census visited")? {
            continue;
        }
        let rep = slice_ref(all, idx, "unary_census rep")?;
        let mut aut_size: usize = 0;
        let mut orbit_indices: BTreeSet<usize> = BTreeSet::new();

        for car in cars {
            for res in ress {
                let img = rep.image_checked(car, res)?;
                if img == *rep {
                    aut_size = ck_add(aut_size, 1, "unary_census aut_size")?;
                }
                if img < *rep {
                    return Err(Refused::InvalidModel {
                        reason: "first unvisited unary element must be canonical minimum",
                    });
                }
                let pos = all.binary_search(&img).map_err(|_| Refused::InvalidModel {
                    reason: "unary presentation image missing from enumerated set",
                })?;
                orbit_indices.insert(pos);
            }
        }

        let orbit_len = orbit_indices.len();
        if ck_mul(orbit_len, aut_size, "unary_census orbit_stabilizer")? != group_order {
            return Err(Refused::InvalidModel {
                reason: "Orbit-Stabilizer identity violated on unary presentation class",
            });
        }
        for &orb_idx in &orbit_indices {
            set_slot(&mut visited, orb_idx, true, "unary_census mark")?;
        }
        if aut_size == 1 {
            set_count = ck_add(set_count, orbit_len, "unary_census set_count")?;
        } else {
            non_set_count = ck_add(non_set_count, orbit_len, "unary_census non_set_count")?;
        }
        iso_classes = ck_add(iso_classes, 1, "unary_census iso_classes")?;
        max_aut = ck_max(max_aut, aut_size);
        histogram_add(&mut aut_histogram, aut_size, orbit_len)?;
    }

    if ck_add(set_count, non_set_count, "unary_census sum")? != total_presentations {
        return Err(Refused::InvalidModel {
            reason: "unary set_count + non_set_count mismatch",
        });
    }

    Ok(PresentationHLevelCensus {
        n,
        m,
        proper_zero_only: false,
        total_presentations,
        set_count,
        non_set_count,
        iso_classes,
        max_aut,
        aut_histogram,
    })
}

/// Pair of censuses at `(n, m)` for unary `OmegaCodex.Presentation` (`DER-600`):
/// 1. `joint_car_res`: carrier + readout permutations `(car, res) in S_n x S_m`,
/// 2. `carrier_only`: carrier permutations `car in S_n` preserving `observe` on the nose.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnaryPresentationCensusPair {
    pub n: usize,
    pub m: usize,
    pub joint_car_res: PresentationHLevelCensus,
    pub carrier_only: PresentationHLevelCensus,
}

/// Aggregate summary across all `1 <= n <= 4, 1 <= m <= 3` unary presentations (`26,122` total).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnaryPresentationSuiteSummary {
    pub rows: Vec<UnaryPresentationCensusPair>,
    pub total_presentations: usize,
    pub joint_set_count: usize,
    pub joint_non_set_count: usize,
    pub joint_iso_classes: usize,
    pub joint_max_aut: usize,
    pub joint_aut_histogram: BTreeMap<usize, usize>,
    pub carrier_set_count: usize,
    pub carrier_non_set_count: usize,
    pub carrier_iso_classes: usize,
    pub carrier_max_aut: usize,
    pub carrier_aut_histogram: BTreeMap<usize, usize>,
}

/// Compute both `(car, res)` and carrier-only h-level censuses for unary
/// `OmegaCodex.Presentation` at `(n, m)`.
pub fn unary_presentation_census(
    n: usize,
    m: usize,
) -> Result<UnaryPresentationCensusPair, Refused> {
    let all = enumerate_unary_presentations(n, m)?;
    let cars = checked_permutations(n)?;
    let ress = checked_permutations(m)?;
    let id_res = vec![identity_perm(m)?];
    let joint_car_res = unary_census_from_group(n, m, &all, &cars, &ress)?;
    let carrier_only = unary_census_from_group(n, m, &all, &cars, &id_res)?;
    Ok(UnaryPresentationCensusPair {
        n,
        m,
        joint_car_res,
        carrier_only,
    })
}

/// Exhaustively run the unary `OmegaCodex.Presentation` census across all
/// `1 <= n <= 4` and `1 <= m <= 3` (`26,122` presentations).
pub fn run_stage3_unary_presentation_suite() -> Result<UnaryPresentationSuiteSummary, Refused> {
    let mut rows = Vec::with_capacity(12);
    let mut total_presentations: usize = 0;
    let mut joint_set_count: usize = 0;
    let mut joint_non_set_count: usize = 0;
    let mut joint_iso_classes: usize = 0;
    let mut joint_max_aut: usize = 0;
    let mut joint_aut_histogram: BTreeMap<usize, usize> = BTreeMap::new();
    let mut carrier_set_count: usize = 0;
    let mut carrier_non_set_count: usize = 0;
    let mut carrier_iso_classes: usize = 0;
    let mut carrier_max_aut: usize = 0;
    let mut carrier_aut_histogram: BTreeMap<usize, usize> = BTreeMap::new();

    for n in 1..=4 {
        for m in 1..=3 {
            let pair = unary_presentation_census(n, m)?;
            total_presentations = ck_add(
                total_presentations,
                pair.joint_car_res.total_presentations,
                "unary suite total",
            )?;
            joint_set_count =
                ck_add(joint_set_count, pair.joint_car_res.set_count, "joint_set_count")?;
            joint_non_set_count = ck_add(
                joint_non_set_count,
                pair.joint_car_res.non_set_count,
                "joint_non_set_count",
            )?;
            joint_iso_classes = ck_add(
                joint_iso_classes,
                pair.joint_car_res.iso_classes,
                "joint_iso_classes",
            )?;
            joint_max_aut = ck_max(joint_max_aut, pair.joint_car_res.max_aut);
            for (&aut_sz, &cnt) in &pair.joint_car_res.aut_histogram {
                histogram_add(&mut joint_aut_histogram, aut_sz, cnt)?;
            }

            carrier_set_count =
                ck_add(carrier_set_count, pair.carrier_only.set_count, "carrier_set_count")?;
            carrier_non_set_count = ck_add(
                carrier_non_set_count,
                pair.carrier_only.non_set_count,
                "carrier_non_set_count",
            )?;
            carrier_iso_classes = ck_add(
                carrier_iso_classes,
                pair.carrier_only.iso_classes,
                "carrier_iso_classes",
            )?;
            carrier_max_aut = ck_max(carrier_max_aut, pair.carrier_only.max_aut);
            for (&aut_sz, &cnt) in &pair.carrier_only.aut_histogram {
                histogram_add(&mut carrier_aut_histogram, aut_sz, cnt)?;
            }

            rows.push(pair);
        }
    }

    Ok(UnaryPresentationSuiteSummary {
        rows,
        total_presentations,
        joint_set_count,
        joint_non_set_count,
        joint_iso_classes,
        joint_max_aut,
        joint_aut_histogram,
        carrier_set_count,
        carrier_non_set_count,
        carrier_iso_classes,
        carrier_max_aut,
        carrier_aut_histogram,
    })
}

// ============================================================================
// 2. Witnessed 1-Groupoid & 2-Path Interchange Replay (`DER-14300` / `OWE-30`)
// ============================================================================

/// Explicit two-sided finite bijection on `0..size` (`Bij` in Lean).
/// Fields are private so callers cannot construct inconsistent `(fwd, bwd)` pairs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteBij {
    size: usize,
    fwd: Vec<usize>,
    bwd: Vec<usize>,
}

impl FiniteBij {
    /// Carrier cardinality `size`.
    pub fn size(&self) -> usize {
        self.size
    }

    /// Forward permutation `0..size -> 0..size`.
    pub fn fwd(&self) -> &[usize] {
        &self.fwd
    }

    /// Two-sided inverse permutation `0..size -> 0..size`.
    pub fn bwd(&self) -> &[usize] {
        &self.bwd
    }

    /// Construct a verified two-sided bijection from explicit `(size, fwd, bwd)` parts.
    pub fn from_parts_checked(
        size: usize,
        fwd: Vec<usize>,
        bwd: Vec<usize>,
    ) -> Result<FiniteBij, Refused> {
        let bij = FiniteBij { size, fwd, bwd };
        bij.validate_checked()?;
        Ok(bij)
    }

    /// Construct a verified two-sided bijection from a forward permutation `fwd`.
    pub fn from_fwd(fwd: Vec<usize>) -> Result<FiniteBij, Refused> {
        let size = fwd.len();
        let bwd = invert_perm(&fwd)?;
        FiniteBij::from_parts_checked(size, fwd, bwd)
    }

    /// Validate all representation and two-sided inverse laws, returning `Err` if violated.
    pub fn validate_checked(&self) -> Result<(), Refused> {
        if !self.is_valid()? {
            return Err(Refused::InvalidModel {
                reason: "FiniteBij failed two-sided bijection invariants",
            });
        }
        Ok(())
    }

    /// Check `bwd[fwd[x]] == x` and `fwd[bwd[y]] == y` across `0..size`.
    pub fn is_valid(&self) -> Result<bool, Refused> {
        if self.size > 32 || self.fwd.len() != self.size || self.bwd.len() != self.size {
            return Ok(false);
        }
        for x in 0..self.size {
            let fx = slice_copy(&self.fwd, x, "FiniteBij fwd[x]")?;
            if fx >= self.size {
                return Ok(false);
            }
            let bfx = slice_copy(&self.bwd, fx, "FiniteBij bwd[fwd[x]]")?;
            if bfx != x {
                return Ok(false);
            }
        }
        for y in 0..self.size {
            let by = slice_copy(&self.bwd, y, "FiniteBij bwd[y]")?;
            if by >= self.size {
                return Ok(false);
            }
            let fby = slice_copy(&self.fwd, by, "FiniteBij fwd[bwd[y]]")?;
            if fby != y {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Identity bijection `Bij.rfl'`.
    pub fn refl(size: usize) -> Result<FiniteBij, Refused> {
        let id = identity_perm(size)?;
        FiniteBij::from_parts_checked(size, id.clone(), id)
    }

    /// Inverse bijection `Bij.symm`.
    pub fn symm(&self) -> Result<FiniteBij, Refused> {
        self.validate_checked()?;
        FiniteBij::from_parts_checked(self.size, self.bwd.clone(), self.fwd.clone())
    }

    /// Composition `Bij.trans` (first `self`, then `other`).
    pub fn trans(&self, other: &FiniteBij) -> Result<FiniteBij, Refused> {
        if !self.is_valid()? || !other.is_valid()? || self.size != other.size {
            return Err(Refused::InvalidModel {
                reason: "FiniteBij::trans requires valid composable bijections",
            });
        }
        let fwd = compose_perm(&self.fwd, &other.fwd)?;
        let bwd = compose_perm(&other.bwd, &self.bwd)?;
        FiniteBij::from_parts_checked(self.size, fwd, bwd)
    }
}

/// Witnessed 1-path `WPath A B := PresIso A.obs B.obs` between finite `DiffObs` presentations.
/// Fields are private so callers cannot forge invalid bijections or non-transporting paths.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteWPath {
    src: Stage3DiffObs,
    tgt: Stage3DiffObs,
    car: FiniteBij,
    res: FiniteBij,
}

impl FiniteWPath {
    /// Source `DiffObs` presentation.
    pub fn src(&self) -> &Stage3DiffObs {
        &self.src
    }

    /// Target `DiffObs` presentation.
    pub fn tgt(&self) -> &Stage3DiffObs {
        &self.tgt
    }

    /// Two-sided carrier bijection `car`.
    pub fn car(&self) -> &FiniteBij {
        &self.car
    }

    /// Two-sided readout bijection `res`.
    pub fn res(&self) -> &FiniteBij {
        &self.res
    }

    /// Validate complete `FiniteWPath` invariants: lawful endpoints, two-sided bijections
    /// `car` and `res`, matching dimensions, and presentation transport `delta`/`zero`.
    pub fn validate_checked(&self) -> Result<(), Refused> {
        if !self.src.is_lawful()? || !self.tgt.is_lawful()? {
            return Err(Refused::InvalidModel {
                reason: "FiniteWPath endpoints must be lawful DiffObs presentations",
            });
        }
        if self.src.n != self.tgt.n || self.src.m != self.tgt.m {
            return Err(Refused::InvalidModel {
                reason: "FiniteWPath endpoints must have matching finite cardinalities",
            });
        }
        self.car.validate_checked()?;
        self.res.validate_checked()?;
        if self.car.size != self.src.n || self.res.size != self.src.m {
            return Err(Refused::InvalidModel {
                reason: "FiniteWPath bijection dimensions do not match src",
            });
        }
        let pushed = self.src.image_checked(&self.car.fwd, &self.res.fwd)?;
        if pushed != self.tgt {
            return Err(Refused::InvalidModel {
                reason: "FiniteWPath failed delta_transport or zero_transport",
            });
        }
        Ok(())
    }

    /// Checked constructor from explicit `(src, tgt, car, res)` parts.
    pub fn from_parts_checked(
        src: Stage3DiffObs,
        tgt: Stage3DiffObs,
        car: FiniteBij,
        res: FiniteBij,
    ) -> Result<FiniteWPath, Refused> {
        let path = FiniteWPath { src, tgt, car, res };
        path.validate_checked()?;
        Ok(path)
    }

    /// Checked constructor verifying `src` and `tgt` lawfulness, bijection validity,
    /// `delta_transport`, and `zero_transport`.
    pub fn new_checked(
        src: Stage3DiffObs,
        tgt: Stage3DiffObs,
        car_fwd: Vec<usize>,
        res_fwd: Vec<usize>,
    ) -> Result<FiniteWPath, Refused> {
        let car = FiniteBij::from_fwd(car_fwd)?;
        let res = FiniteBij::from_fwd(res_fwd)?;
        FiniteWPath::from_parts_checked(src, tgt, car, res)
    }

    /// Identity 1-path `idPath`.
    pub fn id_path(p: &Stage3DiffObs) -> Result<FiniteWPath, Refused> {
        if !p.is_lawful()? {
            return Err(Refused::InvalidModel { reason: "id_path requires lawful DiffObs" });
        }
        FiniteWPath::from_parts_checked(
            p.clone(),
            p.clone(),
            FiniteBij::refl(p.n)?,
            FiniteBij::refl(p.m)?,
        )
    }

    /// Inverse 1-path `invPath` (`PresIso.symm`).
    pub fn inv_path(&self) -> Result<FiniteWPath, Refused> {
        self.validate_checked()?;
        FiniteWPath::from_parts_checked(
            self.tgt.clone(),
            self.src.clone(),
            self.car.symm()?,
            self.res.symm()?,
        )
    }

    /// Composed 1-path `compPath` (`PresIso.trans`: first `self`, then `other`).
    pub fn comp_path(&self, other: &FiniteWPath) -> Result<FiniteWPath, Refused> {
        self.validate_checked()?;
        other.validate_checked()?;
        if self.tgt != other.src {
            return Err(Refused::InvalidModel {
                reason: "comp_path requires self.tgt == other.src",
            });
        }
        FiniteWPath::from_parts_checked(
            self.src.clone(),
            other.tgt.clone(),
            self.car.trans(&other.car)?,
            self.res.trans(&other.res)?,
        )
    }

    /// Transport every `NonZeroPair` `(t, k)` (`!ZeroRel(t, k)`) of `src` to `tgt`.
    pub fn map_nonzero_pairs(&self) -> Result<Vec<((usize, usize), (usize, usize))>, Refused> {
        self.validate_checked()?;
        let mut pairs = Vec::new();
        for t in 0..self.src.n {
            for k in 0..self.src.n {
                if !self.src.is_zero(self.src.cell(t, k)?)? {
                    let ct = slice_copy(&self.car.fwd, t, "map_nonzero_pairs ct")?;
                    let ck = slice_copy(&self.car.fwd, k, "map_nonzero_pairs ck")?;
                    if self.tgt.is_zero(self.tgt.cell(ct, ck)?)? {
                        return Err(Refused::InvalidModel {
                            reason: "map_nonzero_pairs landed in ZeroRel",
                        });
                    }
                    pairs.push(((t, k), (ct, ck)));
                }
            }
        }
        Ok(pairs)
    }
}

/// Witnessed 2-path `WPath2 K L` between parallel 1-paths `K, L : WPath A B`,
/// recording componentwise forward homotopies `K.car.fwd == L.car.fwd` and
/// `K.res.fwd == L.res.fwd`. Fields are private so 2-paths cannot be forged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteWPath2 {
    left: FiniteWPath,
    right: FiniteWPath,
    car_htpy_values: Vec<usize>,
    res_htpy_values: Vec<usize>,
}

impl FiniteWPath2 {
    /// Left 1-path endpoint `K`.
    pub fn left(&self) -> &FiniteWPath {
        &self.left
    }

    /// Right 1-path endpoint `L`.
    pub fn right(&self) -> &FiniteWPath {
        &self.right
    }

    /// Witnessed carrier homotopy values `K.car.fwd == L.car.fwd`.
    pub fn car_htpy_values(&self) -> &[usize] {
        &self.car_htpy_values
    }

    /// Witnessed readout homotopy values `K.res.fwd == L.res.fwd`.
    pub fn res_htpy_values(&self) -> &[usize] {
        &self.res_htpy_values
    }

    /// Validate complete `FiniteWPath2` invariants: valid parallel 1-paths, forward and
    /// backward bijection agreement, and homotopy vector consistency.
    pub fn validate_checked(&self) -> Result<(), Refused> {
        self.left.validate_checked()?;
        self.right.validate_checked()?;
        if self.left.src != self.right.src || self.left.tgt != self.right.tgt {
            return Err(Refused::InvalidModel {
                reason: "FiniteWPath2 requires parallel 1-paths sharing src and tgt",
            });
        }
        if self.left.car.fwd != self.right.car.fwd
            || self.left.res.fwd != self.right.res.fwd
            || self.left.car.bwd != self.right.car.bwd
            || self.left.res.bwd != self.right.res.bwd
        {
            return Err(Refused::InvalidModel {
                reason: "FiniteWPath2 endpoints are not homotopic",
            });
        }
        if self.car_htpy_values != self.left.car.fwd || self.res_htpy_values != self.left.res.fwd {
            return Err(Refused::InvalidModel {
                reason: "FiniteWPath2 homotopy values do not match endpoint bijections",
            });
        }
        Ok(())
    }

    /// Checked constructor from explicit `(left, right, car_htpy_values, res_htpy_values)`.
    pub fn from_parts_checked(
        left: FiniteWPath,
        right: FiniteWPath,
        car_htpy_values: Vec<usize>,
        res_htpy_values: Vec<usize>,
    ) -> Result<FiniteWPath2, Refused> {
        let cell = FiniteWPath2 {
            left,
            right,
            car_htpy_values,
            res_htpy_values,
        };
        cell.validate_checked()?;
        Ok(cell)
    }
}

/// Construct the unique `FiniteWPath2` between parallel 1-paths `left` and `right`
/// if and only if both 1-paths are valid, parallel, and their forward/backward maps agree.
pub fn wpath2_between(
    left: &FiniteWPath,
    right: &FiniteWPath,
) -> Result<Option<FiniteWPath2>, Refused> {
    left.validate_checked()?;
    right.validate_checked()?;
    if left.src != right.src || left.tgt != right.tgt {
        return Err(Refused::InvalidModel {
            reason: "wpath2_between requires parallel 1-paths sharing src and tgt",
        });
    }
    if left.car.fwd == right.car.fwd && left.res.fwd == right.res.fwd {
        let cell = FiniteWPath2::from_parts_checked(
            left.clone(),
            right.clone(),
            left.car.fwd.clone(),
            left.res.fwd.clone(),
        )?;
        Ok(Some(cell))
    } else {
        Ok(None)
    }
}

/// Derive backward-map pointwise agreement (`bwd_car_htpy`, `bwd_res_htpy`) from
/// a `FiniteWPath2` witness without storing backward homotopies in the record.
pub fn derive_bwd_homotopies(alpha: &FiniteWPath2) -> Result<(Vec<usize>, Vec<usize>), Refused> {
    alpha.validate_checked()?;
    if alpha.left.car.bwd != alpha.right.car.bwd || alpha.left.res.bwd != alpha.right.res.bwd {
        return Err(Refused::InvalidModel {
            reason: "backward homotopies failed to follow from forward homotopies",
        });
    }
    Ok((alpha.left.car.bwd.clone(), alpha.left.res.bwd.clone()))
}

/// Identity 2-path `refl2 K : WPath2 K K`.
pub fn refl2(k: &FiniteWPath) -> FiniteWPath2 {
    FiniteWPath2 {
        left: k.clone(),
        right: k.clone(),
        car_htpy_values: k.car.fwd.clone(),
        res_htpy_values: k.res.fwd.clone(),
    }
}

/// Vertical inverse 2-path `symm2 : WPath2 K L -> WPath2 L K`.
pub fn symm2(alpha: &FiniteWPath2) -> FiniteWPath2 {
    FiniteWPath2 {
        left: alpha.right.clone(),
        right: alpha.left.clone(),
        car_htpy_values: alpha.car_htpy_values.clone(),
        res_htpy_values: alpha.res_htpy_values.clone(),
    }
}

/// Vertical composition `trans2 : WPath2 K L -> WPath2 L M -> WPath2 K M`.
pub fn trans2(alpha: &FiniteWPath2, beta: &FiniteWPath2) -> Result<FiniteWPath2, Refused> {
    alpha.validate_checked()?;
    beta.validate_checked()?;
    if alpha.right != beta.left {
        return Err(Refused::InvalidModel {
            reason: "trans2 requires alpha.right == beta.left",
        });
    }
    FiniteWPath2::from_parts_checked(
        alpha.left.clone(),
        beta.right.clone(),
        alpha.car_htpy_values.clone(),
        alpha.res_htpy_values.clone(),
    )
}

/// Horizontal composition `hcomp2 : WPath2 K1 L1 -> WPath2 K2 L2 -> WPath2 (K1.comp K2) (L1.comp L2)`.
pub fn hcomp2(alpha: &FiniteWPath2, beta: &FiniteWPath2) -> Result<FiniteWPath2, Refused> {
    alpha.validate_checked()?;
    beta.validate_checked()?;
    let comp_left = alpha.left.comp_path(&beta.left)?;
    let comp_right = alpha.right.comp_path(&beta.right)?;
    let car_htpy_values = compose_perm(&alpha.car_htpy_values, &beta.car_htpy_values)?;
    let res_htpy_values = compose_perm(&alpha.res_htpy_values, &beta.res_htpy_values)?;
    if comp_left.car.fwd != car_htpy_values || comp_right.car.fwd != car_htpy_values {
        return Err(Refused::InvalidModel { reason: "hcomp2 carrier homotopy mismatch" });
    }
    if comp_left.res.fwd != res_htpy_values || comp_right.res.fwd != res_htpy_values {
        return Err(Refused::InvalidModel { reason: "hcomp2 readout homotopy mismatch" });
    }
    FiniteWPath2::from_parts_checked(comp_left, comp_right, car_htpy_values, res_htpy_values)
}

/// Left whiskering `whiskerL K beta := hcomp2 (refl2 K) beta`.
pub fn whisker_left(k: &FiniteWPath, beta: &FiniteWPath2) -> Result<FiniteWPath2, Refused> {
    k.validate_checked()?;
    beta.validate_checked()?;
    hcomp2(&refl2(k), beta)
}

/// Right whiskering `whiskerR alpha L := hcomp2 alpha (refl2 L)`.
pub fn whisker_right(alpha: &FiniteWPath2, l: &FiniteWPath) -> Result<FiniteWPath2, Refused> {
    alpha.validate_checked()?;
    l.validate_checked()?;
    hcomp2(alpha, &refl2(l))
}

/// Summary of the `DER-14300` witnessed groupoid and 2-path interchange audit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessedGroupoidReplaySummary {
    pub xor_self_paths: usize,
    pub off_image_self_paths: usize,
    pub off_image_pair_maps_agree_yet_records_differ: bool,
    pub composable_triples_checked: usize,
    pub groupoid_1path_failures: usize,
    pub vertical_2path_failures: usize,
    pub whiskering_and_interchange_failures: usize,
    pub zero_truncation_failures: usize,
}

/// Replay all 1-path and 2-path groupoid laws, whiskering, interchange, and `WPath2`
/// collapse to record equality across `xor_obs`, `off_image_obs`, and multi-object
/// isomorphism chains on `(2, 3)`.
pub fn replay_witnessed_groupoid_laws() -> Result<WitnessedGroupoidReplaySummary, Refused> {
    let xor = stage3_xor_obs();
    let xor_auts = xor.automorphisms_checked()?;
    let mut xor_paths = Vec::with_capacity(xor_auts.len());
    for (c, r) in &xor_auts {
        xor_paths.push(FiniteWPath::new_checked(xor.clone(), xor.clone(), c.clone(), r.clone())?);
    }

    let off = stage3_off_image_obs();
    let off_auts = off.automorphisms_checked()?;
    let mut off_paths = Vec::with_capacity(off_auts.len());
    for (c, r) in &off_auts {
        off_paths.push(FiniteWPath::new_checked(off.clone(), off.clone(), c.clone(), r.clone())?);
    }

    // Check offImageSwap vs id_path: same NonZeroPair action (both empty), distinct records, no WPath2.
    let off_id = FiniteWPath::id_path(&off)?;
    let off_swap = FiniteWPath::new_checked(off.clone(), off.clone(), vec![0], vec![0, 1, 3, 2])?;
    let same_pairs = off_id.map_nonzero_pairs()? == off_swap.map_nonzero_pairs()?;
    let records_differ = off_id != off_swap;
    let no_2path = wpath2_between(&off_id, &off_swap)?.is_none();
    let off_image_pair_maps_agree_yet_records_differ = same_pairs && records_differ && no_2path;

    // Build a multi-object isomorphism chain P0 -> P1 -> P2 -> P3 on (2, 3) from a symmetric presentation
    // plus all composable triples in Aut(xor) and Aut(offImageObs).
    let base_23 = Stage3DiffObs::new_checked(2, 3, vec![0, 1, 1, 0], 0b001)?;
    let p1_23 = base_23.image_checked(&[1, 0], &[1, 0, 2])?;
    let p2_23 = base_23.image_checked(&[0, 1], &[2, 1, 0])?;
    let p3_23 = base_23.image_checked(&[1, 0], &[2, 0, 1])?;

    let mut groupoid_1path_failures: usize = 0;
    let mut vertical_2path_failures: usize = 0;
    let mut whiskering_and_interchange_failures: usize = 0;
    let mut zero_truncation_failures: usize = 0;
    let mut composable_triples_checked: usize = 0;

    // Helper closure over any family of composable triples (k: P0->P1, l: P1->P2, m: P2->P3).
    let mut all_triples: Vec<(FiniteWPath, FiniteWPath, FiniteWPath)> = Vec::new();
    for k in &xor_paths {
        for l in &xor_paths {
            for m in &xor_paths {
                all_triples.push((k.clone(), l.clone(), m.clone()));
            }
        }
    }
    for k in &off_paths {
        for l in &off_paths {
            for m in &off_paths {
                all_triples.push((k.clone(), l.clone(), m.clone()));
            }
        }
    }
    // Add heterogeneous multi-object chain triples P0 -> P1 -> P2 -> P3 on (2, 3).
    let cars_2 = checked_permutations(2)?;
    let ress_3 = checked_permutations(3)?;
    let mut hom_01 = Vec::new();
    let mut hom_12 = Vec::new();
    let mut hom_23 = Vec::new();
    for c in &cars_2 {
        for r in &ress_3 {
            if base_23.image_checked(c, r)? == p1_23 {
                hom_01.push(FiniteWPath::new_checked(
                    base_23.clone(),
                    p1_23.clone(),
                    c.clone(),
                    r.clone(),
                )?);
            }
            if p1_23.image_checked(c, r)? == p2_23 {
                hom_12.push(FiniteWPath::new_checked(
                    p1_23.clone(),
                    p2_23.clone(),
                    c.clone(),
                    r.clone(),
                )?);
            }
            if p2_23.image_checked(c, r)? == p3_23 {
                hom_23.push(FiniteWPath::new_checked(
                    p2_23.clone(),
                    p3_23.clone(),
                    c.clone(),
                    r.clone(),
                )?);
            }
        }
    }
    for k in &hom_01 {
        for l in &hom_12 {
            for m in &hom_23 {
                all_triples.push((k.clone(), l.clone(), m.clone()));
            }
        }
    }

    // Check 0-truncation (`WPath2 K L` inhabited iff `K == L`) across parallel hom-sets.
    for hom_set in [&xor_paths, &off_paths, &hom_01] {
        for k in hom_set {
            for l in hom_set {
                let maybe_2 = wpath2_between(k, l)?;
                if (k == l) != maybe_2.is_some() {
                    zero_truncation_failures =
                        ck_add(zero_truncation_failures, 1, "zero_truncation_failures")?;
                }
                if let Some(alpha) = &maybe_2 {
                    let (b_car, b_res) = derive_bwd_homotopies(alpha)?;
                    if b_car != k.car.bwd || b_res != k.res.bwd || *alpha != refl2(k) {
                        zero_truncation_failures =
                            ck_add(zero_truncation_failures, 1, "zero_truncation bwd")?;
                    }
                }
            }
        }
    }

    for (k, l, m) in &all_triples {
        composable_triples_checked =
            ck_add(composable_triples_checked, 1, "composable_triples_checked")?;

        // 1-path groupoid laws as record equalities AND as explicit WPath2 witnesses:
        let id_src = FiniteWPath::id_path(&k.src)?;
        let id_tgt = FiniteWPath::id_path(&k.tgt)?;
        let k_inv = k.inv_path()?;
        let left_unit = id_src.comp_path(k)?;
        let right_unit = k.comp_path(&id_tgt)?;
        let right_inv = k.comp_path(&k_inv)?;
        let left_inv = k_inv.comp_path(k)?;
        let inv_inv = k_inv.inv_path()?;
        let assoc_l = k.comp_path(l)?.comp_path(m)?;
        let assoc_r = k.comp_path(&l.comp_path(m)?)?;

        if left_unit != *k
            || right_unit != *k
            || right_inv != id_src
            || left_inv != id_tgt
            || inv_inv != *k
            || assoc_l != assoc_r
            || wpath2_between(&left_unit, k)?.is_none()
            || wpath2_between(&right_unit, k)?.is_none()
            || wpath2_between(&right_inv, &id_src)?.is_none()
            || wpath2_between(&left_inv, &id_tgt)?.is_none()
            || wpath2_between(&assoc_l, &assoc_r)?.is_none()
        {
            groupoid_1path_failures =
                ck_add(groupoid_1path_failures, 1, "groupoid_1path_failures")?;
        }

        // Vertical 2-path groupoid laws on composable 2-paths:
        let alpha1 = match wpath2_between(&left_unit, k)? {
            Some(v) => v,
            None => {
                vertical_2path_failures =
                    ck_add(vertical_2path_failures, 1, "missing alpha1")?;
                continue;
            }
        };
        let alpha2 = match wpath2_between(k, &right_unit)? {
            Some(v) => v,
            None => {
                vertical_2path_failures =
                    ck_add(vertical_2path_failures, 1, "missing alpha2")?;
                continue;
            }
        };
        let alpha3 = match wpath2_between(&right_unit, &inv_inv)? {
            Some(v) => v,
            None => {
                vertical_2path_failures =
                    ck_add(vertical_2path_failures, 1, "missing alpha3")?;
                continue;
            }
        };

        let v_lu = trans2(&refl2(&alpha1.left), &alpha1)?;
        let v_ru = trans2(&alpha1, &refl2(&alpha1.right))?;
        let v_inv_r = trans2(&alpha1, &symm2(&alpha1))?;
        let v_inv_l = trans2(&symm2(&alpha1), &alpha1)?;
        let v_sym_sym = symm2(&symm2(&alpha1));
        let v_assoc_l = trans2(&trans2(&alpha1, &alpha2)?, &alpha3)?;
        let v_assoc_r = trans2(&alpha1, &trans2(&alpha2, &alpha3)?)?;

        if v_lu != alpha1
            || v_ru != alpha1
            || v_inv_r != refl2(&alpha1.left)
            || v_inv_l != refl2(&alpha1.right)
            || v_sym_sym != alpha1
            || v_assoc_l != v_assoc_r
        {
            vertical_2path_failures =
                ck_add(vertical_2path_failures, 1, "vertical_2path_failures")?;
        }

        // Horizontal whiskering and 2-groupoid interchange law:
        // alpha1 : left_unit => k, alpha2 : k => right_unit (both P0 -> P1)
        // beta1  : id.comp(l) => l, beta2  : l => l.comp(id) (both P1 -> P2)
        let l_lu = FiniteWPath::id_path(&l.src)?.comp_path(l)?;
        let l_ru = l.comp_path(&FiniteWPath::id_path(&l.tgt)?)?;
        let beta1 = match wpath2_between(&l_lu, l)? {
            Some(v) => v,
            None => {
                whiskering_and_interchange_failures =
                    ck_add(whiskering_and_interchange_failures, 1, "missing beta1")?;
                continue;
            }
        };
        let beta2 = match wpath2_between(l, &l_ru)? {
            Some(v) => v,
            None => {
                whiskering_and_interchange_failures =
                    ck_add(whiskering_and_interchange_failures, 1, "missing beta2")?;
                continue;
            }
        };

        let wl = whisker_left(k, &beta1)?;
        let wr = whisker_right(&alpha1, l)?;
        let hc_id_beta = hcomp2(&refl2(k), &beta1)?;
        let hc_alpha_id = hcomp2(&alpha1, &refl2(l))?;

        let lhs_interchange = trans2(&hcomp2(&alpha1, &beta1)?, &hcomp2(&alpha2, &beta2)?)?;
        let rhs_interchange = hcomp2(&trans2(&alpha1, &alpha2)?, &trans2(&beta1, &beta2)?)?;

        if wl != hc_id_beta || wr != hc_alpha_id || lhs_interchange != rhs_interchange {
            whiskering_and_interchange_failures =
                ck_add(whiskering_and_interchange_failures, 1, "interchange mismatch")?;
        }
    }

    Ok(WitnessedGroupoidReplaySummary {
        xor_self_paths: xor_paths.len(),
        off_image_self_paths: off_paths.len(),
        off_image_pair_maps_agree_yet_records_differ,
        composable_triples_checked,
        groupoid_1path_failures,
        vertical_2path_failures,
        whiskering_and_interchange_failures,
        zero_truncation_failures,
    })
}

// ============================================================================
// 3. Readout Path Descent & `DER-13002` Fibre-Constancy Replay (`DER-14301`)
// ============================================================================

/// Distinct carrier type 1 (`Bool`-like two-tag carrier) for heterogeneous crossing (`OWE-29`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BoolCarrier {
    FalseTag,
    TrueTag,
}

/// Distinct carrier type 2 (`Fin 2`-like two-slot carrier) for heterogeneous crossing (`OWE-29`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TwoSlotCarrier {
    SlotZero,
    SlotOne,
}

/// Distinct readout symbol type 1 for heterogeneous crossing (`OWE-29`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BitSymbol {
    SameBit,
    DiffBit,
}

/// Distinct readout symbol type 2 for heterogeneous crossing (`OWE-29`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ParityWord {
    EvenWord,
    OddWord,
}

/// Explicit typed bijection between two distinct host types `A` and `B` (`OWE-29`).
pub struct TypedBij<A, B> {
    pub fwd: fn(A) -> B,
    pub bwd: fn(B) -> A,
}

/// Transport a carrier readout `a : X -> V` across a typed carrier bijection `car : Bij X Y`:
/// `(transport_typed_carrier_readout car a)(y) = a(car.bwd(y))`.
pub fn transport_typed_carrier_readout<'a, X: Copy, Y: Copy, V>(
    car: &'a TypedBij<X, Y>,
    a: impl Fn(X) -> V + 'a,
) -> impl Fn(Y) -> V + 'a {
    move |y: Y| a((car.bwd)(y))
}

/// Transport a readout-value map `f : R1 -> V` across a typed readout bijection `res : Bij R1 R2`:
/// `(transport_typed_res_readout res f)(s) = f(res.bwd(s))`.
pub fn transport_typed_res_readout<'a, R1: Copy, R2: Copy, V>(
    res: &'a TypedBij<R1, R2>,
    f: impl Fn(R1) -> V + 'a,
) -> impl Fn(R2) -> V + 'a {
    move |s: R2| f((res.bwd)(s))
}

/// Push a finite carrier readout `a : 0..n -> i64` forward along `k : FiniteWPath`:
/// `b[y] = a[k.car.bwd[y]]`.
pub fn transport_carrier_readout(k: &FiniteWPath, a: &[i64]) -> Result<Vec<i64>, Refused> {
    k.validate_checked()?;
    if a.len() != k.src.n {
        return Err(Refused::InvalidModel {
            reason: "transport_carrier_readout length must match src.n",
        });
    }
    let mut out = Vec::with_capacity(k.tgt.n);
    for y in 0..k.tgt.n {
        let x = slice_copy(&k.car.bwd, y, "transport_carrier_readout bwd")?;
        let val = slice_copy(a, x, "transport_carrier_readout a[x]")?;
        out.push(val);
    }
    Ok(out)
}

/// Push a finite difference-symbol readout `f : 0..m -> i64` forward along `k : FiniteWPath`:
/// `g[s] = f[k.res.bwd[s]]`.
pub fn transport_res_readout(k: &FiniteWPath, f: &[i64]) -> Result<Vec<i64>, Refused> {
    k.validate_checked()?;
    if f.len() != k.src.m {
        return Err(Refused::InvalidModel {
            reason: "transport_res_readout length must match src.m",
        });
    }
    let mut out = Vec::with_capacity(k.tgt.m);
    for s in 0..k.tgt.m {
        let r = slice_copy(&k.res.bwd, s, "transport_res_readout bwd")?;
        let val = slice_copy(f, r, "transport_res_readout f[r]")?;
        out.push(val);
    }
    Ok(out)
}

/// Push an admissible-pair readout `g : NonZeroPair(src) -> i64` forward along `k : FiniteWPath`:
/// `h[(y1, y2)] = g[(k.car.bwd[y1], k.car.bwd[y2])]`.
pub fn transport_pair_readout(
    k: &FiniteWPath,
    g: &BTreeMap<(usize, usize), i64>,
) -> Result<BTreeMap<(usize, usize), i64>, Refused> {
    k.validate_checked()?;
    let inv = k.inv_path()?;
    let mut out = BTreeMap::new();
    for ((y1, y2), (x1, x2)) in inv.map_nonzero_pairs()? {
        let val = g.get(&(x1, x2)).copied().ok_or(Refused::InvalidModel {
            reason: "transport_pair_readout missing source NonZeroPair key",
        })?;
        out.insert((y1, y2), val);
    }
    if g.len() != out.len() {
        return Err(Refused::InvalidModel {
            reason: "transport_pair_readout source map contains non-admissible pair keys",
        });
    }
    Ok(out)
}

/// Canonical `Aut(P)`-orbit report `q : 0..n -> usize`, sending each carrier point `x`
/// to the minimum carrier index `G.car.fwd[x]` over all `G in Aut(P)`.
pub fn aut_orbit_report(p: &Stage3DiffObs) -> Result<Vec<usize>, Refused> {
    if !p.is_lawful()? {
        return Err(Refused::InvalidModel {
            reason: "aut_orbit_report requires lawful Stage3DiffObs",
        });
    }
    let auts = p.automorphisms_checked()?;
    if auts.is_empty() {
        return Err(Refused::InvalidModel { reason: "aut_orbit_report saw empty Aut(P)" });
    }
    let mut report = Vec::with_capacity(p.n);
    for x in 0..p.n {
        let mut best = x;
        for (car, _res) in &auts {
            let img_x = slice_copy(car, x, "aut_orbit_report car[x]")?;
            if img_x < best {
                best = img_x;
            }
        }
        report.push(best);
    }
    Ok(report)
}

/// Verify the `IsOrbitReport` contract: `q[x] == q[y]` iff there exists `G in Aut(P)`
/// with `G.car.fwd[x] == y`.
pub fn verify_is_orbit_report(p: &Stage3DiffObs, q: &[usize]) -> Result<bool, Refused> {
    if !p.is_lawful()? {
        return Err(Refused::InvalidModel {
            reason: "verify_is_orbit_report requires lawful Stage3DiffObs",
        });
    }
    if q.len() != p.n {
        return Err(Refused::InvalidModel { reason: "verify_is_orbit_report length mismatch" });
    }
    let auts = p.automorphisms_checked()?;
    for x in 0..p.n {
        let qx = slice_copy(q, x, "verify_is_orbit_report q[x]")?;
        for y in 0..p.n {
            let qy = slice_copy(q, y, "verify_is_orbit_report q[y]")?;
            let mut same_orbit = false;
            for (car, _res) in &auts {
                if slice_copy(car, x, "verify_is_orbit_report car[x]")? == y {
                    same_orbit = true;
                    break;
                }
            }
            if (qx == qy) != same_orbit {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Test whether `a : 0..n -> i64` is invariant along every self-path `G in Aut(P)`
/// (`forall G in Aut(P), forall x, a[G.car.fwd[x]] == a[x]`).
pub fn is_aut_invariant_readout(p: &Stage3DiffObs, a: &[i64]) -> Result<bool, Refused> {
    if !p.is_lawful()? {
        return Err(Refused::InvalidModel {
            reason: "is_aut_invariant_readout requires lawful Stage3DiffObs",
        });
    }
    if a.len() != p.n {
        return Err(Refused::InvalidModel {
            reason: "is_aut_invariant_readout length mismatch",
        });
    }
    let auts = p.automorphisms_checked()?;
    for (car, _res) in &auts {
        for x in 0..p.n {
            let y = slice_copy(car, x, "is_aut_invariant_readout car[x]")?;
            let ax = slice_copy(a, x, "is_aut_invariant_readout a[x]")?;
            let ay = slice_copy(a, y, "is_aut_invariant_readout a[y]")?;
            if ay != ax {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Direct `FibreConstant` check (`forall x y, q[x] == q[y] => a[x] == a[y]`).
pub fn is_fibre_constant(q: &[usize], a: &[i64]) -> Result<bool, Refused> {
    if q.len() != a.len() {
        return Err(Refused::InvalidModel { reason: "is_fibre_constant length mismatch" });
    }
    let n = q.len();
    for x in 0..n {
        let qx = slice_copy(q, x, "is_fibre_constant q[x]")?;
        let ax = slice_copy(a, x, "is_fibre_constant a[x]")?;
        for y in 0..n {
            let qy = slice_copy(q, y, "is_fibre_constant q[y]")?;
            let ay = slice_copy(a, y, "is_fibre_constant a[y]")?;
            if qx == qy && ax != ay {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Summary of the `DER-14301` readout path descent, `DER-13002` orbit-report bridge,
/// `PresClass` quotient descent, and heterogeneous carrier-crossing replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadoutDescentReplaySummary {
    /// Lawful `DiffObs` presentations checked on `1 <= n <= 2, 1 <= m <= 2` (`26` total).
    pub small_presentations_checked: usize,
    /// `(presentation, binary readout)` pairs checked on `1 <= n <= 2, 1 <= m <= 2` (`94` total).
    pub binary_readout_pairs_checked: usize,
    /// Pairs where `Aut(P)`-invariance holds and `DER-13002` `descent_check` succeeds.
    pub descending_pairs: usize,
    /// Pairs where `Aut(P)`-invariance fails and `DER-13002` `descent_check` refuses.
    pub non_descending_pairs: usize,
    /// Extended `(3, 2)` `(presentation, binary readout)` pairs checked (`522 * 8 = 4,176`).
    pub extended_3_2_pairs_checked: usize,
    /// Mismatches between `IsOrbitReport`, `is_aut_invariant_readout`, `is_fibre_constant`,
    /// and `report_descent::descent_check`.
    pub orbit_descent_mismatches: usize,
    /// `xor_obs` constant readout `[1, 1]` descends while `[0, 1]` is refused by `DER-13002`.
    pub xor_witnesses_verified: bool,
    /// Heterogeneous `BoolCarrier <-> TwoSlotCarrier` crossing & functoriality failures.
    pub hetero_crossing_failures: usize,
    /// `PresClass` quotient factorization check on `(2, 2)` (`20` presentations, `8` classes).
    pub pres_class_factorization_verified: bool,
}

/// Replay `DER-14301`:
/// 1. Exhaustive `1 <= n <= 2, 1 <= m <= 2` (`26` presentations, `94` binary readout pairs)
///    plus `(3, 2)` (`522` presentations, `4,176` binary readout pairs) verifying 100%
///    three-way agreement between `Aut(P)` self-path invariance, `FibreConstant`, and
///    `crate::spine::information::report_descent::descent_check` (`DER-13002`).
/// 2. Heterogeneous `BoolCarrier <-> TwoSlotCarrier` and `BitSymbol <-> ParityWord`
///    carrier/readout/pair transport functoriality (`OWE-29`).
/// 3. `PresClass` quotient factorization on `(2, 2)`.
pub fn replay_readout_descent_and_crossing() -> Result<ReadoutDescentReplaySummary, Refused> {
    let mut small_presentations_checked: usize = 0;
    let mut binary_readout_pairs_checked: usize = 0;
    let mut descending_pairs: usize = 0;
    let mut non_descending_pairs: usize = 0;
    let mut orbit_descent_mismatches: usize = 0;

    for n in 1..=2 {
        let bin_fns = enumerate_functions(n, 2)?;
        for m in 1..=2 {
            let all = enumerate_lawful_diff_obs(n, m, ZeroMaskFilter::AllMasks)?;
            for p in &all {
                small_presentations_checked =
                    ck_add(small_presentations_checked, 1, "small_presentations_checked")?;
                let q = aut_orbit_report(p)?;
                if !verify_is_orbit_report(p, &q)? {
                    orbit_descent_mismatches =
                        ck_add(orbit_descent_mismatches, 1, "orbit_report mismatch")?;
                }
                for raw_a in &bin_fns {
                    binary_readout_pairs_checked =
                        ck_add(binary_readout_pairs_checked, 1, "binary_readout_pairs_checked")?;
                    let mut a = Vec::with_capacity(n);
                    for &bit in raw_a {
                        a.push(ck_i64_from_usize(bit, "binary readout bit i64")?);
                    }
                    let aut_inv = is_aut_invariant_readout(p, &a)?;
                    let fib_const = is_fibre_constant(&q, &a)?;
                    let der13002_ok = descent_check(&q, &a).is_ok();
                    if aut_inv != fib_const || fib_const != der13002_ok {
                        orbit_descent_mismatches =
                            ck_add(orbit_descent_mismatches, 1, "three_way descent mismatch")?;
                    }
                    if aut_inv {
                        descending_pairs = ck_add(descending_pairs, 1, "descending_pairs")?;
                    } else {
                        non_descending_pairs =
                            ck_add(non_descending_pairs, 1, "non_descending_pairs")?;
                    }
                }
            }
        }
    }

    // Extended check on (3, 2): all 522 lawful presentations x 8 binary readouts = 4,176 pairs!
    let mut extended_3_2_pairs_checked: usize = 0;
    let all_3_2 = enumerate_lawful_diff_obs(3, 2, ZeroMaskFilter::AllMasks)?;
    let bin_fns_3 = enumerate_functions(3, 2)?;
    for p in &all_3_2 {
        let q = aut_orbit_report(p)?;
        if !verify_is_orbit_report(p, &q)? {
            orbit_descent_mismatches = ck_add(orbit_descent_mismatches, 1, "3_2 orbit mismatch")?;
        }
        for raw_a in &bin_fns_3 {
            extended_3_2_pairs_checked =
                ck_add(extended_3_2_pairs_checked, 1, "extended_3_2_pairs_checked")?;
            let mut a = Vec::with_capacity(3);
            for &bit in raw_a {
                a.push(ck_i64_from_usize(bit, "3_2 bit i64")?);
            }
            let aut_inv = is_aut_invariant_readout(p, &a)?;
            let fib_const = is_fibre_constant(&q, &a)?;
            let der13002_ok = descent_check(&q, &a).is_ok();
            if aut_inv != fib_const || fib_const != der13002_ok {
                orbit_descent_mismatches =
                    ck_add(orbit_descent_mismatches, 1, "3_2 descent mismatch")?;
            }
        }
    }

    // Explicit xor_obs descending vs non-descending witnesses:
    let xor = stage3_xor_obs();
    let xor_q = aut_orbit_report(&xor)?;
    let xor_const_ok = xor_q == vec![0, 0]
        && is_aut_invariant_readout(&xor, &[1, 1])?
        && descent_check(&xor_q, &[1, 1]).is_ok();
    let xor_asym_refused = !is_aut_invariant_readout(&xor, &[0, 1])?
        && descent_check(&xor_q, &[0, 1]).is_err();
    let xor_witnesses_verified = xor_const_ok && xor_asym_refused;

    // Heterogeneous crossing transport across distinct host types (BoolCarrier <-> TwoSlotCarrier,
    // BitSymbol <-> ParityWord) and finite functoriality over id_path, inv_path, comp_path, WPath2:
    let mut hetero_crossing_failures: usize = 0;
    let bool_to_slot: TypedBij<BoolCarrier, TwoSlotCarrier> = TypedBij {
        fwd: |b| match b {
            BoolCarrier::FalseTag => TwoSlotCarrier::SlotOne,
            BoolCarrier::TrueTag => TwoSlotCarrier::SlotZero,
        },
        bwd: |s| match s {
            TwoSlotCarrier::SlotZero => BoolCarrier::TrueTag,
            TwoSlotCarrier::SlotOne => BoolCarrier::FalseTag,
        },
    };
    let slot_to_bool: TypedBij<TwoSlotCarrier, BoolCarrier> = TypedBij {
        fwd: bool_to_slot.bwd,
        bwd: bool_to_slot.fwd,
    };
    let bit_to_parity: TypedBij<BitSymbol, ParityWord> = TypedBij {
        fwd: |r| match r {
            BitSymbol::SameBit => ParityWord::EvenWord,
            BitSymbol::DiffBit => ParityWord::OddWord,
        },
        bwd: |p| match p {
            ParityWord::EvenWord => BitSymbol::SameBit,
            ParityWord::OddWord => BitSymbol::DiffBit,
        },
    };

    let src_readout = |b: BoolCarrier| -> i64 {
        match b {
            BoolCarrier::FalseTag => 10,
            BoolCarrier::TrueTag => 25,
        }
    };
    let pushed_slot = transport_typed_carrier_readout(&bool_to_slot, src_readout);
    if pushed_slot(TwoSlotCarrier::SlotOne) != 10 || pushed_slot(TwoSlotCarrier::SlotZero) != 25 {
        hetero_crossing_failures = ck_add(hetero_crossing_failures, 1, "typed carrier push")?;
    }
    let roundtrip_bool = transport_typed_carrier_readout(&slot_to_bool, &pushed_slot);
    if roundtrip_bool(BoolCarrier::FalseTag) != 10 || roundtrip_bool(BoolCarrier::TrueTag) != 25 {
        hetero_crossing_failures =
            ck_add(hetero_crossing_failures, 1, "typed carrier roundtrip")?;
    }
    let pushed_res = transport_typed_res_readout(&bit_to_parity, |r| match r {
        BitSymbol::SameBit => 0i64,
        BitSymbol::DiffBit => 7i64,
    });
    if pushed_res(ParityWord::EvenWord) != 0 || pushed_res(ParityWord::OddWord) != 7 {
        hetero_crossing_failures = ck_add(hetero_crossing_failures, 1, "typed res push")?;
    }

    // Finite WPath functoriality on (2, 3) chain P0 -> P1 -> P2:
    let p0 = Stage3DiffObs::new_checked(2, 3, vec![0, 1, 2, 0], 0b001)?;
    let p1 = p0.image_checked(&[1, 0], &[1, 0, 2])?;
    let p2 = p1.image_checked(&[1, 0], &[2, 1, 0])?;
    let k01 = FiniteWPath::new_checked(p0.clone(), p1.clone(), vec![1, 0], vec![1, 0, 2])?;
    let k12 = FiniteWPath::new_checked(p1.clone(), p2.clone(), vec![1, 0], vec![2, 1, 0])?;
    let k02 = k01.comp_path(&k12)?;
    let id0 = FiniteWPath::id_path(&p0)?;

    let a0 = vec![3i64, 9i64];
    let f0 = vec![100i64, 200i64, 300i64];
    let mut g0 = BTreeMap::new();
    g0.insert((0usize, 1usize), 41i64);
    g0.insert((1usize, 0usize), 59i64);

    if transport_carrier_readout(&id0, &a0)? != a0
        || transport_res_readout(&id0, &f0)? != f0
        || transport_pair_readout(&id0, &g0)? != g0
    {
        hetero_crossing_failures = ck_add(hetero_crossing_failures, 1, "id transport")?;
    }

    let a_step = transport_carrier_readout(&k12, &transport_carrier_readout(&k01, &a0)?)?;
    let a_comp = transport_carrier_readout(&k02, &a0)?;
    let f_step = transport_res_readout(&k12, &transport_res_readout(&k01, &f0)?)?;
    let f_comp = transport_res_readout(&k02, &f0)?;
    let g_step = transport_pair_readout(&k12, &transport_pair_readout(&k01, &g0)?)?;
    let g_comp = transport_pair_readout(&k02, &g0)?;
    let a_back = transport_carrier_readout(&k01.inv_path()?, &transport_carrier_readout(&k01, &a0)?)?;

    if a_step != a_comp || f_step != f_comp || g_step != g_comp || a_back != a0 {
        hetero_crossing_failures = ck_add(hetero_crossing_failures, 1, "comp/inv transport")?;
    }

    // PresClass quotient descent check on (2, 2) (20 presentations, 8 classes):
    // Invariant reading |Aut(P)| descends uniquely through canonical class representative;
    // coordinate-dependent reading delta[0, 0] fails WPath-invariance and fails descent.
    let all_2_2 = enumerate_lawful_diff_obs(2, 2, ZeroMaskFilter::AllMasks)?;
    let cars_2 = checked_permutations(2)?;
    let ress_2 = checked_permutations(2)?;
    let mut class_reps: Vec<Stage3DiffObs> = Vec::with_capacity(all_2_2.len());
    let mut aut_reading: Vec<i64> = Vec::with_capacity(all_2_2.len());
    let mut raw_cell_reading: Vec<i64> = Vec::with_capacity(all_2_2.len());

    for p in &all_2_2 {
        let mut best = p.clone();
        let mut aut_sz: usize = 0;
        for c in &cars_2 {
            for r in &ress_2 {
                let img = p.image_checked(c, r)?;
                if img == *p {
                    aut_sz = ck_add(aut_sz, 1, "2_2 aut_sz")?;
                }
                if img < best {
                    best = img;
                }
            }
        }
        class_reps.push(best);
        aut_reading.push(ck_i64_from_usize(aut_sz, "aut_reading i64")?);
        raw_cell_reading.push(ck_i64_from_usize(p.cell(0, 0)?, "raw_cell i64")?);
    }

    let factored_aut = descent_check(&class_reps, &aut_reading);
    let factored_raw = descent_check(&class_reps, &raw_cell_reading);
    let pres_class_factorization_verified = match factored_aut {
        Ok(map) => map.len() == 8 && factored_raw.is_err(),
        Err(_) => false,
    };

    Ok(ReadoutDescentReplaySummary {
        small_presentations_checked,
        binary_readout_pairs_checked,
        descending_pairs,
        non_descending_pairs,
        extended_3_2_pairs_checked,
        orbit_descent_mismatches,
        xor_witnesses_verified,
        hetero_crossing_failures,
        pres_class_factorization_verified,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn internal_defense_in_depth_rejects_corrupted_bwd_and_nontransporting_paths() {
        let xor = stage3_xor_obs();
        let k = FiniteWPath::id_path(&xor).expect("valid id_path");
        let mut bad = k.clone();
        bad.car.bwd = vec![0, 0];

        assert!(bad.validate_checked().is_err());
        assert!(wpath2_between(&k, &bad).is_err());
        assert!(wpath2_between(&bad, &bad).is_err());
        assert!(transport_carrier_readout(&bad, &[7, 11]).is_err());
        assert!(bad.inv_path().is_err());
        assert!(bad.comp_path(&k).is_err());

        let mut bad_res = k.clone();
        bad_res.res.bwd = vec![0, 0];
        assert!(wpath2_between(&k, &bad_res).is_err());
        assert!(wpath2_between(&bad_res, &bad_res).is_err());
        assert!(transport_res_readout(&bad_res, &[7, 11]).is_err());

        let flat = Stage3DiffObs::new_checked(2, 2, vec![0, 0, 0, 0], 0b01).expect("flat");
        let non_transport = FiniteWPath {
            src: xor,
            tgt: flat,
            car: FiniteBij::refl(2).expect("refl2"),
            res: FiniteBij::refl(2).expect("refl2"),
        };
        assert!(non_transport.validate_checked().is_err());
        assert!(wpath2_between(&non_transport, &non_transport).is_err());
        assert!(transport_carrier_readout(&non_transport, &[7, 11]).is_err());
    }
}
