//! DER-14400, DER-14401, and DER-14402. Stage 4 finite checks for coherent
//! presentation 2-groupoids and Eckmann-Hilton loop commutativity (`DER-14400`),
//! heterogeneous family path 2-groupoid closures and arrow-relation descent
//! (`DER-14401`, `OWE-31`, `OWE-32`), and the exhaustive `Bool`-graded monoidal
//! `xorPres` associator and strictification census (`DER-14402`, `DER-206`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.CoherentPresentation2Groupoid`
//!   (`fm/lean/Math/WitnessedDifference/CoherentPresentation2Groupoid.lean`)
//! - `WitnessedDifference.RelatedFamily2Groupoid`
//!   (`fm/lean/Math/WitnessedDifference/RelatedFamily2Groupoid.lean`)
//! - `WitnessedDifference.MonoidalAssociatorObstruction`
//!   (`fm/lean/Math/WitnessedDifference/MonoidalAssociatorObstruction.lean`)
//!
//! Legacy source: none. Integers only where finite carrier sizes, indices,
//! modular loop elements, or census counts are checked; zero floats; 100%
//! checked arithmetic and `try_from` conversions returning [`Refused`].

use std::collections::{BTreeMap, BTreeSet};

use crate::spine::information::witnessed_identity_stage3::{
    self, checked_permutations, compose_perm, enumerate_lawful_diff_obs,
    enumerate_unary_presentations, stage3_off_image_obs, stage3_xor_obs, wpath2_between,
    FiniteWPath, FiniteWPath2, Stage3DiffObs, UnaryPresentation, ZeroMaskFilter,
};

/// Typed refusal returned whenever an integer operation overflows, a conversion
/// leaves its target width, a bounded census parameter exceeds its declared cap,
/// a finite model violates representation invariants, or a family arrow equation
/// fails witnessed carrier or readout soundness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow {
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
    CarrierWitnessMismatch {
        equation_idx: usize,
        carrier_point: usize,
        left_img: usize,
        right_img: usize,
    },
    ReadoutWitnessMismatch {
        equation_idx: usize,
        readout_symbol: usize,
        left_img: usize,
        right_img: usize,
    },
    IncompleteCongruenceSearch {
        sample_max_len: usize,
        derivation_max_len: usize,
        upper_bound_classes: usize,
    },
}

impl From<witnessed_identity_stage3::Refused> for Refused {
    fn from(err: witnessed_identity_stage3::Refused) -> Self {
        match err {
            witnessed_identity_stage3::Refused::Overflow { op } => Refused::Overflow { op },
            witnessed_identity_stage3::Refused::DomainBound { param, given, max } => {
                Refused::DomainBound { param, given, max }
            }
            witnessed_identity_stage3::Refused::InvalidModel { reason } => {
                Refused::InvalidModel { reason }
            }
        }
    }
}

/// Checked `usize` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` multiplication with explicit refusal tag.
#[inline(always)]
pub fn ck_mul(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` division with explicit refusal tag.
#[inline(always)]
pub fn ck_div(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` remainder with explicit refusal tag.
#[inline(always)]
pub fn ck_rem(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` exponentiation with explicit refusal tag.
#[inline(always)]
pub fn ck_pow(base: usize, exp: u32, op: &'static str) -> Result<usize, Refused> {
    base.checked_pow(exp).ok_or(Refused::Overflow { op })
}

/// Checked `usize -> u32` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u32(val: usize, op: &'static str) -> Result<u32, Refused> {
    u32::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u32 -> usize` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_usize_from_u32(val: u32, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> u8` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u8_from_usize(val: usize, op: &'static str) -> Result<u8, Refused> {
    u8::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u8 -> usize` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_usize_from_u8(val: u8, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> i64` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i64_from_usize(val: usize, op: &'static str) -> Result<i64, Refused> {
    i64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i64` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` negation with explicit refusal tag.
#[inline(always)]
pub fn ck_neg_i64(a: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_neg().ok_or(Refused::Overflow { op })
}

/// Checked `u32` left shift with explicit refusal tag (rejecting both shift-width
/// overflow and nonzero high-bit truncation).
#[inline(always)]
pub fn ck_shl_u32(val: u32, shift: u32, op: &'static str) -> Result<u32, Refused> {
    if shift >= u32::BITS || (val != 0 && shift > val.leading_zeros()) {
        return Err(Refused::Overflow { op });
    }
    val.checked_shl(shift).ok_or(Refused::Overflow { op })
}

/// Checked `u32` right shift with explicit refusal tag.
#[inline(always)]
pub fn ck_shr_u32(val: u32, shift: u32, op: &'static str) -> Result<u32, Refused> {
    val.checked_shr(shift).ok_or(Refused::Overflow { op })
}

/// Checked modular addition `(a + b) mod modulus` on `0..modulus` (`modulus >= 1`).
#[inline(always)]
pub fn ck_mod_add(a: usize, b: usize, modulus: usize) -> Result<usize, Refused> {
    if modulus == 0 {
        return Err(Refused::Overflow { op: "ck_mod_add zero modulus" });
    }
    if a >= modulus || b >= modulus {
        return Err(Refused::InvalidModel {
            reason: "ck_mod_add residue out of range",
        });
    }
    let sum = ck_add(a, b, "ck_mod_add sum")?;
    ck_rem(sum, modulus, "ck_mod_add rem")
}

/// Checked modular negation `(-a) mod modulus` on `0..modulus` (`modulus >= 1`).
#[inline(always)]
pub fn ck_mod_neg(a: usize, modulus: usize) -> Result<usize, Refused> {
    if modulus == 0 {
        return Err(Refused::Overflow { op: "ck_mod_neg zero modulus" });
    }
    if a >= modulus {
        return Err(Refused::InvalidModel {
            reason: "ck_mod_neg residue out of range",
        });
    }
    if a == 0 {
        Ok(0)
    } else {
        ck_sub(modulus, a, "ck_mod_neg sub")
    }
}

#[inline(always)]
fn slice_ref<'a, T>(xs: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    xs.get(idx).ok_or(Refused::InvalidModel { reason })
}

#[inline(always)]
fn slice_copy<T: Copy>(xs: &[T], idx: usize, reason: &'static str) -> Result<T, Refused> {
    xs.get(idx).copied().ok_or(Refused::InvalidModel { reason })
}

#[inline(always)]
fn set_slot<T>(xs: &mut [T], idx: usize, val: T, reason: &'static str) -> Result<(), Refused> {
    let slot = xs.get_mut(idx).ok_or(Refused::InvalidModel { reason })?;
    *slot = val;
    Ok(())
}

// ============================================================================
// 1. Coherent 2-Groupoid Laws, Pentagon, Triangle & Eckmann-Hilton (`DER-14400`)
// ============================================================================

/// Fixed-capacity stack bijection on `0..size` (`size <= 6`) avoiding heap churn
/// while preserving two-sided `fwd`/`bwd` witnessing and bounds-checked lookups.
/// Fields are private so callers cannot construct non-bijective or mismatched maps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CompactBij {
    size: usize,
    fwd: [usize; 6],
    bwd: [usize; 6],
}

impl CompactBij {
    /// Carrier cardinality `size` (`<= 6`).
    #[inline(always)]
    pub fn size(&self) -> usize {
        self.size
    }

    /// Fixed-capacity forward buffer (`0..size` active, `size..6` zero-padded).
    #[inline(always)]
    pub fn fwd(&self) -> &[usize; 6] {
        &self.fwd
    }

    /// Fixed-capacity inverse buffer (`0..size` active, `size..6` zero-padded).
    #[inline(always)]
    pub fn bwd(&self) -> &[usize; 6] {
        &self.bwd
    }

    /// Validate two-sided bijection laws on `0..size` and zero padding on `size..6`.
    #[inline(always)]
    pub fn validate_checked(&self) -> Result<(), Refused> {
        if self.size > 6 {
            return Err(Refused::DomainBound {
                param: "compact_bij_size",
                given: self.size,
                max: 6,
            });
        }
        let mut i: usize = 0;
        while i < self.size {
            let fi = *self.fwd.get(i).ok_or(Refused::InvalidModel {
                reason: "CompactBij validate fwd",
            })?;
            let bi = *self.bwd.get(i).ok_or(Refused::InvalidModel {
                reason: "CompactBij validate bwd",
            })?;
            if fi >= self.size || bi >= self.size {
                return Err(Refused::InvalidModel {
                    reason: "CompactBij image out of range",
                });
            }
            if *self.bwd.get(fi).ok_or(Refused::InvalidModel {
                reason: "CompactBij validate bwd[fwd[i]]",
            })? != i
                || *self.fwd.get(bi).ok_or(Refused::InvalidModel {
                    reason: "CompactBij validate fwd[bwd[i]]",
                })? != i
            {
                return Err(Refused::InvalidModel {
                    reason: "CompactBij failed two-sided inverse law",
                });
            }
            i = ck_add(i, 1, "CompactBij validate step")?;
        }
        while i < 6 {
            if *self.fwd.get(i).ok_or(Refused::InvalidModel {
                reason: "CompactBij pad fwd",
            })? != 0
                || *self.bwd.get(i).ok_or(Refused::InvalidModel {
                    reason: "CompactBij pad bwd",
                })? != 0
            {
                return Err(Refused::InvalidModel {
                    reason: "CompactBij non-zero padding outside 0..size",
                });
            }
            i = ck_add(i, 1, "CompactBij validate pad step")?;
        }
        Ok(())
    }

    /// Checked constructor from explicit `(size, fwd, bwd)` arrays.
    pub fn from_parts_checked(
        size: usize,
        fwd: [usize; 6],
        bwd: [usize; 6],
    ) -> Result<CompactBij, Refused> {
        let bij = CompactBij { size, fwd, bwd };
        bij.validate_checked()?;
        Ok(bij)
    }

    /// Construct a verified two-sided bijection from a forward permutation slice `fwd_slice`.
    pub fn from_slice(fwd_slice: &[usize]) -> Result<CompactBij, Refused> {
        let size = fwd_slice.len();
        if size > 6 {
            return Err(Refused::DomainBound {
                param: "compact_bij_size",
                given: size,
                max: 6,
            });
        }
        let mut fwd = [0usize; 6];
        let mut bwd = [0usize; 6];
        let mut seen = [false; 6];
        for (i, &j) in fwd_slice.iter().enumerate() {
            if j >= size {
                return Err(Refused::InvalidModel {
                    reason: "CompactBij forward image out of range",
                });
            }
            if slice_copy(&seen, j, "CompactBij seen")? {
                return Err(Refused::InvalidModel {
                    reason: "CompactBij forward slice is not injective",
                });
            }
            set_slot(&mut seen, j, true, "CompactBij mark seen")?;
            set_slot(&mut fwd, i, j, "CompactBij write fwd")?;
            set_slot(&mut bwd, j, i, "CompactBij write bwd")?;
        }
        CompactBij::from_parts_checked(size, fwd, bwd)
    }

    /// Identity bijection on `0..size` (`size <= 6`).
    pub fn refl(size: usize) -> Result<CompactBij, Refused> {
        if size > 6 {
            return Err(Refused::DomainBound {
                param: "compact_bij_size",
                given: size,
                max: 6,
            });
        }
        let mut fwd = [0usize; 6];
        let mut bwd = [0usize; 6];
        for i in 0..size {
            set_slot(&mut fwd, i, i, "CompactBij refl fwd")?;
            set_slot(&mut bwd, i, i, "CompactBij refl bwd")?;
        }
        CompactBij::from_parts_checked(size, fwd, bwd)
    }

    /// Inverse bijection `Bij.symm`.
    #[inline(always)]
    pub fn symm(&self) -> CompactBij {
        CompactBij {
            size: self.size,
            fwd: self.bwd,
            bwd: self.fwd,
        }
    }

    #[inline(always)]
    fn trans_validated(&self, other: &CompactBij) -> Result<CompactBij, Refused> {
        if self.size != other.size || self.size > 6 {
            return Err(Refused::InvalidModel {
                reason: "CompactBij::trans size mismatch",
            });
        }
        let mut fwd = [0usize; 6];
        let mut bwd = [0usize; 6];
        for i in 0..self.size {
            let mid_f = slice_copy(&self.fwd, i, "CompactBij trans self.fwd")?;
            let dst_f = slice_copy(&other.fwd, mid_f, "CompactBij trans other.fwd")?;
            set_slot(&mut fwd, i, dst_f, "CompactBij trans out fwd")?;

            let mid_b = slice_copy(&other.bwd, i, "CompactBij trans other.bwd")?;
            let dst_b = slice_copy(&self.bwd, mid_b, "CompactBij trans self.bwd")?;
            set_slot(&mut bwd, i, dst_b, "CompactBij trans out bwd")?;
        }
        Ok(CompactBij {
            size: self.size,
            fwd,
            bwd,
        })
    }

    /// Composite bijection `Bij.trans` (first `self`, then `other`).
    #[inline(always)]
    pub fn trans(&self, other: &CompactBij) -> Result<CompactBij, Refused> {
        self.validate_checked()?;
        other.validate_checked()?;
        self.trans_validated(other)
    }
}

/// Witnessed 1-cell between object tags `src_tag` and `tgt_tag` carrying explicit
/// two-sided carrier (`car`) and readout (`res`) bijections.
/// Fields are private so 1-cells cannot carry invalid bijections.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CompactWPath {
    src_tag: usize,
    tgt_tag: usize,
    car: CompactBij,
    res: CompactBij,
}

impl CompactWPath {
    /// Source object tag.
    #[inline(always)]
    pub fn src_tag(&self) -> usize {
        self.src_tag
    }

    /// Target object tag.
    #[inline(always)]
    pub fn tgt_tag(&self) -> usize {
        self.tgt_tag
    }

    /// Carrier bijection `car`.
    #[inline(always)]
    pub fn car(&self) -> &CompactBij {
        &self.car
    }

    /// Readout bijection `res`.
    #[inline(always)]
    pub fn res(&self) -> &CompactBij {
        &self.res
    }

    /// Validate both embedded bijections (`car` and `res`).
    pub fn validate_checked(&self) -> Result<(), Refused> {
        self.car.validate_checked()?;
        self.res.validate_checked()?;
        Ok(())
    }

    /// Checked constructor from `(src_tag, tgt_tag, car, res)`.
    pub fn new_checked(
        src_tag: usize,
        tgt_tag: usize,
        car: CompactBij,
        res: CompactBij,
    ) -> Result<CompactWPath, Refused> {
        let cell = CompactWPath {
            src_tag,
            tgt_tag,
            car,
            res,
        };
        cell.validate_checked()?;
        Ok(cell)
    }

    /// Identity 1-cell on object `obj_tag` with carrier size `n` and readout size `m`.
    pub fn id_cell(obj_tag: usize, n: usize, m: usize) -> Result<CompactWPath, Refused> {
        CompactWPath::new_checked(obj_tag, obj_tag, CompactBij::refl(n)?, CompactBij::refl(m)?)
    }

    /// Inverse 1-cell (`invPath`).
    #[inline(always)]
    pub fn inv_cell(&self) -> CompactWPath {
        CompactWPath {
            src_tag: self.tgt_tag,
            tgt_tag: self.src_tag,
            car: self.car.symm(),
            res: self.res.symm(),
        }
    }

    /// Composite 1-cell (`compPath`: first `self`, then `other`).
    #[inline(always)]
    pub fn comp_cell(&self, other: &CompactWPath) -> Result<CompactWPath, Refused> {
        self.validate_checked()?;
        other.validate_checked()?;
        if self.tgt_tag != other.src_tag {
            return Err(Refused::InvalidModel {
                reason: "CompactWPath::comp_cell endpoint mismatch",
            });
        }
        CompactWPath::new_checked(
            self.src_tag,
            other.tgt_tag,
            self.car.trans(&other.car)?,
            self.res.trans(&other.res)?,
        )
    }
}

/// Witnessed 2-cell `WPath2 K L` between parallel `CompactWPath` 1-cells.
/// Fields are private so nonparallel or non-homotopic 2-cells cannot be forged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactWPath2 {
    left: CompactWPath,
    right: CompactWPath,
    car_htpy: [usize; 6],
    res_htpy: [usize; 6],
}

impl CompactWPath2 {
    /// Left 1-cell endpoint `K`.
    #[inline(always)]
    pub fn left(&self) -> &CompactWPath {
        &self.left
    }

    /// Right 1-cell endpoint `L`.
    #[inline(always)]
    pub fn right(&self) -> &CompactWPath {
        &self.right
    }

    /// Carrier homotopy buffer `K.car.fwd == L.car.fwd`.
    #[inline(always)]
    pub fn car_htpy(&self) -> &[usize; 6] {
        &self.car_htpy
    }

    /// Readout homotopy buffer `K.res.fwd == L.res.fwd`.
    #[inline(always)]
    pub fn res_htpy(&self) -> &[usize; 6] {
        &self.res_htpy
    }

    /// Validate complete 2-cell invariants: valid parallel 1-cell endpoints, matching
    /// carrier/readout sizes, two-sided bijection agreement, and homotopy consistency.
    pub fn validate_checked(&self) -> Result<(), Refused> {
        self.left.validate_checked()?;
        self.right.validate_checked()?;
        if self.left.src_tag != self.right.src_tag
            || self.left.tgt_tag != self.right.tgt_tag
            || self.left.car.size != self.right.car.size
            || self.left.res.size != self.right.res.size
        {
            return Err(Refused::InvalidModel {
                reason: "CompactWPath2 requires parallel 1-cells",
            });
        }
        if self.left.car.fwd != self.right.car.fwd
            || self.left.res.fwd != self.right.res.fwd
            || self.left.car.bwd != self.right.car.bwd
            || self.left.res.bwd != self.right.res.bwd
        {
            return Err(Refused::InvalidModel {
                reason: "CompactWPath2 endpoints are not homotopic",
            });
        }
        if self.car_htpy != self.left.car.fwd || self.res_htpy != self.left.res.fwd {
            return Err(Refused::InvalidModel {
                reason: "CompactWPath2 homotopy values do not match endpoints",
            });
        }
        Ok(())
    }

    /// Checked constructor from explicit `(left, right, car_htpy, res_htpy)`.
    pub fn from_parts_checked(
        left: CompactWPath,
        right: CompactWPath,
        car_htpy: [usize; 6],
        res_htpy: [usize; 6],
    ) -> Result<CompactWPath2, Refused> {
        let cell = CompactWPath2 {
            left,
            right,
            car_htpy,
            res_htpy,
        };
        cell.validate_checked()?;
        Ok(cell)
    }
}

/// Unique witnessed 2-cell between parallel `CompactWPath` 1-cells (`None` when distinct).
#[inline(always)]
pub fn compact_wpath2_between(
    left: &CompactWPath,
    right: &CompactWPath,
) -> Result<Option<CompactWPath2>, Refused> {
    left.validate_checked()?;
    right.validate_checked()?;
    if left.src_tag != right.src_tag
        || left.tgt_tag != right.tgt_tag
        || left.car.size != right.car.size
        || left.res.size != right.res.size
    {
        return Err(Refused::InvalidModel {
            reason: "compact_wpath2_between requires parallel 1-cells",
        });
    }
    if left.car.fwd == right.car.fwd && left.res.fwd == right.res.fwd {
        let cell = CompactWPath2::from_parts_checked(*left, *right, left.car.fwd, left.res.fwd)?;
        Ok(Some(cell))
    } else {
        Ok(None)
    }
}

/// Reflexive 2-cell `id2` (`refl2`).
#[inline(always)]
pub fn compact_refl2(k: &CompactWPath) -> CompactWPath2 {
    CompactWPath2 {
        left: *k,
        right: *k,
        car_htpy: k.car.fwd,
        res_htpy: k.res.fwd,
    }
}

/// Vertical inverse 2-cell `vinv` (`symm2`).
#[inline(always)]
pub fn compact_symm2(alpha: &CompactWPath2) -> CompactWPath2 {
    CompactWPath2 {
        left: alpha.right,
        right: alpha.left,
        car_htpy: alpha.car_htpy,
        res_htpy: alpha.res_htpy,
    }
}

/// Vertical composite 2-cell `vcomp` (`trans2`).
#[inline(always)]
pub fn compact_trans2(
    alpha: &CompactWPath2,
    beta: &CompactWPath2,
) -> Result<CompactWPath2, Refused> {
    alpha.validate_checked()?;
    beta.validate_checked()?;
    if alpha.right != beta.left {
        return Err(Refused::InvalidModel {
            reason: "compact_trans2 middle 1-cell mismatch",
        });
    }
    Ok(CompactWPath2 {
        left: alpha.left,
        right: beta.right,
        car_htpy: alpha.car_htpy,
        res_htpy: alpha.res_htpy,
    })
}

/// Horizontal composite 2-cell `hcomp` (`hcomp2`).
#[inline(always)]
pub fn compact_hcomp2(
    alpha: &CompactWPath2,
    beta: &CompactWPath2,
) -> Result<CompactWPath2, Refused> {
    alpha.validate_checked()?;
    beta.validate_checked()?;
    if alpha.left.tgt_tag != beta.left.src_tag || alpha.right.tgt_tag != beta.right.src_tag {
        return Err(Refused::InvalidModel {
            reason: "CompactWPath::comp_cell endpoint mismatch",
        });
    }
    let comp_left = CompactWPath {
        src_tag: alpha.left.src_tag,
        tgt_tag: beta.left.tgt_tag,
        car: alpha.left.car.trans_validated(&beta.left.car)?,
        res: alpha.left.res.trans_validated(&beta.left.res)?,
    };
    let comp_right = CompactWPath {
        src_tag: alpha.right.src_tag,
        tgt_tag: beta.right.tgt_tag,
        car: alpha.right.car.trans_validated(&beta.right.car)?,
        res: alpha.right.res.trans_validated(&beta.right.res)?,
    };
    if comp_left.src_tag != comp_right.src_tag
        || comp_left.tgt_tag != comp_right.tgt_tag
        || comp_left.car.fwd != comp_right.car.fwd
        || comp_left.res.fwd != comp_right.res.fwd
    {
        return Err(Refused::InvalidModel {
            reason: "compact_hcomp2 produced non-homotopic composite",
        });
    }
    Ok(CompactWPath2 {
        left: comp_left,
        right: comp_right,
        car_htpy: comp_left.car.fwd,
        res_htpy: comp_left.res.fwd,
    })
}

/// Left whiskering `whiskerL f beta := hcomp2 (refl2 f) beta`.
#[inline(always)]
pub fn compact_whisker_left(
    f: &CompactWPath,
    beta: &CompactWPath2,
) -> Result<CompactWPath2, Refused> {
    compact_hcomp2(&compact_refl2(f), beta)
}

/// Right whiskering `whiskerR alpha g := hcomp2 alpha (refl2 g)`.
#[inline(always)]
pub fn compact_whisker_right(
    alpha: &CompactWPath2,
    g: &CompactWPath,
) -> Result<CompactWPath2, Refused> {
    compact_hcomp2(alpha, &compact_refl2(g))
}

/// Witnessed associator 2-cell `assoc2 f g h : ((f ∘ g) ∘ h) => (f ∘ (g ∘ h))`.
#[inline(always)]
pub fn compact_assoc2(
    f: &CompactWPath,
    g: &CompactWPath,
    h: &CompactWPath,
) -> Result<CompactWPath2, Refused> {
    f.validate_checked()?;
    g.validate_checked()?;
    h.validate_checked()?;
    let lhs = f.comp_cell(g)?.comp_cell(h)?;
    let rhs = f.comp_cell(&g.comp_cell(h)?)?;
    compact_wpath2_between(&lhs, &rhs)?.ok_or(Refused::InvalidModel {
        reason: "compact_assoc2 endpoints failed homotopy check",
    })
}

/// Witnessed left unitor 2-cell `lunitor2 f : (id1 ∘ f) => f`.
#[inline(always)]
pub fn compact_lunitor2(f: &CompactWPath) -> Result<CompactWPath2, Refused> {
    f.validate_checked()?;
    let id_src = CompactWPath::id_cell(f.src_tag, f.car.size, f.res.size)?;
    let lhs = id_src.comp_cell(f)?;
    compact_wpath2_between(&lhs, f)?.ok_or(Refused::InvalidModel {
        reason: "compact_lunitor2 failed homotopy check",
    })
}

/// Witnessed right unitor 2-cell `runitor2 f : (f ∘ id1) => f`.
#[inline(always)]
pub fn compact_runitor2(f: &CompactWPath) -> Result<CompactWPath2, Refused> {
    f.validate_checked()?;
    let id_tgt = CompactWPath::id_cell(f.tgt_tag, f.car.size, f.res.size)?;
    let lhs = f.comp_cell(&id_tgt)?;
    compact_wpath2_between(&lhs, f)?.ok_or(Refused::InvalidModel {
        reason: "compact_runitor2 failed homotopy check",
    })
}

/// Exact coherence check counts accumulated across canonical isomorphism-class
/// representatives of a presentation census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PresentationCoherenceCensusSummary {
    pub bounds_checked: usize,
    pub total_presentations: usize,
    pub canonical_classes_checked: usize,
    pub total_automorphisms: usize,
    pub pentagon_quadruples_checked: usize,
    pub triangle_pairs_checked: usize,
    pub whiskering_pairs_checked: usize,
    pub interchange_pairs_checked: usize,
    pub eckmann_hilton_loops_checked: usize,
    pub failures: usize,
}

/// Verify Mac Lane's pentagon on all `|Aut|^4` 4-tuples, Mac Lane's triangle on all
/// `|Aut|^2` pairs, horizontal whiskering & interchange on all `|Aut|^2` pairs, and
/// Eckmann-Hilton on `id1` 2-loops for a single automorphism group `auts`.
pub fn check_aut_group_coherence(
    auts: &[CompactWPath],
    n: usize,
    m: usize,
) -> Result<(usize, usize, usize, usize, usize, usize), Refused> {
    let k = auts.len();
    if k == 0 {
        return Err(Refused::InvalidModel {
            reason: "check_aut_group_coherence saw empty Aut(P)",
        });
    }
    let id_cell = CompactWPath::id_cell(0, n, m)?;
    for f in auts {
        f.validate_checked()?;
        if f.src_tag != 0 || f.tgt_tag != 0 || f.car.size != n || f.res.size != m {
            return Err(Refused::InvalidModel {
                reason: "Aut(P) element has wrong object tag or carrier/readout size",
            });
        }
    }
    for pair in auts.windows(2) {
        let a = slice_ref(pair, 0, "Aut(P) window 0")?;
        let b = slice_ref(pair, 1, "Aut(P) window 1")?;
        if a >= b {
            return Err(Refused::InvalidModel {
                reason: "Aut(P) slice must be strictly sorted without duplicates",
            });
        }
    }
    if auts.binary_search(&id_cell).is_err() {
        return Err(Refused::InvalidModel {
            reason: "Aut(P) does not contain identity 1-path",
        });
    }
    for f in auts {
        let inv = f.inv_cell();
        inv.validate_checked()?;
        if auts.binary_search(&inv).is_err() {
            return Err(Refused::InvalidModel {
                reason: "Aut(P) not closed under 1-path inverse",
            });
        }
    }
    let mut failures: usize = 0;

    // 1. Check Eckmann-Hilton and unitor agreement at `id1`.
    let lu_id = compact_lunitor2(&id_cell)?;
    let ru_id = compact_runitor2(&id_cell)?;
    let id2_loop = compact_refl2(&id_cell);
    let eh_hc = compact_hcomp2(&id2_loop, &id2_loop)?;
    let eh_vc = compact_trans2(&id2_loop, &id2_loop)?;
    if lu_id != ru_id || eh_hc != eh_vc || compact_symm2(&id2_loop) != id2_loop {
        failures = ck_add(failures, 1, "eh_id_failure")?;
    }
    let eckmann_hilton_loops_checked: usize = 1;

    // 2. Precompute verified 1-cell composition table `comp_tbl[a][b]` and check
    //    Mac Lane's triangle, whiskering exchange, and interchange on all `k^2` pairs.
    let mut comp_tbl: Vec<Vec<CompactWPath>> = Vec::with_capacity(k);
    let mut triangle_pairs_checked: usize = 0;
    let mut whiskering_pairs_checked: usize = 0;
    let mut interchange_pairs_checked: usize = 0;

    for f in auts {
        let mut row = Vec::with_capacity(k);
        let ru_f = compact_runitor2(f)?;
        let lu_f = compact_lunitor2(f)?;
        let inv_lu_f = compact_symm2(&lu_f);
        for g in auts {
            let fg = f.comp_cell(g)?;
            row.push(fg);

            // Mac Lane's triangle:
            // whiskerR (runitor f) g == vcomp (assoc f id1 g) (whiskerL f (lunitor g))
            let lu_g = compact_lunitor2(g)?;
            let tri_lhs = compact_whisker_right(&ru_f, g)?;
            let assoc_f_id_g = compact_assoc2(f, &id_cell, g)?;
            let wl_f_lug = compact_whisker_left(f, &lu_g)?;
            let tri_rhs = compact_trans2(&assoc_f_id_g, &wl_f_lug)?;
            if tri_lhs != tri_rhs {
                failures = ck_add(failures, 1, "triangle_failure")?;
            }
            triangle_pairs_checked = ck_add(triangle_pairs_checked, 1, "triangle_pairs_checked")?;

            // Whiskering decomposition & exchange:
            // alpha = lu_f : id∘f => f, beta = lu_g : id∘g => g
            let hc_ab = compact_hcomp2(&lu_f, &lu_g)?;
            let wr_then_wl = compact_trans2(
                &compact_whisker_right(&lu_f, &lu_g.left)?,
                &compact_whisker_left(&lu_f.right, &lu_g)?,
            )?;
            let wl_then_wr = compact_trans2(
                &compact_whisker_left(&lu_f.left, &lu_g)?,
                &compact_whisker_right(&lu_f, &lu_g.right)?,
            )?;
            if hc_ab != wr_then_wl || wr_then_wl != wl_then_wr {
                failures = ck_add(failures, 1, "whiskering_failure")?;
            }
            whiskering_pairs_checked =
                ck_add(whiskering_pairs_checked, 1, "whiskering_pairs_checked")?;

            // Horizontal-vertical interchange:
            // alpha1 = lu_f : id∘f => f, alpha2 = symm2(ru_f) : f => f∘id
            // beta1  = inv_lu_g? Use inv_lu_g : g => id∘g, beta2 = lu_g : id∘g => g
            let alpha2 = compact_symm2(&ru_f);
            let beta1 = compact_symm2(&lu_g);
            let inter_lhs = compact_trans2(
                &compact_hcomp2(&lu_f, &beta1)?,
                &compact_hcomp2(&alpha2, &lu_g)?,
            )?;
            let inter_rhs = compact_hcomp2(
                &compact_trans2(&lu_f, &alpha2)?,
                &compact_trans2(&beta1, &lu_g)?,
            )?;
            let unit_round = compact_trans2(&inv_lu_f, &lu_f)?;
            if inter_lhs != inter_rhs || unit_round != compact_refl2(f) {
                failures = ck_add(failures, 1, "interchange_failure")?;
            }
            interchange_pairs_checked =
                ck_add(interchange_pairs_checked, 1, "interchange_pairs_checked")?;
        }
        comp_tbl.push(row);
    }

    // 3. Precompute verified associator 2-cells `assoc_tbl[a][b][c]` (`k^3` triples)
    //    and check Mac Lane's pentagon on ALL `k^4` composable 4-tuples `(f, g, h, l)`:
    //    top_route: whiskerR(assoc(f,g,h), l) ; assoc(f, g∘h, l) ; whiskerL(f, assoc(g,h,l))
    //    bot_route: assoc(f∘g, h, l) ; assoc(f, g, h∘l)
    let mut assoc_tbl: Vec<Vec<Vec<CompactWPath2>>> = Vec::with_capacity(k);
    for a_idx in 0..k {
        let f = slice_ref(auts, a_idx, "assoc_tbl f")?;
        let mut plane = Vec::with_capacity(k);
        for b_idx in 0..k {
            let g = slice_ref(auts, b_idx, "assoc_tbl g")?;
            let mut line = Vec::with_capacity(k);
            for c_idx in 0..k {
                let h = slice_ref(auts, c_idx, "assoc_tbl h")?;
                line.push(compact_assoc2(f, g, h)?);
            }
            plane.push(line);
        }
        assoc_tbl.push(plane);
    }

    // Locate the group index `comp_idx[a][b]` in `0..k` for every composite `comp_tbl[a][b]`.
    let mut comp_idx: Vec<Vec<usize>> = Vec::with_capacity(k);
    for a_idx in 0..k {
        let row_paths = slice_ref(&comp_tbl, a_idx, "comp_idx row")?;
        let mut idx_row = Vec::with_capacity(k);
        for b_idx in 0..k {
            let prod = slice_ref(row_paths, b_idx, "comp_idx prod")?;
            let pos = auts.binary_search(prod).map_err(|_| Refused::InvalidModel {
                reason: "Aut(P) not closed under 1-path composition",
            })?;
            idx_row.push(pos);
        }
        comp_idx.push(idx_row);
    }

    let mut pentagon_quadruples_checked: usize = 0;
    for f_idx in 0..k {
        let f = slice_ref(auts, f_idx, "pentagon f")?;
        let f_comp_row = slice_ref(&comp_idx, f_idx, "pentagon f_comp_row")?;
        let f_assoc_plane = slice_ref(&assoc_tbl, f_idx, "pentagon f_assoc_plane")?;
        for g_idx in 0..k {
            let fg_idx = slice_copy(f_comp_row, g_idx, "pentagon fg_idx")?;
            let fg_assoc_plane = slice_ref(&assoc_tbl, fg_idx, "pentagon fg_assoc_plane")?;
            let fg_assoc_fg = slice_ref(f_assoc_plane, g_idx, "pentagon fg_assoc_fg")?;
            let g_comp_row = slice_ref(&comp_idx, g_idx, "pentagon g_comp_row")?;
            let g_assoc_plane = slice_ref(&assoc_tbl, g_idx, "pentagon g_assoc_plane")?;
            for h_idx in 0..k {
                let gh_idx = slice_copy(g_comp_row, h_idx, "pentagon gh_idx")?;
                let assoc_fgh = slice_ref(fg_assoc_fg, h_idx, "pentagon assoc_fgh")?;
                let f_gh_line = slice_ref(f_assoc_plane, gh_idx, "pentagon f_gh_line")?;
                let fg_h_line = slice_ref(fg_assoc_plane, h_idx, "pentagon fg_h_line")?;
                let g_h_line = slice_ref(g_assoc_plane, h_idx, "pentagon g_h_line")?;
                let h_comp_row = slice_ref(&comp_idx, h_idx, "pentagon h_comp_row")?;

                for l_idx in 0..k {
                    let l = slice_ref(auts, l_idx, "pentagon l")?;
                    let hl_idx = slice_copy(h_comp_row, l_idx, "pentagon hl_idx")?;

                    let top_1 = compact_whisker_right(assoc_fgh, l)?;
                    let top_2 = slice_ref(f_gh_line, l_idx, "pentagon assoc(f,gh,l)")?;
                    let assoc_ghl = slice_ref(g_h_line, l_idx, "pentagon assoc(g,h,l)")?;
                    let top_3 = compact_whisker_left(f, assoc_ghl)?;
                    let top_23 = compact_trans2(top_2, &top_3)?;
                    let top_route = compact_trans2(&top_1, &top_23)?;

                    let bot_1 = slice_ref(fg_h_line, l_idx, "pentagon assoc(fg,h,l)")?;
                    let bot_2 = slice_ref(fg_assoc_fg, hl_idx, "pentagon assoc(f,g,hl)")?;
                    let bot_route = compact_trans2(bot_1, bot_2)?;

                    if top_route != bot_route {
                        failures = ck_add(failures, 1, "pentagon_failure")?;
                    }
                    pentagon_quadruples_checked =
                        ck_add(pentagon_quadruples_checked, 1, "pentagon_quadruples")?;
                }
            }
        }
    }

    Ok((
        pentagon_quadruples_checked,
        triangle_pairs_checked,
        whiskering_pairs_checked,
        interchange_pairs_checked,
        eckmann_hilton_loops_checked,
        failures,
    ))
}

/// Exhaustively check Mac Lane's pentagon, triangle, whiskering, interchange, and
/// Eckmann-Hilton across all canonical isomorphism-class representatives of the
/// Stage 3 `DiffObs` census on `(1,1)..(3,3)`, `(4,1)`, `(4,2)` (`2,311` classes,
/// `88,155` presentations).
pub fn run_diff_obs_2groupoid_coherence_census(
) -> Result<PresentationCoherenceCensusSummary, Refused> {
    let bounds: [(usize, usize); 11] = [
        (1, 1),
        (1, 2),
        (1, 3),
        (2, 1),
        (2, 2),
        (2, 3),
        (3, 1),
        (3, 2),
        (3, 3),
        (4, 1),
        (4, 2),
    ];

    let mut total_presentations: usize = 0;
    let mut canonical_classes_checked: usize = 0;
    let mut total_automorphisms: usize = 0;
    let mut pentagon_quadruples_checked: usize = 0;
    let mut triangle_pairs_checked: usize = 0;
    let mut whiskering_pairs_checked: usize = 0;
    let mut interchange_pairs_checked: usize = 0;
    let mut eckmann_hilton_loops_checked: usize = 0;
    let mut failures: usize = 0;

    for (n, m) in bounds {
        let all = enumerate_lawful_diff_obs(n, m, ZeroMaskFilter::AllMasks)?;
        let cars = checked_permutations(n)?;
        let ress = checked_permutations(m)?;
        total_presentations = ck_add(total_presentations, all.len(), "diff_obs total_pres")?;

        let mut visited = vec![false; all.len()];
        for idx in 0..all.len() {
            if slice_copy(&visited, idx, "diff_obs visited")? {
                continue;
            }
            let rep = slice_ref(&all, idx, "diff_obs rep")?;
            let mut auts: Vec<CompactWPath> = Vec::new();
            for car in &cars {
                for res in &ress {
                    let img = rep.image_checked(car, res)?;
                    if img == *rep {
                        auts.push(CompactWPath {
                            src_tag: 0,
                            tgt_tag: 0,
                            car: CompactBij::from_slice(car)?,
                            res: CompactBij::from_slice(res)?,
                        });
                    }
                    let pos = all.binary_search(&img).map_err(|_| Refused::InvalidModel {
                        reason: "DiffObs orbit member missing from enumerated list",
                    })?;
                    set_slot(&mut visited, pos, true, "diff_obs mark orbit")?;
                }
            }
            auts.sort();
            canonical_classes_checked =
                ck_add(canonical_classes_checked, 1, "diff_obs classes")?;
            total_automorphisms = ck_add(total_automorphisms, auts.len(), "diff_obs auts")?;

            let (p4, t2, w2, i2, eh, fl) = check_aut_group_coherence(&auts, n, m)?;
            pentagon_quadruples_checked =
                ck_add(pentagon_quadruples_checked, p4, "diff_obs pentagon")?;
            triangle_pairs_checked =
                ck_add(triangle_pairs_checked, t2, "diff_obs triangle")?;
            whiskering_pairs_checked =
                ck_add(whiskering_pairs_checked, w2, "diff_obs whiskering")?;
            interchange_pairs_checked =
                ck_add(interchange_pairs_checked, i2, "diff_obs interchange")?;
            eckmann_hilton_loops_checked =
                ck_add(eckmann_hilton_loops_checked, eh, "diff_obs eh")?;
            failures = ck_add(failures, fl, "diff_obs failures")?;
        }
    }

    Ok(PresentationCoherenceCensusSummary {
        bounds_checked: bounds.len(),
        total_presentations,
        canonical_classes_checked,
        total_automorphisms,
        pentagon_quadruples_checked,
        triangle_pairs_checked,
        whiskering_pairs_checked,
        interchange_pairs_checked,
        eckmann_hilton_loops_checked,
        failures,
    })
}

/// Exhaustively check Mac Lane's pentagon, triangle, whiskering, interchange, and
/// Eckmann-Hilton across all canonical isomorphism-class representatives of the
/// Stage 3 unary `OmegaCodex.Presentation` census on `(1,1)..(4,3)` (`26,122`
/// presentations; supports both `joint_car_res` (`399` classes) and `carrier_only`
/// (`1,471` classes)).
pub fn run_unary_presentation_2groupoid_coherence_census(
    carrier_only: bool,
) -> Result<PresentationCoherenceCensusSummary, Refused> {
    let mut bounds_checked: usize = 0;
    let mut total_presentations: usize = 0;
    let mut canonical_classes_checked: usize = 0;
    let mut total_automorphisms: usize = 0;
    let mut pentagon_quadruples_checked: usize = 0;
    let mut triangle_pairs_checked: usize = 0;
    let mut whiskering_pairs_checked: usize = 0;
    let mut interchange_pairs_checked: usize = 0;
    let mut eckmann_hilton_loops_checked: usize = 0;
    let mut failures: usize = 0;

    for n in 1..=4 {
        let cars = checked_permutations(n)?;
        for m in 1..=3 {
            bounds_checked = ck_add(bounds_checked, 1, "unary bounds_checked")?;
            let all: Vec<UnaryPresentation> = enumerate_unary_presentations(n, m)?;
            let ress = if carrier_only {
                let mut id_r = Vec::with_capacity(m);
                for r_idx in 0..m {
                    id_r.push(r_idx);
                }
                vec![id_r]
            } else {
                checked_permutations(m)?
            };
            total_presentations =
                ck_add(total_presentations, all.len(), "unary total_pres")?;

            let mut visited = vec![false; all.len()];
            for idx in 0..all.len() {
                if slice_copy(&visited, idx, "unary visited")? {
                    continue;
                }
                let rep = slice_ref(&all, idx, "unary rep")?;
                let mut auts: Vec<CompactWPath> = Vec::new();
                for car in &cars {
                    for res in &ress {
                        let img = rep.image_checked(car, res)?;
                        if img == *rep {
                            auts.push(CompactWPath {
                                src_tag: 0,
                                tgt_tag: 0,
                                car: CompactBij::from_slice(car)?,
                                res: CompactBij::from_slice(res)?,
                            });
                        }
                        let pos = all.binary_search(&img).map_err(|_| Refused::InvalidModel {
                            reason: "UnaryPresentation orbit member missing",
                        })?;
                        set_slot(&mut visited, pos, true, "unary mark orbit")?;
                    }
                }
                auts.sort();
                canonical_classes_checked =
                    ck_add(canonical_classes_checked, 1, "unary classes")?;
                total_automorphisms = ck_add(total_automorphisms, auts.len(), "unary auts")?;

                let (p4, t2, w2, i2, eh, fl) = check_aut_group_coherence(&auts, n, m)?;
                pentagon_quadruples_checked =
                    ck_add(pentagon_quadruples_checked, p4, "unary pentagon")?;
                triangle_pairs_checked =
                    ck_add(triangle_pairs_checked, t2, "unary triangle")?;
                whiskering_pairs_checked =
                    ck_add(whiskering_pairs_checked, w2, "unary whiskering")?;
                interchange_pairs_checked =
                    ck_add(interchange_pairs_checked, i2, "unary interchange")?;
                eckmann_hilton_loops_checked =
                    ck_add(eckmann_hilton_loops_checked, eh, "unary eh")?;
                failures = ck_add(failures, fl, "unary failures")?;
            }
        }
    }

    Ok(PresentationCoherenceCensusSummary {
        bounds_checked,
        total_presentations,
        canonical_classes_checked,
        total_automorphisms,
        pentagon_quadruples_checked,
        triangle_pairs_checked,
        whiskering_pairs_checked,
        interchange_pairs_checked,
        eckmann_hilton_loops_checked,
        failures,
    })
}

/// Multi-object composable 4-step chain check across 5 distinct `DiffObs` presentations
/// `P0 -> P1 -> P2 -> P3 -> P4` in `(2, 3)` (`|Aut| = 2`, so `2^4 = 16` heterogeneous
/// 4-tuples and `2^2 = 4` triangle pairs per middle vertex).
pub fn check_multi_object_pentagon_and_triangle() -> Result<(usize, usize, usize), Refused> {
    let p0 = Stage3DiffObs::new_checked(2, 3, vec![0, 1, 1, 0], 0b001)?;
    let p1 = p0.image_checked(&[1, 0], &[1, 0, 2])?;
    let p2 = p0.image_checked(&[0, 1], &[2, 1, 0])?;
    let p3 = p0.image_checked(&[0, 1], &[0, 2, 1])?;
    let p4 = p0.image_checked(&[1, 0], &[2, 0, 1])?;
    let objs = [p0, p1, p2, p3, p4];

    let cars = checked_permutations(2)?;
    let ress = checked_permutations(3)?;
    let mut step_homs: Vec<Vec<CompactWPath>> = Vec::with_capacity(4);
    for step_idx in 0..4 {
        let next_idx = ck_add(step_idx, 1, "multi_object next_idx")?;
        let src_p = slice_ref(&objs, step_idx, "multi_object src_p")?;
        let tgt_p = slice_ref(&objs, next_idx, "multi_object tgt_p")?;
        if src_p == tgt_p {
            return Err(Refused::InvalidModel {
                reason: "multi-object chain endpoints must be distinct presentations",
            });
        }
        let mut hom = Vec::new();
        for c in &cars {
            for r in &ress {
                if src_p.image_checked(c, r)? == *tgt_p {
                    // Validate via full FiniteWPath as well.
                    let _full =
                        FiniteWPath::new_checked(src_p.clone(), tgt_p.clone(), c.clone(), r.clone())?;
                    hom.push(CompactWPath {
                        src_tag: step_idx,
                        tgt_tag: next_idx,
                        car: CompactBij::from_slice(c)?,
                        res: CompactBij::from_slice(r)?,
                    });
                }
            }
        }
        step_homs.push(hom);
    }

    let h01 = slice_ref(&step_homs, 0, "h01")?;
    let h12 = slice_ref(&step_homs, 1, "h12")?;
    let h23 = slice_ref(&step_homs, 2, "h23")?;
    let h34 = slice_ref(&step_homs, 3, "h34")?;

    let mut pentagons: usize = 0;
    let mut triangles: usize = 0;
    let mut failures: usize = 0;

    let id_p1 = CompactWPath::id_cell(1, 2, 3)?;
    for f in h01 {
        let ru_f = compact_runitor2(f)?;
        for g in h12 {
            let lu_g = compact_lunitor2(g)?;
            let tri_l = compact_whisker_right(&ru_f, g)?;
            let tri_r =
                compact_trans2(&compact_assoc2(f, &id_p1, g)?, &compact_whisker_left(f, &lu_g)?)?;
            if tri_l != tri_r {
                failures = ck_add(failures, 1, "multi_object triangle failure")?;
            }
            triangles = ck_add(triangles, 1, "multi_object triangles")?;

            let fg = f.comp_cell(g)?;
            for h in h23 {
                let gh = g.comp_cell(h)?;
                let assoc_fgh = compact_assoc2(f, g, h)?;
                for l in h34 {
                    let hl = h.comp_cell(l)?;
                    let top = compact_trans2(
                        &compact_whisker_right(&assoc_fgh, l)?,
                        &compact_trans2(
                            &compact_assoc2(f, &gh, l)?,
                            &compact_whisker_left(f, &compact_assoc2(g, h, l)?)?,
                        )?,
                    )?;
                    let bot = compact_trans2(
                        &compact_assoc2(&fg, h, l)?,
                        &compact_assoc2(f, g, &hl)?,
                    )?;
                    if top != bot {
                        failures = ck_add(failures, 1, "multi_object pentagon failure")?;
                    }
                    pentagons = ck_add(pentagons, 1, "multi_object pentagons")?;
                }
            }
        }
    }

    Ok((pentagons, triangles, failures))
}

/// Summary of the finite `Z/m` (`m = 2..=6`) and bounded `Int` (`[-3, 3]`) 2-loop
/// Eckmann-Hilton bigroupoid replay, alongside the non-abelian `S_3` negative control.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EckmannHiltonBigroupoidSummary {
    /// Moduli `m` checked (`2..=6`, `5` moduli).
    pub zm_moduli_checked: usize,
    /// Total `(alpha, beta)` 2-loop pairs checked across `Z/2..=Z/6` (`4+9+16+25+36 = 90`).
    pub zm_loop_pairs_checked: usize,
    /// Total conjugated `(unitor_u, alpha, beta)` triples checked across `Z/2..=Z/6` (`8+27+64+125+216 = 440`).
    pub zm_conjugated_triples_checked: usize,
    /// Total `(alpha1, alpha2, beta1, beta2)` interchange 4-tuples across `Z/2..=Z/6` (`2,274`).
    pub zm_interchange_quadruples_checked: usize,
    /// Failures on `Z/2..=Z/6`.
    pub zm_failures: usize,
    /// Bounded `Int` 2-loop pairs checked on `[-3, 3]` (`49`).
    pub int_loop_pairs_checked: usize,
    /// Bounded `Int` interchange 4-tuples checked on `[-3, 3]` (`2,401`).
    pub int_interchange_quadruples_checked: usize,
    /// Failures on bounded `Int` (`0`).
    pub int_failures: usize,
    /// Non-commuting pairs on `S_3` 2-loops (`24` out of `36`).
    pub s3_noncommuting_pairs: usize,
    /// Interchange failures when `S_3` composition is used as both `vcomp` and `hcomp` (`> 0`).
    pub s3_interchange_failures: usize,
}

/// Replay Eckmann-Hilton on non-0-truncated finite `Z/m` 2-loop bigroupoids (`m = 2..=6`)
/// and bounded `Int` 2-loops (`[-3, 3]`), plus the `S_3` non-abelian negative control.
pub fn run_eckmann_hilton_bigroupoid_census() -> Result<EckmannHiltonBigroupoidSummary, Refused> {
    let mut zm_moduli_checked: usize = 0;
    let mut zm_loop_pairs_checked: usize = 0;
    let mut zm_conjugated_triples_checked: usize = 0;
    let mut zm_interchange_quadruples_checked: usize = 0;
    let mut zm_failures: usize = 0;

    for modulus in 2..=6 {
        zm_moduli_checked = ck_add(zm_moduli_checked, 1, "zm_moduli_checked")?;

        // Distinct non-zero 2-loop witness `1 != 0` in `Z/modulus`.
        let id2: usize = 0;
        let gen2: usize = 1;
        if gen2 == id2 {
            zm_failures = ck_add(zm_failures, 1, "zm trivial loop")?;
        }

        for a in 0..modulus {
            let neg_a = ck_mod_neg(a, modulus)?;
            if ck_mod_add(a, id2, modulus)? != a
                || ck_mod_add(id2, a, modulus)? != a
                || ck_mod_add(a, neg_a, modulus)? != id2
                || ck_mod_add(neg_a, a, modulus)? != id2
            {
                zm_failures = ck_add(zm_failures, 1, "zm groupoid law")?;
            }

            for b in 0..modulus {
                zm_loop_pairs_checked = ck_add(zm_loop_pairs_checked, 1, "zm_loop_pairs")?;
                let vc_ab = ck_mod_add(a, b, modulus)?;
                let vc_ba = ck_mod_add(b, a, modulus)?;
                let wl_b = ck_mod_add(id2, b, modulus)?;
                let wr_a = ck_mod_add(a, id2, modulus)?;
                let hc_ab = ck_mod_add(wr_a, wl_b, modulus)?;
                let hc_ba = ck_mod_add(ck_mod_add(b, id2, modulus)?, ck_mod_add(id2, a, modulus)?, modulus)?;

                if hc_ab != vc_ab || vc_ab != vc_ba || hc_ab != hc_ba {
                    zm_failures = ck_add(zm_failures, 1, "zm eckmann_hilton")?;
                }

                // Also verify Eckmann-Hilton conjugation under every shared unitor `u = lunitor(id1) = runitor(id1)` in `Z/modulus`.
                for u in 0..modulus {
                    zm_conjugated_triples_checked =
                        ck_add(zm_conjugated_triples_checked, 1, "zm_conj_triples")?;
                    let neg_u = ck_mod_neg(u, modulus)?;
                    let conj_hc =
                        ck_mod_add(neg_u, ck_mod_add(hc_ab, u, modulus)?, modulus)?;
                    if conj_hc != vc_ab || conj_hc != vc_ba {
                        zm_failures = ck_add(zm_failures, 1, "zm conjugated eh")?;
                    }
                }

                for c in 0..modulus {
                    for d in 0..modulus {
                        zm_interchange_quadruples_checked =
                            ck_add(zm_interchange_quadruples_checked, 1, "zm_interchange")?;
                        let lhs = ck_mod_add(
                            ck_mod_add(a, c, modulus)?,
                            ck_mod_add(b, d, modulus)?,
                            modulus,
                        )?;
                        let rhs = ck_mod_add(
                            ck_mod_add(a, b, modulus)?,
                            ck_mod_add(c, d, modulus)?,
                            modulus,
                        )?;
                        if lhs != rhs {
                            zm_failures = ck_add(zm_failures, 1, "zm interchange")?;
                        }
                    }
                }
            }
        }
    }

    // Bounded `Int` 2-loop model `[-3, 3]` (`int2Groupoid` in Lean):
    let mut int_loops: Vec<i64> = Vec::with_capacity(7);
    for idx in 0..7usize {
        let idx_i64 = ck_i64_from_usize(idx, "int_loops idx_i64")?;
        int_loops.push(ck_sub_i64(idx_i64, 3, "int_loops shift")?);
    }
    let mut int_loop_pairs_checked: usize = 0;
    let mut int_interchange_quadruples_checked: usize = 0;
    let mut int_failures: usize = 0;

    for &a in &int_loops {
        let neg_a = ck_neg_i64(a, "int neg_a")?;
        if ck_add_i64(a, neg_a, "int right inv")? != 0
            || ck_add_i64(neg_a, a, "int left inv")? != 0
        {
            int_failures = ck_add(int_failures, 1, "int inv")?;
        }
        for &b in &int_loops {
            int_loop_pairs_checked = ck_add(int_loop_pairs_checked, 1, "int_loop_pairs")?;
            let vc_ab = ck_add_i64(a, b, "int vc_ab")?;
            let vc_ba = ck_add_i64(b, a, "int vc_ba")?;
            let hc_ab = ck_add_i64(ck_add_i64(a, 0, "wr_a")?, ck_add_i64(0, b, "wl_b")?, "hc_ab")?;
            if hc_ab != vc_ab || vc_ab != vc_ba {
                int_failures = ck_add(int_failures, 1, "int eh")?;
            }
            for &c in &int_loops {
                for &d in &int_loops {
                    int_interchange_quadruples_checked =
                        ck_add(int_interchange_quadruples_checked, 1, "int_interchange")?;
                    let lhs = ck_add_i64(
                        ck_add_i64(a, c, "int ac")?,
                        ck_add_i64(b, d, "int bd")?,
                        "int lhs",
                    )?;
                    let rhs = ck_add_i64(
                        ck_add_i64(a, b, "int ab")?,
                        ck_add_i64(c, d, "int cd")?,
                        "int rhs",
                    )?;
                    if lhs != rhs {
                        int_failures = ck_add(int_failures, 1, "int interchange")?;
                    }
                }
            }
        }
    }

    // Negative control: non-abelian `S_3` (`6` permutations) used as both `vcomp` and `hcomp`.
    let s3 = checked_permutations(3)?;
    let mut s3_noncommuting_pairs: usize = 0;
    let mut s3_interchange_failures: usize = 0;
    for a in &s3 {
        for b in &s3 {
            let ab = compose_perm(a, b)?;
            let ba = compose_perm(b, a)?;
            if ab != ba {
                s3_noncommuting_pairs =
                    ck_add(s3_noncommuting_pairs, 1, "s3_noncommuting_pairs")?;
            }
            for c in &s3 {
                let ac = compose_perm(a, c)?;
                let cd = c;
                for d in &s3 {
                    let bd = compose_perm(b, d)?;
                    let lhs = compose_perm(&ac, &bd)?;
                    let rhs = compose_perm(&ab, &compose_perm(cd, d)?)?;
                    if lhs != rhs {
                        s3_interchange_failures =
                            ck_add(s3_interchange_failures, 1, "s3_interchange_failures")?;
                    }
                }
            }
        }
    }

    Ok(EckmannHiltonBigroupoidSummary {
        zm_moduli_checked,
        zm_loop_pairs_checked,
        zm_conjugated_triples_checked,
        zm_interchange_quadruples_checked,
        zm_failures,
        int_loop_pairs_checked,
        int_interchange_quadruples_checked,
        int_failures,
        s3_noncommuting_pairs,
        s3_interchange_failures,
    })
}

// ============================================================================
// 2. Related Heterogeneous Family 2-Groupoid Closure Replay (`DER-14401`)
// ============================================================================

/// Carrier-type tag distinguishing heterogeneous object carriers (`OWE-32`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CarrierTypeTag {
    BoolType,
    FinType,
    UnitType,
}

/// Readout-type tag distinguishing heterogeneous object readouts (`OWE-32`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReadoutTypeTag {
    BoolReadout,
    FinReadout,
    BoolPairReadout,
}

/// Object of a finite heterogeneous family `HFamily`, carrying its own carrier tag,
/// readout tag, and lawful `DiffObs` observer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeteroFamilyObj {
    pub car_tag: CarrierTypeTag,
    pub res_tag: ReadoutTypeTag,
    pub obs: Stage3DiffObs,
}

/// Declared arrow in a finite heterogeneous family `HFamily`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredFamilyArrow {
    pub src: usize,
    pub tgt: usize,
    pub iso: FiniteWPath,
}

/// Finite heterogeneous presentation family (`HFamily` in `DER-360` / `DER-14401`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteHFamily {
    pub objects: Vec<HeteroFamilyObj>,
    pub arrows: Vec<DeclaredFamilyArrow>,
}

impl FiniteHFamily {
    /// Construct and validate a finite heterogeneous presentation family.
    pub fn new_checked(
        objects: Vec<HeteroFamilyObj>,
        arrows: Vec<DeclaredFamilyArrow>,
    ) -> Result<FiniteHFamily, Refused> {
        let fam = FiniteHFamily { objects, arrows };
        fam.validate()?;
        Ok(fam)
    }

    /// Validate domain caps, lawful object observers, and valid arrow `FiniteWPath`
    /// isomorphisms matching their declared source/target objects.
    pub fn validate(&self) -> Result<(), Refused> {
        if self.objects.is_empty() || self.objects.len() > 8 {
            return Err(Refused::DomainBound {
                param: "hfamily_objects",
                given: self.objects.len(),
                max: 8,
            });
        }
        if self.arrows.len() > 12 {
            return Err(Refused::DomainBound {
                param: "hfamily_arrows",
                given: self.arrows.len(),
                max: 12,
            });
        }
        for obj in &self.objects {
            if !obj.obs.is_lawful()? {
                return Err(Refused::InvalidModel {
                    reason: "FiniteHFamily object observer is not lawful",
                });
            }
        }
        for arr in &self.arrows {
            arr.iso.validate_checked()?;
            let src_obj = slice_ref(&self.objects, arr.src, "FiniteHFamily arrow src")?;
            let tgt_obj = slice_ref(&self.objects, arr.tgt, "FiniteHFamily arrow tgt")?;
            if *arr.iso.src() != src_obj.obs || *arr.iso.tgt() != tgt_obj.obs {
                return Err(Refused::InvalidModel {
                    reason: "FiniteHFamily arrow iso endpoints do not match declared objects",
                });
            }
        }
        Ok(())
    }

    /// All admissible pairs `NonZeroPair(obs_a)` at object `obj_idx`.
    pub fn nonzero_pairs(&self, obj_idx: usize) -> Result<Vec<(usize, usize)>, Refused> {
        self.validate()?;
        let obj = slice_ref(&self.objects, obj_idx, "nonzero_pairs obj")?;
        let mut pairs = Vec::new();
        for t in 0..obj.obs.n {
            for k in 0..obj.obs.n {
                let sym = obj.obs.cell(t, k)?;
                if !obj.obs.is_zero(sym)? {
                    pairs.push((t, k));
                }
            }
        }
        Ok(pairs)
    }
}

/// Directed step along a declared arrow in `Walk D a b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WalkStep {
    Fwd(usize),
    Bwd(usize),
}

/// Syntactic walk `Walk D src tgt` in a finite heterogeneous family.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FiniteWalk {
    pub src: usize,
    pub tgt: usize,
    pub steps: Vec<WalkStep>,
}

impl FiniteWalk {
    /// Empty walk `Walk.nil a`.
    pub fn nil(family: &FiniteHFamily, obj: usize) -> Result<FiniteWalk, Refused> {
        family.validate()?;
        let _ = slice_ref(&family.objects, obj, "FiniteWalk::nil obj")?;
        Ok(FiniteWalk {
            src: obj,
            tgt: obj,
            steps: Vec::new(),
        })
    }

    /// Single forward arrow walk `Walk.fwd h (Walk.nil tgt)`.
    pub fn one_fwd(family: &FiniteHFamily, arrow_idx: usize) -> Result<FiniteWalk, Refused> {
        family.validate()?;
        let arr = slice_ref(&family.arrows, arrow_idx, "FiniteWalk::one_fwd arrow")?;
        Ok(FiniteWalk {
            src: arr.src,
            tgt: arr.tgt,
            steps: vec![WalkStep::Fwd(arrow_idx)],
        })
    }

    /// Single backward arrow walk `Walk.bwd h (Walk.nil src)`.
    pub fn one_bwd(family: &FiniteHFamily, arrow_idx: usize) -> Result<FiniteWalk, Refused> {
        family.validate()?;
        let arr = slice_ref(&family.arrows, arrow_idx, "FiniteWalk::one_bwd arrow")?;
        Ok(FiniteWalk {
            src: arr.tgt,
            tgt: arr.src,
            steps: vec![WalkStep::Bwd(arrow_idx)],
        })
    }

    /// Walk concatenation `Walk.append`.
    pub fn append(&self, other: &FiniteWalk) -> Result<FiniteWalk, Refused> {
        if self.tgt != other.src {
            return Err(Refused::InvalidModel {
                reason: "FiniteWalk::append endpoint mismatch",
            });
        }
        let cap = ck_add(self.steps.len(), other.steps.len(), "FiniteWalk::append cap")?;
        let mut steps = Vec::with_capacity(cap);
        steps.extend_from_slice(&self.steps);
        steps.extend_from_slice(&other.steps);
        Ok(FiniteWalk {
            src: self.src,
            tgt: other.tgt,
            steps,
        })
    }

    /// Formal inverse walk `Walk.reverse`.
    pub fn reverse(&self) -> Result<FiniteWalk, Refused> {
        let len = self.steps.len();
        let mut steps = Vec::with_capacity(len);
        let mut rem = len;
        while rem > 0 {
            let idx = ck_sub(rem, 1, "FiniteWalk::reverse idx")?;
            let st = slice_copy(&self.steps, idx, "FiniteWalk::reverse step")?;
            let flipped = match st {
                WalkStep::Fwd(a) => WalkStep::Bwd(a),
                WalkStep::Bwd(a) => WalkStep::Fwd(a),
            };
            steps.push(flipped);
            rem = idx;
        }
        Ok(FiniteWalk {
            src: self.tgt,
            tgt: self.src,
            steps,
        })
    }

    /// Interpret `self` as a witnessed 1-path `walkIso : Walk D a b -> WPath (obs a) (obs b)`.
    pub fn walk_iso(&self, family: &FiniteHFamily) -> Result<FiniteWPath, Refused> {
        family.validate()?;
        let src_obj = slice_ref(&family.objects, self.src, "walk_iso src")?;
        let tgt_obj = slice_ref(&family.objects, self.tgt, "walk_iso tgt")?;
        let mut cur_obj = self.src;
        let mut acc = FiniteWPath::id_path(&src_obj.obs)?;
        for &st in &self.steps {
            let (step_src, step_tgt, step_iso) = match st {
                WalkStep::Fwd(a_idx) => {
                    let arr = slice_ref(&family.arrows, a_idx, "walk_iso fwd arrow")?;
                    (arr.src, arr.tgt, arr.iso.clone())
                }
                WalkStep::Bwd(a_idx) => {
                    let arr = slice_ref(&family.arrows, a_idx, "walk_iso bwd arrow")?;
                    (arr.tgt, arr.src, arr.iso.inv_path()?)
                }
            };
            if cur_obj != step_src {
                return Err(Refused::InvalidModel {
                    reason: "walk_iso encountered ill-typed walk step",
                });
            }
            acc = acc.comp_path(&step_iso)?;
            cur_obj = step_tgt;
        }
        if cur_obj != self.tgt || *acc.tgt() != tgt_obj.obs {
            return Err(Refused::InvalidModel {
                reason: "walk_iso target object mismatch",
            });
        }
        Ok(acc)
    }

    /// Confluent free-groupoid normal form cancelling adjacent `Fwd(a);Bwd(a)` and
    /// `Bwd(a);Fwd(a)` inverse pairs after validating walk well-typedness.
    pub fn free_reduce(&self, family: &FiniteHFamily) -> Result<FiniteWalk, Refused> {
        let _ = self.walk_iso(family)?;
        let mut stack: Vec<WalkStep> = Vec::with_capacity(self.steps.len());
        for &st in &self.steps {
            let cancels = match (stack.last().copied(), st) {
                (Some(WalkStep::Fwd(a)), WalkStep::Bwd(b)) => a == b,
                (Some(WalkStep::Bwd(a)), WalkStep::Fwd(b)) => a == b,
                _ => false,
            };
            if cancels {
                let _ = stack.pop();
            } else {
                stack.push(st);
            }
        }
        Ok(FiniteWalk {
            src: self.src,
            tgt: self.tgt,
            steps: stack,
        })
    }

    /// Induced `NonZeroPair` action `p -> (walkIso w).mapPair p`.
    pub fn pair_action_table(
        &self,
        family: &FiniteHFamily,
    ) -> Result<Vec<((usize, usize), (usize, usize))>, Refused> {
        let iso = self.walk_iso(family)?;
        Ok(iso.map_nonzero_pairs()?)
    }
}

/// Supplied equation `u ~ v` between parallel walks in `Walk D a b` (`OWE-31`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WalkEquation {
    pub left: FiniteWalk,
    pub right: FiniteWalk,
}

/// Check `RespectsEquations E` (`DER-360` / `DER-14401`):
/// - Returns one explicit [`FiniteWPath2`] witness per equation when `walkIso u` and
///   `walkIso v` agree on both carrier and readout forward maps.
/// - Refuses with [`Refused::CarrierWitnessMismatch`] on the first carrier point `x`
///   where `(walkIso u).car.fwd[x] != (walkIso v).car.fwd[x]`.
/// - Refuses with [`Refused::ReadoutWitnessMismatch`] when carrier maps agree yet
///   `(walkIso u).res.fwd[r] != (walkIso v).res.fwd[r]`.
pub fn verify_respects_equations(
    family: &FiniteHFamily,
    equations: &[WalkEquation],
) -> Result<Vec<FiniteWPath2>, Refused> {
    family.validate()?;
    let mut witnesses = Vec::with_capacity(equations.len());
    for (eq_idx, eq) in equations.iter().enumerate() {
        if eq.left.src != eq.right.src || eq.left.tgt != eq.right.tgt {
            return Err(Refused::InvalidModel {
                reason: "WalkEquation requires parallel walks sharing src and tgt",
            });
        }
        let iso_l = eq.left.walk_iso(family)?;
        let iso_r = eq.right.walk_iso(family)?;
        for x in 0..iso_l.car().size() {
            let lx = slice_copy(iso_l.car().fwd(), x, "verify_respects_equations lx")?;
            let rx = slice_copy(iso_r.car().fwd(), x, "verify_respects_equations rx")?;
            if lx != rx {
                return Err(Refused::CarrierWitnessMismatch {
                    equation_idx: eq_idx,
                    carrier_point: x,
                    left_img: lx,
                    right_img: rx,
                });
            }
        }
        for r in 0..iso_l.res().size() {
            let lr = slice_copy(iso_l.res().fwd(), r, "verify_respects_equations lr")?;
            let rr = slice_copy(iso_r.res().fwd(), r, "verify_respects_equations rr")?;
            if lr != rr {
                return Err(Refused::ReadoutWitnessMismatch {
                    equation_idx: eq_idx,
                    readout_symbol: r,
                    left_img: lr,
                    right_img: rr,
                });
            }
        }
        let w2 = wpath2_between(&iso_l, &iso_r)?.ok_or(Refused::InvalidModel {
            reason: "verify_respects_equations expected inhabited WPath2",
        })?;
        witnesses.push(w2);
    }
    Ok(witnesses)
}

/// Enumerate all well-typed walks in `family` of step length `0..=max_len` (`max_len <= 4`).
pub fn enumerate_bounded_walks(
    family: &FiniteHFamily,
    max_len: usize,
) -> Result<Vec<FiniteWalk>, Refused> {
    family.validate()?;
    if max_len > 4 {
        return Err(Refused::DomainBound {
            param: "walk_max_len",
            given: max_len,
            max: 4,
        });
    }
    let mut by_len: Vec<Vec<FiniteWalk>> = Vec::with_capacity(ck_add(max_len, 1, "by_len cap")?);
    let mut len0 = Vec::with_capacity(family.objects.len());
    for obj in 0..family.objects.len() {
        len0.push(FiniteWalk::nil(family, obj)?);
    }
    by_len.push(len0);

    let mut one_steps: Vec<FiniteWalk> = Vec::new();
    for a_idx in 0..family.arrows.len() {
        one_steps.push(FiniteWalk::one_fwd(family, a_idx)?);
        one_steps.push(FiniteWalk::one_bwd(family, a_idx)?);
    }

    for cur_len in 0..max_len {
        let prev = slice_ref(&by_len, cur_len, "enumerate_bounded_walks prev")?;
        let mut next = Vec::new();
        for w in prev {
            for step_w in &one_steps {
                if w.tgt == step_w.src {
                    next.push(w.append(step_w)?);
                }
            }
        }
        next.sort();
        next.dedup();
        if next.len() > 4_000 {
            return Err(Refused::DomainBound {
                param: "bounded_walk_count",
                given: next.len(),
                max: 4_000,
            });
        }
        by_len.push(next);
    }

    let mut all = Vec::new();
    for bucket in by_len {
        all.extend(bucket);
    }
    all.sort();
    all.dedup();
    Ok(all)
}

/// Enumerate all natural sections `s : HSec D` satisfying `HIsNatural D s` on the
/// declared arrows of `family`.
pub fn enumerate_natural_sections(
    family: &FiniteHFamily,
) -> Result<Vec<Vec<(usize, usize)>>, Refused> {
    family.validate()?;
    let mut pair_choices: Vec<Vec<(usize, usize)>> = Vec::with_capacity(family.objects.len());
    for obj_idx in 0..family.objects.len() {
        pair_choices.push(family.nonzero_pairs(obj_idx)?);
    }
    if pair_choices.iter().any(|ps| ps.is_empty()) {
        return Ok(Vec::new());
    }

    let mut candidates: Vec<Vec<(usize, usize)>> = vec![Vec::new()];
    for choices in &pair_choices {
        let next_cap = ck_mul(candidates.len(), choices.len(), "natural_sections cap")?;
        if next_cap > 10_000 {
            return Err(Refused::DomainBound {
                param: "section_candidates",
                given: next_cap,
                max: 10_000,
            });
        }
        let mut next = Vec::with_capacity(next_cap);
        for prefix in &candidates {
            for &pair in choices {
                let mut row = prefix.clone();
                row.push(pair);
                next.push(row);
            }
        }
        candidates = next;
    }

    let mut natural = Vec::new();
    for sec in candidates {
        let mut ok = true;
        for arr in &family.arrows {
            let src_pair = slice_copy(&sec, arr.src, "natural_sections src_pair")?;
            let tgt_pair = slice_copy(&sec, arr.tgt, "natural_sections tgt_pair")?;
            let mapped_x = slice_copy(arr.iso.car().fwd(), src_pair.0, "natural_sections fwd.0")?;
            let mapped_y = slice_copy(arr.iso.car().fwd(), src_pair.1, "natural_sections fwd.1")?;
            if (mapped_x, mapped_y) != tgt_pair {
                ok = false;
                break;
            }
        }
        if ok {
            natural.push(sec);
        }
    }
    Ok(natural)
}

fn uf_find(parent: &[usize], mut x: usize) -> Result<usize, Refused> {
    let mut guard: usize = 0;
    while slice_copy(parent, x, "uf_find parent")? != x {
        x = slice_copy(parent, x, "uf_find step")?;
        guard = ck_add(guard, 1, "uf_find guard")?;
        if guard > parent.len() {
            return Err(Refused::InvalidModel {
                reason: "uf_find cycle detected",
            });
        }
    }
    Ok(x)
}

fn uf_union(parent: &mut [usize], a: usize, b: usize) -> Result<bool, Refused> {
    let ra = uf_find(parent, a)?;
    let rb = uf_find(parent, b)?;
    if ra == rb {
        return Ok(false);
    }
    if ra < rb {
        set_slot(parent, rb, ra, "uf_union rb->ra")?;
    } else {
        set_slot(parent, ra, rb, "uf_union ra->rb")?;
    }
    Ok(true)
}

/// Audit receipt produced by [`related_closure_with_bounds`] and [`related_closure_checked`]
/// for a sound `HFamily` + `Equations` once the `RelatedWalk E` quotient on sampled walks
/// is certified exact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelatedClosureAudit {
    pub sample_max_len: usize,
    pub derivation_max_len: usize,
    pub quotient_certified: bool,
    pub sample_class_ids: Vec<usize>,
    pub bounded_walks_count: usize,
    pub congruence_classes_count: usize,
    pub equation_witnesses_count: usize,
    pub natural_sections_declared: usize,
    pub natural_sections_free_closure: usize,
    pub natural_sections_related_closure: usize,
    pub sections_match_across_all_three: bool,
    pub loop_actions_match_across_all_three: bool,
    pub congruence_2groupoid_failures: usize,
    pub walk_iso_descent_failures: usize,
}

fn close_congruence_on_table(
    family: &FiniteHFamily,
    equations: &[WalkEquation],
    walks: &[FiniteWalk],
) -> Result<Vec<usize>, Refused> {
    let n_walks = walks.len();
    let mut parent = Vec::with_capacity(n_walks);
    for idx in 0..n_walks {
        parent.push(idx);
    }

    for eq in equations {
        if let (Ok(li), Ok(ri)) = (walks.binary_search(&eq.left), walks.binary_search(&eq.right)) {
            let _ = uf_union(&mut parent, li, ri)?;
        }
    }
    for w in walks {
        let rev = w.reverse()?;
        let r_inv = w.append(&rev)?;
        let nil_src = FiniteWalk::nil(family, w.src)?;
        if let (Ok(ri), Ok(ni)) = (walks.binary_search(&r_inv), walks.binary_search(&nil_src)) {
            let _ = uf_union(&mut parent, ri, ni)?;
        }
        let l_inv = rev.append(w)?;
        let nil_tgt = FiniteWalk::nil(family, w.tgt)?;
        if let (Ok(li), Ok(nt)) = (walks.binary_search(&l_inv), walks.binary_search(&nil_tgt)) {
            let _ = uf_union(&mut parent, li, nt)?;
        }
    }

    let mut changed = true;
    let mut rounds: usize = 0;
    while changed {
        changed = false;
        rounds = ck_add(rounds, 1, "congruence rounds")?;
        if rounds > ck_add(n_walks, 2, "congruence max rounds")? {
            return Err(Refused::InvalidModel {
                reason: "Congruence closure failed to stabilize",
            });
        }
        for i in 0..n_walks {
            let wi = slice_ref(walks, i, "congruence wi")?;
            let ri_rev = wi.reverse()?;
            let rev_i_opt = walks.binary_search(&ri_rev).ok();
            for j in 0..n_walks {
                if uf_find(&parent, i)? != uf_find(&parent, j)? {
                    continue;
                }
                let wj = slice_ref(walks, j, "congruence wj")?;
                if let (Some(ri_idx), Ok(rj_idx)) = (rev_i_opt, walks.binary_search(&wj.reverse()?))
                {
                    if uf_union(&mut parent, ri_idx, rj_idx)? {
                        changed = true;
                    }
                }
                for k_walk in walks {
                    if wi.tgt == k_walk.src {
                        if let (Ok(ik), Ok(jk)) = (
                            walks.binary_search(&wi.append(k_walk)?),
                            walks.binary_search(&wj.append(k_walk)?),
                        ) {
                            if uf_union(&mut parent, ik, jk)? {
                                changed = true;
                            }
                        }
                    }
                    if k_walk.tgt == wi.src {
                        if let (Ok(ki), Ok(kj)) = (
                            walks.binary_search(&k_walk.append(wi)?),
                            walks.binary_search(&k_walk.append(wj)?),
                        ) {
                            if uf_union(&mut parent, ki, kj)? {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(parent)
}

fn certify_todd_coxeter_groupoid_action(
    family: &FiniteHFamily,
    equations: &[WalkEquation],
    deriv_walks: &[FiniteWalk],
    parent_deriv: &[usize],
    sample_walks: &[FiniteWalk],
    derivation_max_len: usize,
) -> Result<bool, Refused> {
    if derivation_max_len == 0 {
        return Ok(false);
    }
    let mut root_to_cid: BTreeMap<usize, usize> = BTreeMap::new();
    let mut class_min_walk: Vec<FiniteWalk> = Vec::new();
    let mut walk_cid: Vec<usize> = Vec::with_capacity(deriv_walks.len());

    for (idx, w) in deriv_walks.iter().enumerate() {
        let root = uf_find(parent_deriv, idx)?;
        let cid = match root_to_cid.get(&root).copied() {
            Some(c) => {
                let cur_min = slice_ref(&class_min_walk, c, "tc cur_min")?;
                if cur_min.src != w.src || cur_min.tgt != w.tgt {
                    return Ok(false);
                }
                if w.steps.len() < cur_min.steps.len() {
                    set_slot(&mut class_min_walk, c, w.clone(), "tc update min_walk")?;
                }
                c
            }
            None => {
                let c = class_min_walk.len();
                root_to_cid.insert(root, c);
                class_min_walk.push(w.clone());
                c
            }
        };
        walk_cid.push(cid);
    }

    let num_classes = class_min_walk.len();
    for rep in &class_min_walk {
        if rep.steps.len() >= derivation_max_len {
            return Ok(false);
        }
    }

    let n_arrows = family.arrows.len();
    let mut fwd_steps = Vec::with_capacity(n_arrows);
    let mut bwd_steps = Vec::with_capacity(n_arrows);
    for a_idx in 0..n_arrows {
        fwd_steps.push(FiniteWalk::one_fwd(family, a_idx)?);
        bwd_steps.push(FiniteWalk::one_bwd(family, a_idx)?);
    }

    let mut act_fwd: Vec<Vec<Option<usize>>> = vec![vec![None; n_arrows]; num_classes];
    let mut act_bwd: Vec<Vec<Option<usize>>> = vec![vec![None; n_arrows]; num_classes];

    for (cid, rep) in class_min_walk.iter().enumerate() {
        for a_idx in 0..n_arrows {
            let arr = slice_ref(&family.arrows, a_idx, "tc arr")?;
            if rep.tgt == arr.src {
                let ext = rep.append(slice_ref(&fwd_steps, a_idx, "tc fwd_step")?)?;
                let Ok(ext_idx) = deriv_walks.binary_search(&ext) else {
                    return Ok(false);
                };
                let dst_c = slice_copy(&walk_cid, ext_idx, "tc dst fwd")?;
                let row = act_fwd.get_mut(cid).ok_or(Refused::InvalidModel {
                    reason: "tc act_fwd row",
                })?;
                set_slot(row, a_idx, Some(dst_c), "tc set act_fwd")?;
            }
            if rep.tgt == arr.tgt {
                let ext = rep.append(slice_ref(&bwd_steps, a_idx, "tc bwd_step")?)?;
                let Ok(ext_idx) = deriv_walks.binary_search(&ext) else {
                    return Ok(false);
                };
                let dst_c = slice_copy(&walk_cid, ext_idx, "tc dst bwd")?;
                let row = act_bwd.get_mut(cid).ok_or(Refused::InvalidModel {
                    reason: "tc act_bwd row",
                })?;
                set_slot(row, a_idx, Some(dst_c), "tc set act_bwd")?;
            }
        }
    }

    // (A1) Representative independence across all walks of length < derivation_max_len.
    for (idx, u) in deriv_walks.iter().enumerate() {
        if u.steps.len() >= derivation_max_len {
            continue;
        }
        let cu = slice_copy(&walk_cid, idx, "tc a1 cu")?;
        for a_idx in 0..n_arrows {
            let arr = slice_ref(&family.arrows, a_idx, "tc a1 arr")?;
            if u.tgt == arr.src {
                let ext = u.append(slice_ref(&fwd_steps, a_idx, "tc a1 fwd")?)?;
                let Ok(ext_idx) = deriv_walks.binary_search(&ext) else {
                    return Ok(false);
                };
                let expected = slice_copy(slice_ref(&act_fwd, cu, "tc a1 row_f")?, a_idx, "tc a1 f")?;
                if expected != Some(slice_copy(&walk_cid, ext_idx, "tc a1 ext_f")?) {
                    return Ok(false);
                }
            }
            if u.tgt == arr.tgt {
                let ext = u.append(slice_ref(&bwd_steps, a_idx, "tc a1 bwd")?)?;
                let Ok(ext_idx) = deriv_walks.binary_search(&ext) else {
                    return Ok(false);
                };
                let expected = slice_copy(slice_ref(&act_bwd, cu, "tc a1 row_b")?, a_idx, "tc a1 b")?;
                if expected != Some(slice_copy(&walk_cid, ext_idx, "tc a1 ext_b")?) {
                    return Ok(false);
                }
            }
        }
    }

    // (A2) Two-sided step inverse cancellation on all classes.
    for cid in 0..num_classes {
        for a_idx in 0..n_arrows {
            if let Some(d) = slice_copy(slice_ref(&act_fwd, cid, "tc a2 rf")?, a_idx, "tc a2 f")? {
                if slice_copy(slice_ref(&act_bwd, d, "tc a2 rb")?, a_idx, "tc a2 bf")? != Some(cid)
                {
                    return Ok(false);
                }
            }
            if let Some(d) = slice_copy(slice_ref(&act_bwd, cid, "tc a2 rb2")?, a_idx, "tc a2 b")? {
                if slice_copy(slice_ref(&act_fwd, d, "tc a2 rf2")?, a_idx, "tc a2 fb")? != Some(cid)
                {
                    return Ok(false);
                }
            }
        }
    }

    let eval_steps = |start_cid: usize, steps: &[WalkStep]| -> Result<Option<usize>, Refused> {
        let mut cur = start_cid;
        for &st in steps {
            let next_opt = match st {
                WalkStep::Fwd(a_idx) => {
                    slice_copy(slice_ref(&act_fwd, cur, "tc eval rf")?, a_idx, "tc eval f")?
                }
                WalkStep::Bwd(a_idx) => {
                    slice_copy(slice_ref(&act_bwd, cur, "tc eval rb")?, a_idx, "tc eval b")?
                }
            };
            match next_opt {
                Some(nx) => cur = nx,
                None => return Ok(None),
            }
        }
        Ok(Some(cur))
    };

    // (A3) Every supplied equation holds from every composable class in Q.
    for (cid, rep) in class_min_walk.iter().enumerate() {
        for eq in equations {
            if rep.tgt == eq.left.src {
                let lhs_end = eval_steps(cid, &eq.left.steps)?;
                let rhs_end = eval_steps(cid, &eq.right.steps)?;
                if lhs_end.is_none() || lhs_end != rhs_end {
                    return Ok(false);
                }
            }
        }
    }

    // (A4) Sample walks agree with step-action evaluation from [nil_{src}].
    for sw in sample_walks {
        let nil_src = FiniteWalk::nil(family, sw.src)?;
        let Ok(nil_idx) = deriv_walks.binary_search(&nil_src) else {
            return Ok(false);
        };
        let Ok(sw_idx) = deriv_walks.binary_search(sw) else {
            return Ok(false);
        };
        let start_c = slice_copy(&walk_cid, nil_idx, "tc a4 start_c")?;
        let sw_c = slice_copy(&walk_cid, sw_idx, "tc a4 sw_c")?;
        if eval_steps(start_c, &sw.steps)? != Some(sw_c) {
            return Ok(false);
        }
    }

    Ok(true)
}

/// Verify `RespectsEquations E`, enumerate sampled walks up to `sample_max_len`, close
/// `Congruence E` over intermediate walks up to `derivation_max_len`, and certify that
/// the resulting quotient on `sample_walks` is the exact `RelatedWalk E` quotient
/// (returning [`Refused::IncompleteCongruenceSearch`] whenever uncertified).
pub fn related_closure_with_bounds(
    family: &FiniteHFamily,
    equations: &[WalkEquation],
    sample_max_len: usize,
    derivation_max_len: usize,
) -> Result<RelatedClosureAudit, Refused> {
    if sample_max_len > derivation_max_len {
        return Err(Refused::InvalidModel {
            reason: "derivation_max_len must be at least sample_max_len",
        });
    }
    let eq_witnesses = verify_respects_equations(family, equations)?;
    let walks = enumerate_bounded_walks(family, sample_max_len)?;
    let deriv_walks = enumerate_bounded_walks(family, derivation_max_len)?;
    let parent_deriv = close_congruence_on_table(family, equations, &deriv_walks)?;
    let n_walks = walks.len();

    let mut raw_root_to_sample_cid: BTreeMap<usize, usize> = BTreeMap::new();
    let mut sample_rep_idx: Vec<usize> = Vec::new();
    let mut sample_class_ids: Vec<usize> = Vec::with_capacity(n_walks);

    for (s_idx, sw) in walks.iter().enumerate() {
        let d_idx = deriv_walks.binary_search(sw).map_err(|_| Refused::InvalidModel {
            reason: "sample walk missing from derivation walk table",
        })?;
        let d_root = uf_find(&parent_deriv, d_idx)?;
        let scid = match raw_root_to_sample_cid.get(&d_root).copied() {
            Some(c) => c,
            None => {
                let c = sample_rep_idx.len();
                raw_root_to_sample_cid.insert(d_root, c);
                sample_rep_idx.push(s_idx);
                c
            }
        };
        sample_class_ids.push(scid);
    }
    let num_sample_classes = sample_rep_idx.len();

    // Certificate 1: free-groupoid normal-form confluence when all equations hold freely.
    let mut all_eqs_free = true;
    for eq in equations {
        if eq.left.free_reduce(family)? != eq.right.free_reduce(family)? {
            all_eqs_free = false;
            break;
        }
    }
    let cert1_ok = if all_eqs_free {
        let mut reduced = Vec::with_capacity(n_walks);
        for sw in &walks {
            reduced.push(sw.free_reduce(family)?);
        }
        let mut exact_free = true;
        for i in 0..n_walks {
            let ci = slice_copy(&sample_class_ids, i, "cert1 ci")?;
            let ri = slice_ref(&reduced, i, "cert1 ri")?;
            for j in 0..n_walks {
                let cj = slice_copy(&sample_class_ids, j, "cert1 cj")?;
                let rj = slice_ref(&reduced, j, "cert1 rj")?;
                if (ci == cj) != (ri == rj) {
                    exact_free = false;
                    break;
                }
            }
            if !exact_free {
                break;
            }
        }
        exact_free
    } else {
        false
    };

    // Certificate 2: Todd-Coxeter finite groupoid step-action closure on deriv_walks.
    let cert2_ok = if cert1_ok {
        true
    } else {
        certify_todd_coxeter_groupoid_action(
            family,
            equations,
            &deriv_walks,
            &parent_deriv,
            &walks,
            derivation_max_len,
        )?
    };

    if !cert1_ok && !cert2_ok {
        return Err(Refused::IncompleteCongruenceSearch {
            sample_max_len,
            derivation_max_len,
            upper_bound_classes: num_sample_classes,
        });
    }

    // Precompute `walk_iso` for every sampled walk, verify `walkIso_append2` and `walkIso_reverse2`,
    // and check that `walk_iso` is constant (witnessed by `WPath2`) on every certified `RelatedWalk` class!
    let mut walk_isos: Vec<FiniteWPath> = Vec::with_capacity(n_walks);
    for w in &walks {
        walk_isos.push(w.walk_iso(family)?);
    }

    let mut congruence_2groupoid_failures: usize = 0;
    let mut walk_iso_descent_failures: usize = 0;
    let mut class_iso_rep: BTreeMap<usize, FiniteWPath> = BTreeMap::new();

    for (idx, w) in walks.iter().enumerate() {
        let iso_w = slice_ref(&walk_isos, idx, "audit iso_w")?;
        let rev_iso = w.reverse()?.walk_iso(family)?;
        if wpath2_between(&rev_iso, &iso_w.inv_path()?)?.is_none() {
            congruence_2groupoid_failures =
                ck_add(congruence_2groupoid_failures, 1, "walkIso_reverse2 failure")?;
        }
        let scid = slice_copy(&sample_class_ids, idx, "audit scid")?;
        match class_iso_rep.get(&scid) {
            None => {
                class_iso_rep.insert(scid, iso_w.clone());
            }
            Some(rep_iso) => {
                if rep_iso != iso_w || wpath2_between(rep_iso, iso_w)?.is_none() {
                    walk_iso_descent_failures =
                        ck_add(walk_iso_descent_failures, 1, "class iso mismatch")?;
                }
            }
        }
    }

    // Check `walkIso_append2` and `RelatedWalk` horizontal composition on composable pairs within `sample_max_len`.
    for (i, u) in walks.iter().enumerate() {
        let iso_u = slice_ref(&walk_isos, i, "audit iso_u")?;
        let cu = slice_copy(&sample_class_ids, i, "audit cu")?;
        let rep_u_idx = slice_copy(&sample_rep_idx, cu, "audit rep_u_idx")?;
        for (j, v) in walks.iter().enumerate() {
            if u.tgt != v.src {
                continue;
            }
            let uv = u.append(v)?;
            let iso_v = slice_ref(&walk_isos, j, "audit iso_v")?;
            let comp_uv = iso_u.comp_path(iso_v)?;
            let walk_uv = uv.walk_iso(family)?;
            if wpath2_between(&walk_uv, &comp_uv)?.is_none() {
                congruence_2groupoid_failures =
                    ck_add(congruence_2groupoid_failures, 1, "walkIso_append2 failure")?;
            }
            if let Ok(uv_idx) = walks.binary_search(&uv) {
                let cv = slice_copy(&sample_class_ids, j, "audit cv")?;
                let cuv = slice_copy(&sample_class_ids, uv_idx, "audit cuv")?;
                let rep_v_idx = slice_copy(&sample_rep_idx, cv, "audit rep_v_idx")?;
                let rep_uv_idx = slice_copy(&sample_rep_idx, cuv, "audit rep_uv_idx")?;
                let rep_u = slice_ref(&walk_isos, rep_u_idx, "rep_u")?;
                let rep_v = slice_ref(&walk_isos, rep_v_idx, "rep_v")?;
                let rep_uv = slice_ref(&walk_isos, rep_uv_idx, "rep_uv")?;
                if rep_u.comp_path(rep_v)? != *rep_uv {
                    congruence_2groupoid_failures =
                        ck_add(congruence_2groupoid_failures, 1, "RelatedWalk comp mismatch")?;
                }
            }
        }
    }

    // Build explicit `freeClosure` (on sampled walks) and `relatedClosure` (one arrow per certified `RelatedWalk` class)
    // and check natural-section and closed-walk `NonZeroPair` action equality across all three!
    let mut free_arrows = Vec::with_capacity(n_walks);
    for (idx, w) in walks.iter().enumerate() {
        let iso_w = slice_ref(&walk_isos, idx, "free_arrows iso")?;
        free_arrows.push(DeclaredFamilyArrow {
            src: w.src,
            tgt: w.tgt,
            iso: iso_w.clone(),
        });
    }
    let mut rel_arrows = Vec::with_capacity(num_sample_classes);
    for (scid, &rep_idx) in sample_rep_idx.iter().enumerate() {
        let rep_walk = slice_ref(&walks, rep_idx, "rel_arrows rep_walk")?;
        let rep_iso = class_iso_rep.get(&scid).ok_or(Refused::InvalidModel {
            reason: "missing class_iso_rep entry",
        })?;
        rel_arrows.push(DeclaredFamilyArrow {
            src: rep_walk.src,
            tgt: rep_walk.tgt,
            iso: rep_iso.clone(),
        });
    }

    let secs_decl = enumerate_natural_sections(family)?;

    let check_secs_on_arrows =
        |arrows: &[DeclaredFamilyArrow]| -> Result<Vec<Vec<(usize, usize)>>, Refused> {
            let mut pair_choices: Vec<Vec<(usize, usize)>> =
                Vec::with_capacity(family.objects.len());
            for obj_idx in 0..family.objects.len() {
                pair_choices.push(family.nonzero_pairs(obj_idx)?);
            }
            if pair_choices.iter().any(|ps| ps.is_empty()) {
                return Ok(Vec::new());
            }
            let mut candidates: Vec<Vec<(usize, usize)>> = vec![Vec::new()];
            for choices in &pair_choices {
                let mut next = Vec::new();
                for prefix in &candidates {
                    for &pair in choices {
                        let mut row = prefix.clone();
                        row.push(pair);
                        next.push(row);
                    }
                }
                candidates = next;
            }
            let mut out = Vec::new();
            for sec in candidates {
                let mut ok = true;
                for arr in arrows {
                    let sp = slice_copy(&sec, arr.src, "check_secs sp")?;
                    let tp = slice_copy(&sec, arr.tgt, "check_secs tp")?;
                    let mx = slice_copy(arr.iso.car().fwd(), sp.0, "check_secs mx")?;
                    let my = slice_copy(arr.iso.car().fwd(), sp.1, "check_secs my")?;
                    if (mx, my) != tp {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    out.push(sec);
                }
            }
            Ok(out)
        };

    let secs_free = check_secs_on_arrows(&free_arrows)?;
    let secs_rel = check_secs_on_arrows(&rel_arrows)?;
    let sections_match_across_all_three = secs_decl == secs_free && secs_free == secs_rel;

    let mut loop_actions_match_across_all_three = true;
    for obj_idx in 0..family.objects.len() {
        let mut walk_loop_maps: BTreeSet<Vec<((usize, usize), (usize, usize))>> = BTreeSet::new();
        let mut rel_loop_maps: BTreeSet<Vec<((usize, usize), (usize, usize))>> = BTreeSet::new();
        for (idx, w) in walks.iter().enumerate() {
            if w.src == obj_idx && w.tgt == obj_idx {
                let iso_w = slice_ref(&walk_isos, idx, "loop iso_w")?;
                walk_loop_maps.insert(iso_w.map_nonzero_pairs()?);
            }
        }
        for arr in &rel_arrows {
            if arr.src == obj_idx && arr.tgt == obj_idx {
                rel_loop_maps.insert(arr.iso.map_nonzero_pairs()?);
            }
        }
        if walk_loop_maps != rel_loop_maps {
            loop_actions_match_across_all_three = false;
        }
    }

    Ok(RelatedClosureAudit {
        sample_max_len,
        derivation_max_len,
        quotient_certified: true,
        sample_class_ids,
        bounded_walks_count: n_walks,
        congruence_classes_count: num_sample_classes,
        equation_witnesses_count: eq_witnesses.len(),
        natural_sections_declared: secs_decl.len(),
        natural_sections_free_closure: secs_free.len(),
        natural_sections_related_closure: secs_rel.len(),
        sections_match_across_all_three,
        loop_actions_match_across_all_three,
        congruence_2groupoid_failures,
        walk_iso_descent_failures,
    })
}

/// Verify `RespectsEquations E` and build the certified `RelatedWalk E` quotient on walks
/// up to `sample_max_len` using derivation search bound `max(sample_max_len, 4)`.
pub fn related_closure_checked(
    family: &FiniteHFamily,
    equations: &[WalkEquation],
    sample_max_len: usize,
) -> Result<RelatedClosureAudit, Refused> {
    let derivation_max_len = if sample_max_len > 4 { sample_max_len } else { 4 };
    related_closure_with_bounds(family, equations, sample_max_len, derivation_max_len)
}

/// Summary of the Stage 4 `DER-14401` (`OWE-31`, `OWE-32`) heterogeneous family
/// 2-groupoid closure replay and bounded equation census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelatedFamilyReplaySummary {
    pub diamond_audit: RelatedClosureAudit,
    pub double_flip_loop_audit: RelatedClosureAudit,
    pub xor_frustrated_refusal: Refused,
    pub off_image_frustrated_refusal: Refused,
    pub bounded_equation_candidates_checked: usize,
    pub sound_equations_count: usize,
    pub carrier_refused_equations_count: usize,
    pub naturality_or_descent_failures: usize,
}

/// Replay `DER-14401` (`OWE-31`, `OWE-32`) across:
/// 1. A consistent 4-object heterogeneous `Bool`/`Fin 2` diamond where top path
///    `(neg ; neg)` and bottom path `(id ; id)` satisfy `RespectsEquations`, merge in
///    `RelatedWalk`, and preserve all `2` natural sections across `D`, `freeClosure D`,
///    and `relatedClosure D E`;
/// 2. The sound `xor_obs` double-flip loop equation `neg ; neg ~ nil` (`0` natural sections,
///    `2` loop actions preserved);
/// 3. The frustrated `xor_obs` parallel-arrow equation `negIso ~ refl` refused with
///    [`Refused::CarrierWitnessMismatch`];
/// 4. The frustrated `off_image_obs` parallel-arrow equation `offImageSwap ~ refl` refused
///    with [`Refused::ReadoutWitnessMismatch`];
/// 5. An exhaustive candidate walk-equation census on parallel `xor_obs` and heterogeneous
///    `Bool -> Fin 2` families up to walk length `2`.
pub fn replay_related_family_2groupoid() -> Result<RelatedFamilyReplaySummary, Refused> {
    let xor = stage3_xor_obs();
    let id_xor = FiniteWPath::id_path(&xor)?;
    let neg_xor = FiniteWPath::new_checked(xor.clone(), xor.clone(), vec![1, 0], vec![0, 1])?;

    // 1. Consistent 4-object heterogeneous diamond:
    //    Obj 0 (`BoolType`), Obj 1 (`FinType`), Obj 2 (`BoolType`), Obj 3 (`FinType`).
    //    Arrows: 0->1 (`neg_xor`), 1->3 (`neg_xor`), 0->2 (`id_xor`), 2->3 (`id_xor`).
    //    Top walk `0->1->3` (`neg ∘ neg = id`) and bottom walk `0->2->3` (`id ∘ id = id`)
    //    have distinct syntax in `freeClosure` yet identical `walkIso`, so `E_diamond` is sound!
    let diamond_family = FiniteHFamily::new_checked(
        vec![
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::BoolType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::FinType,
                res_tag: ReadoutTypeTag::FinReadout,
                obs: xor.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::BoolType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::FinType,
                res_tag: ReadoutTypeTag::FinReadout,
                obs: xor.clone(),
            },
        ],
        vec![
            DeclaredFamilyArrow { src: 0, tgt: 1, iso: neg_xor.clone() },
            DeclaredFamilyArrow { src: 1, tgt: 3, iso: neg_xor.clone() },
            DeclaredFamilyArrow { src: 0, tgt: 2, iso: id_xor.clone() },
            DeclaredFamilyArrow { src: 2, tgt: 3, iso: id_xor.clone() },
        ],
    )?;
    let top_walk = FiniteWalk::one_fwd(&diamond_family, 0)?
        .append(&FiniteWalk::one_fwd(&diamond_family, 1)?)?;
    let bot_walk = FiniteWalk::one_fwd(&diamond_family, 2)?
        .append(&FiniteWalk::one_fwd(&diamond_family, 3)?)?;
    let diamond_eqs = vec![WalkEquation {
        left: top_walk,
        right: bot_walk,
    }];
    let diamond_audit = related_closure_checked(&diamond_family, &diamond_eqs, 2)?;

    // 2. Sound one-object `xor_obs` double-flip loop equation `(neg ; neg) ~ nil`:
    let one_neg_family = FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::BoolType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: xor.clone(),
        }],
        vec![DeclaredFamilyArrow {
            src: 0,
            tgt: 0,
            iso: neg_xor.clone(),
        }],
    )?;
    let neg1 = FiniteWalk::one_fwd(&one_neg_family, 0)?;
    let neg2 = neg1.append(&neg1)?;
    let nil0 = FiniteWalk::nil(&one_neg_family, 0)?;
    let double_flip_loop_audit =
        related_closure_checked(&one_neg_family, &[WalkEquation { left: neg2, right: nil0 }], 3)?;

    // 3. Frustrated `xor_obs` parallel-arrow family (`negIso ~ refl`) -> CarrierWitnessMismatch!
    let xor_parallel_family = FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::BoolType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: xor.clone(),
        }],
        vec![
            DeclaredFamilyArrow { src: 0, tgt: 0, iso: id_xor.clone() },
            DeclaredFamilyArrow { src: 0, tgt: 0, iso: neg_xor.clone() },
        ],
    )?;
    let xor_frustrated_eq = [WalkEquation {
        left: FiniteWalk::one_fwd(&xor_parallel_family, 1)?,
        right: FiniteWalk::one_fwd(&xor_parallel_family, 0)?,
    }];
    let xor_frustrated_refusal = match related_closure_checked(&xor_parallel_family, &xor_frustrated_eq, 2) {
        Err(r) => r,
        Ok(_) => {
            return Err(Refused::InvalidModel {
                reason: "frustrated xor_obs equation unexpectedly passed related_closure_checked",
            });
        }
    };

    // 4. Frustrated `off_image_obs` parallel-arrow family (`offImageSwap ~ refl`) -> ReadoutWitnessMismatch!
    let off = stage3_off_image_obs();
    let id_off = FiniteWPath::id_path(&off)?;
    let swap_off = FiniteWPath::new_checked(off.clone(), off.clone(), vec![0], vec![0, 1, 3, 2])?;
    let off_parallel_family = FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::UnitType,
            res_tag: ReadoutTypeTag::BoolPairReadout,
            obs: off,
        }],
        vec![
            DeclaredFamilyArrow { src: 0, tgt: 0, iso: id_off },
            DeclaredFamilyArrow { src: 0, tgt: 0, iso: swap_off },
        ],
    )?;
    let off_frustrated_eq = [WalkEquation {
        left: FiniteWalk::one_fwd(&off_parallel_family, 1)?,
        right: FiniteWalk::one_fwd(&off_parallel_family, 0)?,
    }];
    let off_image_frustrated_refusal =
        match related_closure_checked(&off_parallel_family, &off_frustrated_eq, 2) {
            Err(r) => r,
            Ok(_) => {
                return Err(Refused::InvalidModel {
                    reason: "frustrated off_image_obs equation unexpectedly passed",
                });
            }
        };

    // 5. Bounded candidate walk-equation census on `two_crossing_family` (`Bool -> Fin 2`
    //    with both `id_xor` and `neg_xor` crossing arrows, walks up to length 2):
    let two_crossing_family = FiniteHFamily::new_checked(
        vec![
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::BoolType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::FinType,
                res_tag: ReadoutTypeTag::FinReadout,
                obs: xor,
            },
        ],
        vec![
            DeclaredFamilyArrow { src: 0, tgt: 1, iso: id_xor },
            DeclaredFamilyArrow { src: 0, tgt: 1, iso: neg_xor },
        ],
    )?;
    let cand_walks = enumerate_bounded_walks(&two_crossing_family, 2)?;
    let mut bounded_equation_candidates_checked: usize = 0;
    let mut sound_equations_count: usize = 0;
    let mut carrier_refused_equations_count: usize = 0;
    let mut naturality_or_descent_failures: usize = 0;

    for u in &cand_walks {
        for v in &cand_walks {
            if u.src != v.src || u.tgt != v.tgt {
                continue;
            }
            bounded_equation_candidates_checked =
                ck_add(bounded_equation_candidates_checked, 1, "eq_candidates")?;
            let single_eq = [WalkEquation {
                left: u.clone(),
                right: v.clone(),
            }];
            match related_closure_checked(&two_crossing_family, &single_eq, 2) {
                Ok(audit) => {
                    sound_equations_count =
                        ck_add(sound_equations_count, 1, "sound_equations_count")?;
                    if !audit.sections_match_across_all_three
                        || !audit.loop_actions_match_across_all_three
                        || audit.congruence_2groupoid_failures != 0
                        || audit.walk_iso_descent_failures != 0
                    {
                        naturality_or_descent_failures =
                            ck_add(naturality_or_descent_failures, 1, "audit invariant failure")?;
                    }
                }
                Err(Refused::CarrierWitnessMismatch { .. }) => {
                    carrier_refused_equations_count =
                        ck_add(carrier_refused_equations_count, 1, "carrier_refused_count")?;
                }
                Err(other) => return Err(other),
            }
        }
    }

    Ok(RelatedFamilyReplaySummary {
        diamond_audit,
        double_flip_loop_audit,
        xor_frustrated_refusal,
        off_image_frustrated_refusal,
        bounded_equation_candidates_checked,
        sound_equations_count,
        carrier_refused_equations_count,
        naturality_or_descent_failures,
    })
}

// ============================================================================
// 3. `Bool`-Graded Monoidal `xorPres` Associator Census (`DER-14402`, `DER-206`)
// ============================================================================

/// Encoded 2-table `b : Bool^2 -> Bool` (`MonoidalRebracket`), stored in the low 4 bits
/// of `mask` (`mask < 16`, bit index `2 * usize::from(x) + usize::from(y)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoolTable2 {
    pub mask: u8,
}

impl BoolTable2 {
    /// Checked constructor (`mask < 16`).
    pub fn new_checked(mask: usize) -> Result<BoolTable2, Refused> {
        if mask >= 16 {
            return Err(Refused::DomainBound {
                param: "bool_table2_mask",
                given: mask,
                max: 15,
            });
        }
        Ok(BoolTable2 {
            mask: ck_u8_from_usize(mask, "BoolTable2 u8")?,
        })
    }

    /// Evaluate `b(x, y)` using checked bit-index arithmetic.
    pub fn eval(self, x: bool, y: bool) -> Result<bool, Refused> {
        if self.mask >= 16 {
            return Err(Refused::DomainBound {
                param: "bool_table2_mask",
                given: usize::from(self.mask),
                max: 15,
            });
        }
        let bx = ck_mul(usize::from(x), 2, "BoolTable2 bx")?;
        let idx = ck_add(bx, usize::from(y), "BoolTable2 idx")?;
        let shift = ck_u32(idx, "BoolTable2 shift")?;
        let mask_u32 = u32::from(self.mask);
        let bit = ck_shr_u32(mask_u32, shift, "BoolTable2 shr")?;
        Ok((bit & 1) == 1)
    }
}

/// Encoded 3-table `a : Bool^3 -> Bool` (`T3` / `isoAssociator a`), stored in all 8 bits
/// of `mask` (`mask < 256`, bit index `4 * usize::from(x) + 2 * usize::from(y) + usize::from(z)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BoolTable3 {
    pub mask: u8,
}

impl BoolTable3 {
    /// Checked constructor (`mask < 256`).
    pub fn new_checked(mask: usize) -> Result<BoolTable3, Refused> {
        if mask >= 256 {
            return Err(Refused::DomainBound {
                param: "bool_table3_mask",
                given: mask,
                max: 255,
            });
        }
        Ok(BoolTable3 {
            mask: ck_u8_from_usize(mask, "BoolTable3 u8")?,
        })
    }

    /// Build a `BoolTable3` from a pointwise evaluator `f(x, y, z)`.
    pub fn from_fn(mut f: impl FnMut(bool, bool, bool) -> Result<bool, Refused>) -> Result<BoolTable3, Refused> {
        let mut mask_u32: u32 = 0;
        for x in [false, true] {
            for y in [false, true] {
                for z in [false, true] {
                    if f(x, y, z)? {
                        let bx = ck_mul(usize::from(x), 4, "BoolTable3 from_fn bx")?;
                        let by = ck_mul(usize::from(y), 2, "BoolTable3 from_fn by")?;
                        let idx = ck_add(ck_add(bx, by, "BoolTable3 xy")?, usize::from(z), "BoolTable3 xyz")?;
                        let shift = ck_u32(idx, "BoolTable3 from_fn shift")?;
                        let bit = ck_shl_u32(1, shift, "BoolTable3 from_fn shl")?;
                        mask_u32 |= bit;
                    }
                }
            }
        }
        let mask_usize = ck_usize_from_u32(mask_u32, "BoolTable3 mask usize")?;
        BoolTable3::new_checked(mask_usize)
    }

    /// Evaluate `a(x, y, z)` using checked bit-index arithmetic.
    pub fn eval(self, x: bool, y: bool, z: bool) -> Result<bool, Refused> {
        let bx = ck_mul(usize::from(x), 4, "BoolTable3 bx")?;
        let by = ck_mul(usize::from(y), 2, "BoolTable3 by")?;
        let idx = ck_add(ck_add(bx, by, "BoolTable3 xy")?, usize::from(z), "BoolTable3 xyz")?;
        let shift = ck_u32(idx, "BoolTable3 shift")?;
        let mask_u32 = u32::from(self.mask);
        let bit = ck_shr_u32(mask_u32, shift, "BoolTable3 shr")?;
        Ok((bit & 1) == 1)
    }

    /// Pointwise `xor` of two 3-tables.
    pub fn xor_table(self, other: BoolTable3) -> BoolTable3 {
        BoolTable3 {
            mask: self.mask ^ other.mask,
        }
    }
}

/// Strict zero 3-table (`strictAssociator`).
pub fn strict_zero_table3() -> BoolTable3 {
    BoolTable3 { mask: 0 }
}

/// The `DER-206` non-trivial coherent 3-table `xyz(x, y, z) = x && y && z` (`mask = 0x80 = 128`).
pub fn xyz_table3() -> Result<BoolTable3, Refused> {
    BoolTable3::from_fn(|x, y, z| Ok(x && y && z))
}

/// Legacy negative fixture `ownNeg` (`true` solely at `(true, true, false)`).
pub fn own_neg_table3() -> Result<BoolTable3, Refused> {
    BoolTable3::from_fn(|x, y, z| Ok(x && y && !z))
}

/// Legacy mutation fixture `mutTable` (`true` at `(true, true, false)` and `(true, true, true)`).
pub fn mut_table3() -> Result<BoolTable3, Refused> {
    BoolTable3::from_fn(|x, y, _z| Ok(x && y))
}

/// Map a bit `u : bool` to its witnessed 1-automorphism `isoOfBit u : WPath xorPres xorPres`
/// (`false -> idPath xorPres`, `true -> xorNegPath`).
pub fn iso_of_bit(bit: bool) -> Result<FiniteWPath, Refused> {
    let xor = stage3_xor_obs();
    if bit {
        Ok(FiniteWPath::new_checked(
            xor.clone(),
            xor,
            vec![1, 0],
            vec![0, 1],
        )?)
    } else {
        Ok(FiniteWPath::id_path(&xor)?)
    }
}

/// Extract the carrier-flip bit `bitOfIso K := (K.car.fwd[0] == 1)` from `K : WPath xorPres xorPres`.
pub fn bit_of_iso(k: &FiniteWPath) -> Result<bool, Refused> {
    k.validate_checked()?;
    let xor = stage3_xor_obs();
    if *k.src() != xor || *k.tgt() != xor {
        return Err(Refused::InvalidModel {
            reason: "bit_of_iso requires a self-path on xor_obs",
        });
    }
    let img0 = slice_copy(k.car().fwd(), 0, "bit_of_iso car.fwd[0]")?;
    match img0 {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(Refused::InvalidModel {
            reason: "bit_of_iso saw out-of-range carrier image",
        }),
    }
}

/// Coboundary `cob(b)(x, y, z) = b(y, z) ^ b(x ^ y, z) ^ b(x, y ^ z) ^ b(x, y)` (`DER-206`).
pub fn coboundary_of_table2(b: BoolTable2) -> Result<BoolTable3, Refused> {
    BoolTable3::from_fn(|x, y, z| {
        let t1 = b.eval(y, z)?;
        let t2 = b.eval(x ^ y, z)?;
        let t3 = b.eval(x, y ^ z)?;
        let t4 = b.eval(x, y)?;
        Ok(t1 ^ t2 ^ t3 ^ t4)
    })
}

/// Check Mac Lane's `PentagonXor` directly on `FiniteWPath` compositions across all `16`
/// quadruples `(w, x, y, z) in Bool^4`, returning `(all_16_passed, passed_quadruple_count)`
/// and verifying agreement with `Z2Associator.Coherent`.
pub fn check_pentagon_xor_wpath(a: BoolTable3) -> Result<(bool, usize), Refused> {
    let id_w = iso_of_bit(false)?;
    let neg_w = iso_of_bit(true)?;
    let iso_at = |x: bool, y: bool, z: bool| -> Result<&FiniteWPath, Refused> {
        if a.eval(x, y, z)? {
            Ok(&neg_w)
        } else {
            Ok(&id_w)
        }
    };

    let mut passed: usize = 0;
    for w in [false, true] {
        for x in [false, true] {
            for y in [false, true] {
                for z in [false, true] {
                    // Pentagon left composite: compPath (α(w^x, y, z)) (α(w, x, y^z))
                    let lhs = iso_at(w ^ x, y, z)?.comp_path(iso_at(w, x, y ^ z)?)?;
                    // Pentagon right composite: compPath (α(x, y, z)) (compPath (α(w, x^y, z)) (α(w, x, y)))
                    let rhs_inner = iso_at(w, x ^ y, z)?.comp_path(iso_at(w, x, y)?)?;
                    let rhs = iso_at(x, y, z)?.comp_path(&rhs_inner)?;

                    let wpath_ok = lhs == rhs && wpath2_between(&lhs, &rhs)?.is_some();
                    let bit_lhs = a.eval(w ^ x, y, z)? ^ a.eval(w, x, y ^ z)?;
                    let bit_rhs = a.eval(x, y, z)? ^ a.eval(w, x ^ y, z)? ^ a.eval(w, x, y)?;
                    if wpath_ok != (bit_lhs == bit_rhs) {
                        return Err(Refused::InvalidModel {
                            reason: "PentagonXor diverged from Z2Associator.CoherentAt",
                        });
                    }
                    if wpath_ok {
                        passed = ck_add(passed, 1, "pentagon_xor passed")?;
                    }
                }
            }
        }
    }
    Ok((passed == 16, passed))
}

/// Check normalized Mac Lane `TriangleXor` (`forall x z : Bool, α(x, false, z) == idPath xorPres`)
/// across all `4` pairs `(x, z) in Bool^2`, returning `(all_4_passed, passed_pair_count)`.
pub fn check_triangle_xor_wpath(a: BoolTable3) -> Result<(bool, usize), Refused> {
    let id_w = iso_of_bit(false)?;
    let mut passed: usize = 0;
    for x in [false, true] {
        for z in [false, true] {
            let cell_iso = iso_of_bit(a.eval(x, false, z)?)?;
            let ok = cell_iso == id_w && wpath2_between(&cell_iso, &id_w)?.is_some();
            if ok != (!a.eval(x, false, z)?) {
                return Err(Refused::InvalidModel {
                    reason: "TriangleXor diverged from a(x, false, z) == false",
                });
            }
            if ok {
                passed = ck_add(passed, 1, "triangle_xor passed")?;
            }
        }
    }
    Ok((passed == 4, passed))
}

/// Rebracket `isoAssociator a` along `MonoidalRebracket b` (`g(x, y) := isoOfBit(b(x, y))`)
/// using explicit `FiniteWPath` composition and `inv_path` at all `8` triples `(x, y, z)`.
pub fn rebracket_associator_wpath(
    b: BoolTable2,
    a: BoolTable3,
) -> Result<BoolTable3, Refused> {
    let id_w = iso_of_bit(false)?;
    let neg_w = iso_of_bit(true)?;
    let g_at = |x: bool, y: bool| -> Result<&FiniteWPath, Refused> {
        if b.eval(x, y)? {
            Ok(&neg_w)
        } else {
            Ok(&id_w)
        }
    };
    let alpha_at = |x: bool, y: bool, z: bool| -> Result<&FiniteWPath, Refused> {
        if a.eval(x, y, z)? {
            Ok(&neg_w)
        } else {
            Ok(&id_w)
        }
    };

    BoolTable3::from_fn(|x, y, z| {
        // Rebracketed 1-path: g(x, y)^{-1} ∘ g(x^y, z)^{-1} ∘ α(x, y, z) ∘ g(x, y^z) ∘ g(y, z)
        let s1 = g_at(x, y)?.inv_path()?;
        let s2 = g_at(x ^ y, z)?.inv_path()?;
        let s3 = alpha_at(x, y, z)?;
        let s4 = g_at(x, y ^ z)?;
        let s5 = g_at(y, z)?;
        let composite = s1
            .comp_path(&s2)?
            .comp_path(s3)?
            .comp_path(s4)?
            .comp_path(s5)?;
        bit_of_iso(&composite)
    })
}

/// Concrete carrier-action parity readout `monoidalParityReadout(α)`:
/// `xor((α true true true).car.fwd(false), (α true false true).car.fwd(false))`.
pub fn monoidal_parity_readout_wpath(a: BoolTable3) -> Result<bool, Refused> {
    let iso_111 = iso_of_bit(a.eval(true, true, true)?)?;
    let iso_101 = iso_of_bit(a.eval(true, false, true)?)?;
    let c_111 = bit_of_iso(&iso_111)?;
    let c_101 = bit_of_iso(&iso_101)?;
    let readout = c_111 ^ c_101;
    let z2_inv = a.eval(true, true, true)? ^ a.eval(true, false, true)?;
    if readout != z2_inv {
        return Err(Refused::InvalidModel {
            reason: "monoidal_parity_readout_wpath diverged from Z2Associator.inv",
        });
    }
    Ok(readout)
}

/// Complete census receipt for Stage 4 `DER-14402` (`Bool`-graded monoidal `xorPres`
/// associators and `MonoidalRebracket` strictification obstruction).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonoidalAssociatorCensusSummary {
    /// Total 3-tables `a : Bool^3 -> Bool` enumerated (`256`).
    pub total_3tables: usize,
    /// Total rebracketing 2-tables `b : Bool^2 -> Bool` enumerated (`16`).
    pub total_2tables: usize,
    /// Self-paths in `WPath xorPres xorPres` (`2`: `idPath`, `xorNegPath`).
    pub xor_pres_automorphisms: usize,
    /// 3-tables satisfying `PentagonXor` (`8`).
    pub pentagon_coherent_count: usize,
    /// Distinct coboundaries `cob(b)` across all `16` 2-tables (`4`).
    pub distinct_coboundaries_count: usize,
    /// Non-coboundary `PentagonXor` 3-tables (`4`, the coset `xyz + cob(b)`).
    pub pentagon_non_coboundaries_count: usize,
    /// 3-tables satisfying normalized `TriangleXor` (`forall x z, a(x,0,z) = 0`) (`16`).
    pub triangle_normalized_count: usize,
    /// 3-tables satisfying BOTH `PentagonXor` AND `TriangleXor` (`2`: `zeroTable` and `xyz`).
    pub pentagon_and_triangle_count: usize,
    /// Strictifiable (`IsCoboundary`) tables among `PentagonXor /\ TriangleXor` (`1`: `zeroTable`).
    pub pentagon_and_triangle_strictifiable_count: usize,
    /// Non-strictifiable tables among `PentagonXor /\ TriangleXor` (`1`: `xyz`).
    pub pentagon_and_triangle_nonstrictifiable_count: usize,
    /// Basepoint-normalized 2-tables `b(0, 0) = 0` (`8`) and their distinct coboundaries (`4`).
    pub basepoint_norm_2tables_count: usize,
    pub basepoint_norm_coboundaries_count: usize,
    /// Cohomology classes of `PentagonXor` tables under `b(0, 0) = 0` rebracketings (`2`).
    pub cohomology_classes_under_b00_norm: usize,
    /// Unit-normalized 2-tables `b(0, y) = b(x, 0) = 0` preserving `TriangleXor` (`2`: `0` and `xy`)
    /// and their distinct coboundaries (`1`: `zeroTable`).
    pub unit_norm_2tables_count: usize,
    pub unit_norm_coboundaries_count: usize,
    /// Cohomology classes of `PentagonXor /\ TriangleXor` tables under unit-normalized rebracketings (`2`).
    pub cohomology_classes_under_unit_norm: usize,
    /// Rebracketing pairs `(a, b)` checked (`256 * 16 = 4,096`).
    pub rebracketing_pairs_checked: usize,
    /// Readout invariance or coboundary correspondence failures (`0`).
    pub rebracketing_or_readout_failures: usize,
    /// Quadruples passed by `xyz` in `PentagonXor` (`16`).
    pub xyz_pentagon_quadruples_passed: usize,
    /// Pairs passed by `xyz` in `TriangleXor` (`4`).
    pub xyz_triangle_pairs_passed: usize,
    /// `monoidal_parity_readout(xyz)` (`true`).
    pub xyz_parity_readout: bool,
    /// `monoidal_parity_readout(strictAssociator)` (`false`).
    pub strict_parity_readout: bool,
    /// Number of `16` 2-tables `b` whose coboundary `cob(b)` differs from `xyz` (`16`).
    pub xyz_differs_from_all_16_coboundaries: usize,
    /// Verified that every strictifiable associator flips `monoidal_parity_readout` away from `xyz`.
    pub strictification_flips_readout_verified: bool,
    /// Negative fixtures `ownNeg` and `mutTable` verified incoherent and non-coboundary.
    pub negative_fixtures_verified: bool,
}

/// Run the exhaustive `256`-table `Bool`-graded monoidal `xorPres` associator and
/// `16`-table `MonoidalRebracket` census (`DER-14402`, `DER-206`).
pub fn run_monoidal_associator_census() -> Result<MonoidalAssociatorCensusSummary, Refused> {
    // 1. Verify `(Bool, xor) <-> (WPath xorPres xorPres, compPath)` group isomorphism.
    let xor = stage3_xor_obs();
    let auts = xor.automorphisms_checked()?;
    let mut wpaths = Vec::with_capacity(auts.len());
    for (c, r) in &auts {
        let wp = FiniteWPath::new_checked(xor.clone(), xor.clone(), c.clone(), r.clone())?;
        let b = bit_of_iso(&wp)?;
        if iso_of_bit(b)? != wp {
            return Err(Refused::InvalidModel {
                reason: "every_wpath_xorPres_eq_isoOfBit check failed",
            });
        }
        wpaths.push(wp);
    }
    for u in [false, true] {
        let iu = iso_of_bit(u)?;
        if bit_of_iso(&iu)? != u || iu.inv_path()? != iu {
            return Err(Refused::InvalidModel {
                reason: "isoOfBit roundtrip or involution check failed",
            });
        }
        for v in [false, true] {
            if iso_of_bit(u ^ v)? != iu.comp_path(&iso_of_bit(v)?)? {
                return Err(Refused::InvalidModel {
                    reason: "isoOfBit_xor homomorphism check failed",
                });
            }
        }
    }

    // 2. Enumerate all `16` 2-tables `b` and their coboundaries under all three regimes.
    let mut all_2tables = Vec::with_capacity(16);
    let mut cob_of_b = Vec::with_capacity(16);
    let mut distinct_cobs: BTreeSet<BoolTable3> = BTreeSet::new();
    let mut basepoint_norm_2tables_count: usize = 0;
    let mut basepoint_cobs: BTreeSet<BoolTable3> = BTreeSet::new();
    let mut unit_norm_2tables_count: usize = 0;
    let mut unit_cobs: BTreeSet<BoolTable3> = BTreeSet::new();

    for m2 in 0..16usize {
        let b = BoolTable2::new_checked(m2)?;
        let cob = coboundary_of_table2(b)?;
        all_2tables.push(b);
        cob_of_b.push(cob);
        distinct_cobs.insert(cob);

        if !b.eval(false, false)? {
            basepoint_norm_2tables_count =
                ck_add(basepoint_norm_2tables_count, 1, "basepoint_norm_2tables")?;
            basepoint_cobs.insert(cob);
        }
        if !b.eval(false, false)? && !b.eval(false, true)? && !b.eval(true, false)? {
            unit_norm_2tables_count =
                ck_add(unit_norm_2tables_count, 1, "unit_norm_2tables")?;
            unit_cobs.insert(cob);
        }
    }

    // 3. Enumerate all `256` 3-tables `a`, checking `PentagonXor`, `TriangleXor`,
    //    `IsCoboundary`, `monoidalParityReadout`, and all `16` rebracketings per `a`.
    let xyz = xyz_table3()?;
    let zero_t = strict_zero_table3();
    let mut pentagon_coherent_tables: Vec<BoolTable3> = Vec::new();
    let mut pentagon_and_triangle_tables: Vec<BoolTable3> = Vec::new();
    let mut pentagon_non_coboundaries_count: usize = 0;
    let mut triangle_normalized_count: usize = 0;
    let mut pentagon_and_triangle_strictifiable_count: usize = 0;
    let mut pentagon_and_triangle_nonstrictifiable_count: usize = 0;
    let mut rebracketing_pairs_checked: usize = 0;
    let mut rebracketing_or_readout_failures: usize = 0;
    let mut strictification_flips_readout_verified = true;

    let xyz_parity_readout = monoidal_parity_readout_wpath(xyz)?;
    let strict_parity_readout = monoidal_parity_readout_wpath(zero_t)?;

    for m3 in 0..256usize {
        let a = BoolTable3::new_checked(m3)?;
        let (pent_ok, _p_cnt) = check_pentagon_xor_wpath(a)?;
        let (tri_ok, _t_cnt) = check_triangle_xor_wpath(a)?;
        let is_cob = distinct_cobs.contains(&a);
        let readout_a = monoidal_parity_readout_wpath(a)?;

        if tri_ok {
            triangle_normalized_count =
                ck_add(triangle_normalized_count, 1, "triangle_normalized_count")?;
        }
        if pent_ok {
            pentagon_coherent_tables.push(a);
            if !is_cob {
                pentagon_non_coboundaries_count =
                    ck_add(pentagon_non_coboundaries_count, 1, "pentagon_non_cob")?;
            }
            // Check `coherent_inv_zero_coboundary` and `coherent_class_dichotomy`:
            if is_cob != (!readout_a) {
                rebracketing_or_readout_failures =
                    ck_add(rebracketing_or_readout_failures, 1, "inv_zero_cob mismatch")?;
            }
            if !is_cob && !distinct_cobs.contains(&a.xor_table(xyz)) {
                rebracketing_or_readout_failures =
                    ck_add(rebracketing_or_readout_failures, 1, "dichotomy failure")?;
            }
        } else if is_cob {
            rebracketing_or_readout_failures =
                ck_add(rebracketing_or_readout_failures, 1, "incoherent coboundary")?;
        }

        if pent_ok && tri_ok {
            pentagon_and_triangle_tables.push(a);
            if is_cob {
                pentagon_and_triangle_strictifiable_count =
                    ck_add(pentagon_and_triangle_strictifiable_count, 1, "pt_strict")?;
            } else {
                pentagon_and_triangle_nonstrictifiable_count =
                    ck_add(pentagon_and_triangle_nonstrictifiable_count, 1, "pt_nonstrict")?;
            }
        }

        // Strictifiable vs `xyz` readout check:
        if is_cob && readout_a == xyz_parity_readout {
            strictification_flips_readout_verified = false;
        }

        for (b_idx, &b) in all_2tables.iter().enumerate() {
            rebracketing_pairs_checked =
                ck_add(rebracketing_pairs_checked, 1, "rebracketing_pairs_checked")?;
            let rebr = rebracket_associator_wpath(b, a)?;
            let cob = slice_copy(&cob_of_b, b_idx, "cob_of_b")?;
            let expected = a.xor_table(cob);
            let readout_rebr = monoidal_parity_readout_wpath(rebr)?;
            if rebr != expected || readout_rebr != readout_a {
                rebracketing_or_readout_failures =
                    ck_add(rebracketing_or_readout_failures, 1, "rebracket mismatch")?;
            }
        }
    }

    // 4. Count cohomology classes under `b(0, 0) = 0` rebracketings on `PentagonXor`
    //    and under unit-normalized rebracketings on `PentagonXor /\ TriangleXor`.
    let count_cosets = |space: &[BoolTable3], sub: &BTreeSet<BoolTable3>| -> Result<usize, Refused> {
        let mut reps: BTreeSet<BoolTable3> = BTreeSet::new();
        for &a in space {
            let mut min_rep = a;
            for &c in sub {
                let shifted = a.xor_table(c);
                if shifted < min_rep {
                    min_rep = shifted;
                }
            }
            reps.insert(min_rep);
        }
        Ok(reps.len())
    };
    let cohomology_classes_under_b00_norm =
        count_cosets(&pentagon_coherent_tables, &basepoint_cobs)?;
    let cohomology_classes_under_unit_norm =
        count_cosets(&pentagon_and_triangle_tables, &unit_cobs)?;

    // 5. Explicit `xyz` checks and negative controls (`ownNeg`, `mutTable`):
    let (xyz_pent_ok, xyz_pentagon_quadruples_passed) = check_pentagon_xor_wpath(xyz)?;
    let (xyz_tri_ok, xyz_triangle_pairs_passed) = check_triangle_xor_wpath(xyz)?;
    if !xyz_pent_ok || !xyz_tri_ok {
        return Err(Refused::InvalidModel {
            reason: "xyz failed PentagonXor or TriangleXor",
        });
    }
    let mut xyz_differs_from_all_16_coboundaries: usize = 0;
    for &cob in &cob_of_b {
        if xyz != cob {
            xyz_differs_from_all_16_coboundaries =
                ck_add(xyz_differs_from_all_16_coboundaries, 1, "xyz_differs_16")?;
        }
    }

    let own_neg = own_neg_table3()?;
    let mut_tbl = mut_table3()?;
    let (own_pent, _) = check_pentagon_xor_wpath(own_neg)?;
    let (mut_pent, _) = check_pentagon_xor_wpath(mut_tbl)?;
    let own_inv = monoidal_parity_readout_wpath(own_neg)?;
    let negative_fixtures_verified = !own_pent
        && !mut_pent
        && !own_inv
        && !distinct_cobs.contains(&own_neg)
        && !distinct_cobs.contains(&mut_tbl);

    Ok(MonoidalAssociatorCensusSummary {
        total_3tables: 256,
        total_2tables: 16,
        xor_pres_automorphisms: wpaths.len(),
        pentagon_coherent_count: pentagon_coherent_tables.len(),
        distinct_coboundaries_count: distinct_cobs.len(),
        pentagon_non_coboundaries_count,
        triangle_normalized_count,
        pentagon_and_triangle_count: pentagon_and_triangle_tables.len(),
        pentagon_and_triangle_strictifiable_count,
        pentagon_and_triangle_nonstrictifiable_count,
        basepoint_norm_2tables_count,
        basepoint_norm_coboundaries_count: basepoint_cobs.len(),
        cohomology_classes_under_b00_norm,
        unit_norm_2tables_count,
        unit_norm_coboundaries_count: unit_cobs.len(),
        cohomology_classes_under_unit_norm,
        rebracketing_pairs_checked,
        rebracketing_or_readout_failures,
        xyz_pentagon_quadruples_passed,
        xyz_triangle_pairs_passed,
        xyz_parity_readout,
        strict_parity_readout,
        xyz_differs_from_all_16_coboundaries,
        strictification_flips_readout_verified,
        negative_fixtures_verified,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn internal_defense_in_depth_rejects_invalid_compact_cells_and_2cells() {
        // 1. Non-bijective constant map `[0; 6]` on size 2 rejected by `check_aut_group_coherence`:
        let bad_const = CompactWPath {
            src_tag: 0,
            tgt_tag: 0,
            car: CompactBij {
                size: 2,
                fwd: [0; 6],
                bwd: [0; 6],
            },
            res: CompactBij::refl(2).expect("refl2"),
        };
        assert!(bad_const.validate_checked().is_err());
        assert!(check_aut_group_coherence(&[bad_const], 2, 2).is_err());

        // 2. Inconsistent `bwd` inverse rejected by `CompactBij::trans` and `check_aut_group_coherence`:
        let bad_bwd = CompactBij {
            size: 2,
            fwd: [1, 0, 0, 0, 0, 0],
            bwd: [0, 1, 0, 0, 0, 0],
        };
        let ok_id = CompactBij::refl(2).expect("refl2");
        assert!(bad_bwd.trans(&ok_id).is_err());

        // 3. Fabricated identity-to-swap 2-cell rejected by `compact_trans2`:
        let id_cell = CompactWPath::id_cell(0, 2, 2).expect("id_cell");
        let swap_cell = CompactWPath::new_checked(
            0,
            0,
            CompactBij::from_slice(&[1, 0]).expect("swap"),
            CompactBij::refl(2).expect("refl2"),
        )
        .expect("swap_cell");
        assert_eq!(compact_wpath2_between(&id_cell, &swap_cell), Ok(None));
        let forged_2cell = CompactWPath2 {
            left: id_cell,
            right: swap_cell,
            car_htpy: [0, 1, 0, 0, 0, 0],
            res_htpy: [0, 1, 0, 0, 0, 0],
        };
        assert!(forged_2cell.validate_checked().is_err());
        assert!(compact_trans2(&forged_2cell, &compact_refl2(&swap_cell)).is_err());

        // 4. Nonparallel object-tag endpoints rejected by `compact_hcomp2`:
        let c01 = CompactWPath::new_checked(
            0,
            1,
            CompactBij::refl(2).expect("r2"),
            CompactBij::refl(2).expect("r2"),
        )
        .expect("c01");
        let c02 = CompactWPath::new_checked(
            0,
            2,
            CompactBij::refl(2).expect("r2"),
            CompactBij::refl(2).expect("r2"),
        )
        .expect("c02");
        let c13 = CompactWPath::new_checked(
            1,
            3,
            CompactBij::refl(2).expect("r2"),
            CompactBij::refl(2).expect("r2"),
        )
        .expect("c13");
        let c24 = CompactWPath::new_checked(
            2,
            4,
            CompactBij::refl(2).expect("r2"),
            CompactBij::refl(2).expect("r2"),
        )
        .expect("c24");
        let nonparallel_a = CompactWPath2 {
            left: c01,
            right: c02,
            car_htpy: [0, 1, 0, 0, 0, 0],
            res_htpy: [0, 1, 0, 0, 0, 0],
        };
        let nonparallel_b = CompactWPath2 {
            left: c13,
            right: c24,
            car_htpy: [0, 1, 0, 0, 0, 0],
            res_htpy: [0, 1, 0, 0, 0, 0],
        };
        assert!(compact_hcomp2(&nonparallel_a, &nonparallel_b).is_err());
    }
}
