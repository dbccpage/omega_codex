import Mathlib
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YTorus2
open ArtinAllFields.Gal Matrix
variable {n : ℕ} {K : Type} [CommRing K] (t : Fin (n + 1) → K)

def leadingBlock (y : Mat (n + 1) K) : Mat n K := toMat (Fin.init t) (y.submatrix Fin.castSucc Fin.castSucc)
def lastColumnBlock (y : Mat (n + 1) K) : Fin (n + 1) → K := fun m => y m.castSucc (Fin.last _)
def lastRowBlock (y : Mat (n + 1) K) : Fin (n + 1) → K :=
  fun m => wt (Fin.init t) (Fin.last n) m * y (Fin.last _) m.castSucc

theorem wt_cast (i k : Fin (n + 1)) : wt t i.castSucc k.castSucc = wt (Fin.init t) i k := by
  rw [wt, wt, Fin.prod_univ_castSucc, if_neg (by have := i.2; simp only [Fin.val_castSucc, Fin.val_last]; omega), mul_one]
  rfl

theorem cst_last (m k : Fin (n + 1)) :
    cst t (Fin.last _) m.castSucc k.castSucc = cst (Fin.init t) (Fin.last n) m k := by
  rw [cst, cst, Fin.prod_univ_castSucc,
    if_neg (by have := m.2; have := k.2; simp only [Fin.val_castSucc, Fin.val_last]; omega), mul_one]
  refine Finset.prod_congr rfl fun j _ => if_congr ?_ rfl rfl
  have := j.2
  simp only [Fin.val_castSucc, Fin.val_last]
  omega

theorem wt_last (hT : t (Fin.last n) = 0) (k : Fin (n + 1)) : wt t (Fin.last _) k.castSucc = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) (by
    have := k.2
    rw [if_pos (by simp only [Fin.val_castSucc, Fin.val_last]; omega), hT])

theorem toMat_castSucc_eq_leadingBlock (y : Mat (n + 1) K) (i k : Fin (n + 1)) : toMat t y i.castSucc k.castSucc = leadingBlock t y i k := by
  simp [leadingBlock, toMat_apply, wt_cast]

theorem toMat_col (y : Mat (n + 1) K) (i : Fin (n + 2)) : toMat t y i (Fin.last _) = y i (Fin.last _) := by
  rw [toMat_apply, wt_of_le t (Fin.le_last i), one_mul]

theorem blkM_twistedMul (hT : t (Fin.last n) = 0) (x y : Mat (n + 1) K) : leadingBlock t (triangularAlgebraMul t x y) = leadingBlock t x * leadingBlock t y := by
  ext i k
  rw [← toMat_castSucc_eq_leadingBlock, toMat_orderMul, mul_apply, Fin.sum_univ_castSucc, mul_apply]
  simp only [toMat_castSucc_eq_leadingBlock]
  rw [show toMat t y (Fin.last _) k.castSucc = 0 by rw [toMat_apply, wt_last t hT, zero_mul], mul_zero, add_zero]

theorem blkC_twistedMul (x y : Mat (n + 1) K) :
    lastColumnBlock (triangularAlgebraMul t x y) = leadingBlock t x *ᵥ lastColumnBlock y + y (Fin.last _) (Fin.last _) • lastColumnBlock x := by
  funext i
  show triangularAlgebraMul t x y i.castSucc (Fin.last _) = _
  rw [← toMat_col t (triangularAlgebraMul t x y) i.castSucc, toMat_orderMul, mul_apply, Fin.sum_univ_castSucc]
  simp only [toMat_castSucc_eq_leadingBlock, toMat_col, lastColumnBlock, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem twistedMul_last_last_of_eq_zero (hT : t (Fin.last n) = 0) (x y : Mat (n + 1) K) :
    triangularAlgebraMul t x y (Fin.last _) (Fin.last _) = x (Fin.last _) (Fin.last _) * y (Fin.last _) (Fin.last _) := by
  rw [← toMat_col t (triangularAlgebraMul t x y), toMat_orderMul, mul_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add, toMat_col, toMat_col]
  exact fun m _ => by rw [toMat_apply, wt_last t hT, zero_mul, zero_mul]

theorem blkW_twistedMul (x y : Mat (n + 1) K) :
    lastRowBlock t (triangularAlgebraMul t x y) = lastRowBlock t x ᵥ* leadingBlock t y + x (Fin.last _) (Fin.last _) • lastRowBlock t y := by
  funext k
  simp only [lastRowBlock, orderMul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, leadingBlock, toMat_apply, submatrix_apply]
  rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum, cst_left]
  refine congrArg₂ _ (Finset.sum_congr rfl fun m _ => ?_) (by ring)
  rw [cst_last]
  linear_combination -(x (Fin.last _) m.castSucc * y m.castSucc k.castSucc) * wt_mul (Fin.init t) (Fin.last n) m k

theorem lastRowBlock_one : lastRowBlock t 1 = 0 := by
  funext m; simp [lastRowBlock, one_apply_ne (Fin.castSucc_lt_last m).ne']
theorem lastColumnBlock_one : lastColumnBlock (1 : Mat (n + 1) K) = 0 := by
  funext m; simp [lastColumnBlock, one_apply_ne (Fin.castSucc_lt_last m).ne]
theorem leadingBlock_one : leadingBlock t 1 = 1 := by
  rw [leadingBlock, submatrix_one _ (Fin.castSucc_injective _), toMat_one]

theorem defect_eq (x y : Mat (n + 1) K) : defect t (Fin.last n) x y = lastRowBlock t x ⬝ᵥ lastColumnBlock y := by
  rw [defect_last]; rfl

theorem uconj_e {k : Mat (n + 1) K}
    (hk : k (Fin.last _) (Fin.last _) = 1) (hU : uinv t k (Fin.last _) (Fin.last _) = 1) (g : El (n + 1) K) :
    (unipotentConj t k g).e (Fin.last n) = g.e (Fin.last n) + lastRowBlock t (uinv t k) ⬝ᵥ lastColumnBlock g.y +
      (lastRowBlock t (uinv t k) ᵥ* leadingBlock t g.y + lastRowBlock t g.y) ⬝ᵥ lastColumnBlock k := by
  simp only [unipotentConj, groupLaw₂, minor_last, hk, hU, zero_mul, sub_zero, mul_zero, mul_one, one_mul, add_zero,
    Pi.zero_apply, defect_eq, blkW_twistedMul, one_smul]
  ring

theorem row_of_tri (hT : t (Fin.last n) = 0) {k : Mat (n + 1) K} (hUk : triangularAlgebraMul t (uinv t k) k = 1)
    (hU : uinv t k (Fin.last _) (Fin.last _) = 1) (y : Mat (n + 1) K)
    (h : triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) y) k ∈ ArtinAllFields.Gal.tri (n + 1) K true) :
    lastRowBlock t y = -(lastRowBlock t (uinv t k) ᵥ* (leadingBlock t y - y (Fin.last _) (Fin.last _) • 1)) := by
  have hW : lastRowBlock t (triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) y) k) = 0 := by
    funext m
    have : triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) y) k (Fin.last _) m.castSucc = 0 := h _ _ (Fin.castSucc_lt_last m)
    simp [lastRowBlock, this]
  rw [blkW_twistedMul, blkW_twistedMul, twistedMul_last_last_of_eq_zero t hT, hU, one_mul, one_smul] at hW
  have hz : lastRowBlock t (uinv t k) ᵥ* leadingBlock t k + lastRowBlock t k = 0 := by
    have := blkW_twistedMul t (uinv t k) k
    rw [hUk, lastRowBlock_one, hU, one_smul] at this
    exact this.symm
  have hM : leadingBlock t k * leadingBlock t (uinv t k) = 1 := mul_eq_one_comm.1 (by rw [← blkM_twistedMul t hT, hUk, leadingBlock_one])
  rw [eq_neg_of_add_eq_zero_right hz] at hW
  have h2 : (lastRowBlock t (uinv t k) ᵥ* leadingBlock t y + lastRowBlock t y - y (Fin.last _) (Fin.last _) • lastRowBlock t (uinv t k)) ᵥ* leadingBlock t k = 0 := by
    rw [sub_vecMul, smul_vecMul, sub_eq_add_neg, ← smul_neg]; exact hW
  have h3 := congrArg (fun w => w ᵥ* leadingBlock t (uinv t k)) h2
  simp only [vecMul_vecMul, hM, vecMul_one, zero_vecMul] at h3
  rw [vecMul_sub, vecMul_smul, vecMul_one, neg_sub]
  linear_combination (norm := module) h3

end ArtinAllFieldsProofs.YTorus2
