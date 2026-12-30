import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.GeneralisedCycles
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmpin
open ArtinGalois.Fam
section transfer
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {L : Type} [Field L] (f : AbstractLevelHeckeAlgebra D c n →+* L)

theorem y_apply (t : bT D c) : (f.comp (evN n)) t = f (t n) := rfl

theorem rankAtPoint_comp_eval₂ (rk : ℕ → ℕ) : rankAtPoint (f.comp (evN n)) rk = rk n := by
  have key : ∀ r, (f.comp (evN n)) (ind {m | rk m = r}) = 1 ↔ rk n = r := by
    intro r
    rw [y_apply]
    by_cases h : rk n = r
    · simp [ind, h]
    · simp [ind, h]
  have hex : ∃ r, (f.comp (evN n)) (ind {m | rk m = r}) = 1 := ⟨rk n, (key _).2 rfl⟩
  unfold rankAtPoint
  rw [dif_pos hex, Nat.find_eq_iff]
  refine ⟨(key _).2 rfl, fun m hm h => ?_⟩
  have := (key m).1 h
  omega

abbrev eY (rk : ℕ → ℕ) : Fin (rankAtPoint (f.comp (evN n)) rk) ≃ Fin (rk n) := finCongr (rankAtPoint_comp_eval₂ f rk)

theorem matrixAtPoint_eq_submatrix {rk rk' : ℕ → ℕ} (M : ∀ m, Matrix (Fin (rk' m)) (Fin (rk m)) (LevelWeightDiamondAlgebra D c m)) :
    matrixFamilyAtPoint (f.comp (evN n)) M = ((M n).map (chS f)).submatrix (eY f rk') (eY f rk) := by
  ext a b
  have ha : a.val < rk' n := (rankAtPoint_comp_eval₂ f rk') ▸ a.isLt
  have hb : b.val < rk n := (rankAtPoint_comp_eval₂ f rk) ▸ b.isLt
  simp only [matrixFamilyAtPoint, Matrix.submatrix_apply, Matrix.map_apply, finCongr_apply]
  show f (if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) = _
  rw [dif_pos ⟨ha, hb⟩]
  rfl

def evE (rk : ℕ → ℕ) : (Fin (rankAtPoint (f.comp (evN n)) rk) → L) ≃ₗ[L] (Fin (rk n) → L) :=
  LinearEquiv.funCongrLeft L L (eY f rk).symm

theorem reindexEquiv_apply_eq_comp (rk : ℕ → ℕ) (x : Fin (rankAtPoint (f.comp (evN n)) rk) → L) : evE f rk x = x ∘ (eY f rk).symm := rfl

theorem reindexEquiv_submatrix_mulVec {rk rk' : ℕ → ℕ} (A : Matrix (Fin (rk' n)) (Fin (rk n)) L) (x : Fin (rankAtPoint (f.comp (evN n)) rk) → L) :
    evE f rk' ((A.submatrix (eY f rk') (eY f rk)) *ᵥ x) = A *ᵥ evE f rk x := by
  rw [reindexEquiv_apply_eq_comp, reindexEquiv_apply_eq_comp, Matrix.submatrix_mulVec_equiv]
  funext a
  simp

theorem submatrix_sub_pow {rk : ℕ → ℕ} (A : Matrix (Fin (rk n)) (Fin (rk n)) L) (a : L) (k : ℕ) :
    (A.submatrix (eY f rk) (eY f rk) - a • (1 : Matrix _ _ L)) ^ k = ((A - a • (1 : Matrix _ _ L)) ^ k).submatrix (eY f rk) (eY f rk) := by
  have e0 : A.submatrix (eY f rk) (eY f rk) - a • (1 : Matrix _ _ L) = (A - a • (1 : Matrix _ _ L)).submatrix (eY f rk) (eY f rk) := by
    ext x y
    simp [Matrix.one_apply]
  rw [e0]
  induction k with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]
end transfer
end ArtinGaloisProofs.cmpin
