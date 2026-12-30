import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ColumnIntegrals.Induction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.Invariance
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerCoefficientInjective
open ArtinGalois.GlobalWhittakerIntegral ArtinGalois.F3G ArtinGaloisProofs.ColumnIntegralInduction

section mat
variable {R : Type} [CommRing R] {n : ℕ}

theorem inv_row {u : GL (Fin n) R} (hu : IsUpperUnitriangular₂ u) (j b : Fin n) (hb : b ≤ j) :
    (u⁻¹).val j b = if j = b then 1 else 0 := by
  have hT : (u⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hu.1
  rcases hb.lt_or_eq with h | h
  · rw [if_neg (ne_of_gt h)]; exact hT h
  · subst h
    rw [if_pos rfl]
    have h1 : ((u⁻¹).val * u.val) b b = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single b] at h1
    · rwa [hu.2 b, mul_one] at h1
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h' | h'
      · rw [hT h', zero_mul]
      · rw [hu.1 h', mul_zero]
    · simp

def xe (j : Fin n) (x : {i : Fin n // i < j} → R) (c : Fin n) : R := if h : c < j then x ⟨c, h⟩ else 0

theorem exists_unipotent_mul_columnMatrix_eq {u : GL (Fin n) R} (hu : IsUpperUnitriangular₂ u) (j : Fin n) (x y : {i : Fin n // i < j} → R)
    (hy : ∀ a, y a = ∑ c, u.val a.1 c * xe j x c) :
    ∃ w : GL (Fin n) R, IsUpperUnitriangular₂ w ∧ (∀ a b : Fin n, b ≤ j → w.val a b = if a = b then 1 else 0) ∧ superdiagonalSum₄ w = 0 ∧
      u * columnUnipotent j x = w * columnUnipotent j y * u := by
  have hvr : ∀ b, b ≤ j → (u⁻¹).val j b = if j = b then 1 else 0 := inv_row hu j
  have h1 : u.val * strictUpperColumn j x = strictUpperColumn j y := by
    ext a b
    rw [Matrix.mul_apply, colX_apply]
    by_cases hb : b = j
    · rw [hb]
      have e : ∀ c, strictUpperColumn j x c j = xe j x c := fun c => by
        by_cases hc : c < j <;> simp [colX_apply, xe, hc]
      by_cases ha : a < j
      · rw [dif_pos (show a < j ∧ j = j from ⟨ha, rfl⟩), hy]
        simp only [e]
      · rw [dif_neg (fun h => ha h.1)]
        simp only [e]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : c < j
        · rw [hu.1 (lt_of_lt_of_le hc (not_lt.1 ha)), zero_mul]
        · simp [xe, hc]
    · rw [dif_neg (fun h => hb h.2)]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [colX_apply_eq_zero j x (fun h => hb h.2), mul_zero]
  have h2 : (u.val + strictUpperColumn j y) * (u⁻¹).val = 1 + strictUpperColumn j y * (u⁻¹).val := by
    rw [add_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h3 : strictUpperColumn j y * ((u⁻¹).val * strictUpperColumn j y) = 0 := by
    ext a b
    rw [colX_mul_apply, Matrix.zero_apply]
    split_ifs
    · rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
      intro c _
      by_cases hc : c < j
      · rw [hvr c hc.le, if_neg (ne_of_gt hc), zero_mul]
      · rw [colX_apply_eq_zero j y (fun h => hc h.1), mul_zero]
    · rfl
  let w := u * columnUnipotent j x * u⁻¹ * columnUnipotent j (-y)
  have hw : w.val = 1 - strictUpperColumn j y + strictUpperColumn j y * (u⁻¹).val := by
    have e1 : strictUpperColumn j (-y) = - strictUpperColumn j y := by
      ext a b; by_cases h : a < j ∧ b = j <;> simp [colX_apply, h]
    have e2 : u.val * (1 + strictUpperColumn j x) = u.val + strictUpperColumn j y := by rw [mul_add, mul_one, h1]
    show (u * columnUnipotent j x * u⁻¹ * columnUnipotent j (-y)).val = _
    simp only [Units.val_mul, colM_val, e1]
    rw [e2, h2]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, Matrix.mul_assoc, h3]
    abel
  have hwe : ∀ a b, w.val a b = (if a = b then 1 else 0) +
      (if h : a < j then y ⟨a, h⟩ * ((u⁻¹).val j b - if j = b then 1 else 0) else 0) := by
    intro a b
    rw [hw, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, colX_mul_apply, colX_apply]
    by_cases ha : a < j
    · by_cases hb : b = j
      · subst hb; simp [ha]; try ring
      · simp [ha, hb, Ne.symm hb]; try ring
    · simp [ha]
  have hz : ∀ b, b ≤ j → (u⁻¹).val j b - (if j = b then 1 else 0) = 0 := fun b hb => by
    rw [hvr b hb, sub_self]
  refine ⟨w, ⟨fun a b hab => ?_, fun a => ?_⟩, fun a b hb => ?_, ?_, ?_⟩
  · have hab' : b < a := hab
    rw [hwe, if_neg (show a ≠ b from ne_of_gt hab')]
    by_cases h : a < j
    · rw [dif_pos h, hz b (lt_trans hab' h).le, mul_zero, add_zero]
    · rw [dif_neg h, add_zero]
  · rw [hwe, if_pos rfl]
    by_cases h : a < j
    · rw [dif_pos h, hz a h.le, mul_zero, add_zero]
    · rw [dif_neg h, add_zero]
  · rw [hwe]
    by_cases h : a < j
    · rw [dif_pos h, hz b hb, mul_zero, add_zero]
    · rw [dif_neg h, add_zero]
  · show (∑ a, ∑ b, if a.val + 1 = b.val then w.val a b else 0) = 0
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a.val + 1 = b.val
    · rw [if_pos hab, hwe, if_neg (fun e => by rw [e] at hab; omega)]
      by_cases h : a < j
      · have hb : b ≤ j := by rw [Fin.le_def]; have := Fin.lt_def.1 h; omega
        rw [dif_pos h, hz b hb, mul_zero, add_zero]
      · rw [dif_neg h, add_zero]
    · rw [if_neg hab]
  · show u * columnUnipotent j x = u * columnUnipotent j x * u⁻¹ * columnUnipotent j (-y) * columnUnipotent j y * u
    rw [mul_assoc (u * columnUnipotent j x * u⁻¹), ← colM_add, neg_add_cancel, colM_zero, mul_one, inv_mul_cancel_right]
end mat
end ArtinGaloisProofs.WhittakerCoefficientInjective
