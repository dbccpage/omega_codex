import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem latticePairing_ne_zero (y X : T.M) : T.χx y X ≠ 0 := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χx
  split_ifs with hy
  · unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χv; exact Units.ne_zero _
  · exact one_ne_zero

theorem latticePairing_add_right {y : T.M} (hy : y ∈ T.Λ) (X X' : T.M) :
    T.χx y (X + X') = T.χx y X * T.χx y X' := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χx
  rw [dif_pos hy, dif_pos hy, dif_pos hy]
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χv
  rw [map_add, toMul_add, Units.val_mul]

theorem latticePairing_nsmul_right {y : T.M} (hy : y ∈ T.Λ) (m : ℕ) (X : T.M) :
    T.χx y (m • X) = T.χx y X ^ m := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χx
  rw [dif_pos hy, dif_pos hy]
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χv
  rw [map_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val]

theorem latticePairing_add_left {y y' : T.M} (hy : y ∈ T.Λ) (hy' : y' ∈ T.Λ) (X : T.M) :
    T.χx (y + y') X = T.χx y X * T.χx y' X := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χx
  rw [dif_pos (T.Λ.add_mem hy hy'), dif_pos hy, dif_pos hy']
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χv
  have : (⟨y + y', T.Λ.add_mem hy hy'⟩ : T.Λ) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
  rw [this, map_add, AddMonoidHom.add_apply, toMul_add, Units.val_mul]

theorem latticePairing_neg_left {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    T.χx (-y) X = (T.χx y X)⁻¹ := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χx
  rw [dif_pos (T.Λ.neg_mem hy), dif_pos hy]
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χv
  have : (⟨-y, T.Λ.neg_mem hy⟩ : T.Λ) = -⟨y, hy⟩ := rfl
  rw [this, map_neg, AddMonoidHom.neg_apply, toMul_neg, Units.val_inv_eq_inv_val]

theorem latticePairing_nsmul_left {y : T.M} (hy : y ∈ T.Λ) (m : ℕ) (X : T.M) :
    T.χx (m • y) X = T.χx y X ^ m := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χx
  rw [dif_pos (AddSubgroup.nsmul_mem _ hy m), dif_pos hy]
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χv
  have : (⟨m • y, AddSubgroup.nsmul_mem _ hy m⟩ : T.Λ) = m • ⟨y, hy⟩ := rfl
  rw [this, map_nsmul, AddMonoidHom.nsmul_apply, toMul_nsmul, Units.val_pow_eq_pow_val]

theorem latticePairing_symm {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) {y y' : T.M} (hy : y ∈ T.Λ) (hy' : y' ∈ T.Λ) :
    T.χx y y' = T.χx y' y := by
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χx
  rw [dif_pos hy, dif_pos hy']
  unfold PadicSections.G.ThetaVarieties.ThetaVarietyData.χv
  have := (hT.o2 ⟨y, hy⟩ ⟨y', hy'⟩).1
  rw [this]

end

end PadicSections.G.Mv
