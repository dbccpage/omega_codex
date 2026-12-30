import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaTransformationLaws

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem chi_add_right {y : T.M} (hy : y ∈ T.Λ) (X X' : T.M) :
    T.χx y (X + X') = T.χx y X * T.χx y X' := by
  simp only [ThetaVarietyData.χx, hy, dif_pos, ThetaVarietyData.χv, map_add, toMul_add, Units.val_mul]

theorem chi_add_left {y y' : T.M} (hy : y ∈ T.Λ) (hy' : y' ∈ T.Λ) (X : T.M) :
    T.χx (y + y') X = T.χx y X * T.χx y' X := by
  have e : (⟨y + y', T.Λ.add_mem hy hy'⟩ : T.Λ) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
  simp only [ThetaVarietyData.χx, hy, hy', T.Λ.add_mem hy hy', dif_pos, ThetaVarietyData.χv, e, map_add,
    AddMonoidHom.add_apply, toMul_add, Units.val_mul]

theorem chi_nsmul_left {y : T.M} (hy : y ∈ T.Λ) (n : ℕ) (X : T.M) :
    T.χx (n • y) X = T.χx y X ^ n := by
  have e : (⟨n • y, T.Λ.nsmul_mem hy n⟩ : T.Λ) = n • ⟨y, hy⟩ := rfl
  simp only [ThetaVarietyData.χx, hy, T.Λ.nsmul_mem hy n, dif_pos, ThetaVarietyData.χv, e, map_nsmul,
    AddMonoidHom.nsmul_apply, toMul_nsmul, Units.val_pow_eq_pow_val]

theorem chi_nsmul_right {y : T.M} (hy : y ∈ T.Λ) (n : ℕ) (X : T.M) :
    T.χx y (n • X) = T.χx y X ^ n := by
  simp only [ThetaVarietyData.χx, hy, dif_pos, ThetaVarietyData.χv, map_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val]

theorem chi_swap {y : T.M} (hy : y ∈ T.Λ) (n : ℕ) (X : T.M) :
    T.χx (n • y) X = T.χx y (n • X) := by
  rw [chi_nsmul_left T hy, chi_nsmul_right T hy]

theorem chi_ne_zero (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx
  split_ifs
  · exact Units.ne_zero _
  · exact one_ne_zero

theorem chi_neg_left {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    T.χx (-y) X = (T.χx y X)⁻¹ := by
  have h := chi_add_left T hy (T.Λ.neg_mem hy) X
  rw [add_neg_cancel] at h
  have h0 : T.χx 0 X = 1 := by
    have e : (⟨0, T.Λ.zero_mem⟩ : T.Λ) = 0 := rfl
    simp only [ThetaVarietyData.χx, T.Λ.zero_mem, dif_pos, ThetaVarietyData.χv, e, map_zero, AddMonoidHom.zero_apply,
      toMul_zero, Units.val_one]
  rw [h0] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem chi_zero_left (X : T.M) : T.χx 0 X = 1 := by
  have e : (⟨0, T.Λ.zero_mem⟩ : T.Λ) = 0 := rfl
  simp only [ThetaVarietyData.χx, T.Λ.zero_mem, dif_pos, ThetaVarietyData.χv, e, map_zero, AddMonoidHom.zero_apply,
    toMul_zero, Units.val_one]

theorem chi_sub_right {y : T.M} (hy : y ∈ T.Λ) (X X' : T.M) :
    T.χx y (X - X') = T.χx y X / T.χx y X' := by
  rw [eq_div_iff (chi_ne_zero T y X'), ← chi_add_right T hy, sub_add_cancel]

variable {T}

theorem chi_symm {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) {y y' : T.M} (hy : y ∈ T.Λ) (hy' : y' ∈ T.Λ) :
    T.χx y y' = T.χx y' y := by
  simp only [ThetaVarietyData.χx, hy, hy', dif_pos, ThetaVarietyData.χv]
  have := (hT.o2 ⟨y, hy⟩ ⟨y', hy'⟩).1
  rw [this]

theorem c_add {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) {y y' : T.M} (hy : y ∈ T.Λ) (hy' : y' ∈ T.Λ) :
    T.cx (y + y') = T.cx y * T.cx y' * T.χx y y' := by
  have e : (⟨y + y', T.Λ.add_mem hy hy'⟩ : T.Λ) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
  simp only [ThetaVarietyData.cx, ThetaVarietyData.χx, hy, hy', T.Λ.add_mem hy hy', dif_pos, ThetaVarietyData.χv, e]
  rw [(hT.o2 ⟨y, hy⟩ ⟨y', hy'⟩).2]
  simp only [Units.val_mul]

theorem theta_add {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    T.ϑ (X + y) = T.cx y * T.χx y X * T.ϑ X := by
  simp only [ThetaVarietyData.cx, ThetaVarietyData.χx, hy, dif_pos]
  exact hT.o1 X ⟨y, hy⟩

end PadicSections.G.ThetaTransformationLaws
