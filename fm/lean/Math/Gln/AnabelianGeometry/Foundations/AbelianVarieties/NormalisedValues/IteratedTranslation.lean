import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuesInBaseField

noncomputable section

open Classical

namespace PadicSections.G.IteratedTranslation

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem thetaCharacter_add_right (T : ThetaVarietyData K Ω) (y : T.M) (hy : y ∈ T.Λ) (X Y : T.M) :
    T.χx y (X + Y) = T.χx y X * T.χx y Y := by
  simp [ThetaVarietyData.χx, hy, ThetaVarietyData.χv, map_add, toMul_add]

theorem thetaCharacter_nsmul_right₂ (T : ThetaVarietyData K Ω) (y : T.M) (hy : y ∈ T.Λ) (n : ℕ) (X : T.M) :
    T.χx y (n • X) = T.χx y X ^ n := by
  simp [ThetaVarietyData.χx, hy, ThetaVarietyData.χv, map_nsmul, toMul_nsmul]

theorem thetaCharacter_nsmul_left₂ (T : ThetaVarietyData K Ω) (y : T.M) (hy : y ∈ T.Λ) (n : ℕ) (X : T.M) :
    T.χx (n • y) X = T.χx y X ^ n := by
  have hny : n • y ∈ T.Λ := T.Λ.nsmul_mem hy n
  have e : (⟨n • y, hny⟩ : T.Λ) = n • (⟨y, hy⟩ : T.Λ) := rfl
  simp only [ThetaVarietyData.χx, hy, hny, dite_true, ThetaVarietyData.χv, e, map_nsmul, AddMonoidHom.nsmul_apply, toMul_nsmul,
    Units.val_pow_eq_pow_val]

theorem chi_ne (T : ThetaVarietyData K Ω) (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx
  split_ifs
  · simp [ThetaVarietyData.χv]
  · exact one_ne_zero

theorem thetaMultiplier_ne_zero₃ (T : ThetaVarietyData K Ω) (y : T.M) : T.cx y ≠ 0 := by
  unfold ThetaVarietyData.cx
  split_ifs
  · exact Units.ne_zero _
  · exact one_ne_zero

theorem tr_smul (T : ThetaVarietyData K Ω) (n : ℕ) (b : T.M) (a : Ω) (g : T.M → Ω) :
    T.Tr n b (a • g) = a • T.Tr n b g := by
  funext X
  simp [ThetaVarietyData.Tr, mul_div_assoc]

theorem iter_smul (T : ThetaVarietyData K Ω) (n : ℕ) (b : T.M) (a : Ω) (r : ℕ) (g : T.M → Ω) :
    (fun g : T.M → Ω => a • T.Tr n b g)^[r] g = a ^ r • (T.Tr n b)^[r] g := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tr_smul, smul_smul, pow_succ,
      mul_comm]

theorem iter_tr (T : ThetaVarietyData K Ω) (n : ℕ) (b : T.M) (r : ℕ) (g : T.M → Ω) (X : T.M) :
    (T.Tr n b)^[r] g X = g (X + r • b) / ∏ i ∈ Finset.range r, T.χx (n • b) (X + i • b) := by
  induction r generalizing g with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Finset.prod_range_succ]
    simp only [ThetaVarietyData.Tr]
    rw [succ_nsmul, ← add_assoc, div_div, mul_comm (T.χx (n • b) (X + r • b))]

end PadicSections.G.IteratedTranslation
