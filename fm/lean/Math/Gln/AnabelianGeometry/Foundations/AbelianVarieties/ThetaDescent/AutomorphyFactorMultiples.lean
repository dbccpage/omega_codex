import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.LatticePointOperator
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational

noncomputable section

open Classical

namespace PadicSections.G.ThetaCocycleIdentities

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws PadicSections.G.ThetaTranslationOperators PadicSections.G.ThetaMultiplierRationality

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem automorphyFactor_zero (hT : T.IsThetaVariety p k h) : T.cx 0 = 1 := by
  have e := c_add hT T.Λ.zero_mem T.Λ.zero_mem
  rw [add_zero, chi_zero_left] at e
  have h0 := c_ne_zero T 0
  have e2 : T.cx 0 * (T.cx 0 - 1) = 0 := by linear_combination (-1 : Ω) * e
  rcases mul_eq_zero.1 e2 with h1 | h1
  · exact absurd h1 h0
  · exact sub_eq_zero.1 h1

theorem dsA_chi_zero_right {y : T.M} (hy : y ∈ T.Λ) : T.χx y 0 = 1 := by
  simp only [ThetaVarietyData.χx, hy, dif_pos, ThetaVarietyData.χv, map_zero, toMul_zero, Units.val_one]

theorem dsA_chi_neg_neg {y : T.M} (hy : y ∈ T.Λ) (X : T.M) : T.χx (-y) (-X) = T.χx y X := by
  have e : (⟨-y, T.Λ.neg_mem hy⟩ : T.Λ) = -⟨y, hy⟩ := rfl
  simp only [ThetaVarietyData.χx, hy, T.Λ.neg_mem hy, dif_pos, ThetaVarietyData.χv, e, map_neg, AddMonoidHom.neg_apply,
    neg_neg]

theorem dsA_theta_ex (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) :
    ∃ X, T.ϑ X ≠ 0 := by
  obtain ⟨X, hX⟩ := hT.o6c L hL
  exact ⟨X, (hT.o6d L hL X hX).1⟩

theorem automorphyFactor_neg (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) {y : T.M}
    (hy : y ∈ T.Λ) : T.cx (-y) = T.cx y := by
  obtain ⟨X, hX⟩ := dsA_theta_ex hT L hL
  obtain ⟨ε, hε⟩ := hT.o3
  have e1 := hε (X + y)
  have e2 := theta_add hT (T.Λ.neg_mem hy) (-X)
  rw [neg_add] at e1
  rw [e1, theta_add hT hy X, hε X, dsA_chi_neg_neg hy X] at e2
  have hε0 : ((ε : ℤ) : Ω) ≠ 0 := by
    rcases Int.units_eq_one_or ε with h1 | h1 <;> simp [h1]
  have hc := chi_ne_zero T y X
  have e3 : (T.cx (-y) - T.cx y) * (T.χx y X * ((ε : ℤ) : Ω) * T.ϑ X) = 0 := by
    linear_combination (-1 : Ω) * e2
  rcases mul_eq_zero.1 e3 with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 (mul_ne_zero (mul_ne_zero hc hε0) hX)

theorem dsA_chi_self (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) {y : T.M}
    (hy : y ∈ T.Λ) : T.χx y y = T.cx y ^ 2 := by
  have e := c_add hT hy (T.Λ.neg_mem hy)
  rw [add_neg_cancel, automorphyFactor_zero hT, automorphyFactor_neg hT L hL hy] at e
  have e2 := chi_sub_right T hy 0 y
  rw [zero_sub, dsA_chi_zero_right hy] at e2
  rw [e2] at e
  have hc := chi_ne_zero T y y
  field_simp at e
  linear_combination e

theorem automorphyFactor_nsmul (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) {y : T.M}
    (hy : y ∈ T.Λ) (n : ℕ) : T.cx (n • y) = T.cx y ^ (n ^ 2) := by
  induction n with
  | zero => simp [automorphyFactor_zero hT]
  | succ n ih =>
    rw [succ_nsmul, c_add hT (T.Λ.nsmul_mem hy n) hy, ih, chi_nsmul_left T hy,
      dsA_chi_self hT L hL hy]
    ring

end PadicSections.G.ThetaCocycleIdentities
