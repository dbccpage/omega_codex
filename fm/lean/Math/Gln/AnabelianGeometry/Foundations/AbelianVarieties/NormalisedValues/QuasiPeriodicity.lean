import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.IteratedTranslation

noncomputable section

open Classical

namespace PadicSections.G.ThetaQuasiPeriodicity

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField PadicSections.G.IteratedTranslation

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem chi_zero (T : ThetaVarietyData K Ω) (y : T.M) (hy : y ∈ T.Λ) : T.χx y 0 = 1 := by
  simp [ThetaVarietyData.χx, hy, ThetaVarietyData.χv]

theorem chi_sum {ι : Type} (T : ThetaVarietyData K Ω) (y : T.M) (hy : y ∈ T.Λ) (s : Finset ι) (B : ι → T.M) :
    ∏ i ∈ s, T.χx y (B i) = T.χx y (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simp [chi_zero T y hy]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, thetaCharacter_add_right T y hy]

theorem theta_shift {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (X y : T.M) (hy : y ∈ T.Λ) :
    T.ϑ (X + y) = T.cx y * T.χx y X * T.ϑ X := by
  have := hT.o1 X ⟨y, hy⟩
  simpa [ThetaVarietyData.cx, ThetaVarietyData.χx, hy] using this

theorem sec_shift {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hS0a : S0a) (ν : ℕ) (hν : 2 ≤ ν) (A : T.M) (hA : T.IsFixedOverSubfield (k0 K k Ω) A) (f : T.M → Ω)
    (hf : f ∈ T.Sec (k0 K k Ω) ν A) (X y : T.M) (hy : y ∈ T.Λ) :
    f (X + y) = f X * (T.cx y ^ ν * T.χx y X ^ ν * T.χx y A) := by
  have hcl := (c0_of p K k Ω hp hU).1
  obtain ⟨B, hB, hsum, hne⟩ := (hS0a p K k Ω hp hU h T hT _ hcl).2.2.2 ν A {X} hν hA
  have hD : T.ThetaTranslateProduct B X ≠ 0 := hne X (by simp)
  have hinv := ((hf B hB hsum).1 X hD).2.1 y hy
  have hDy : T.ThetaTranslateProduct B (X + y) = T.cx y ^ ν * T.χx y X ^ ν * T.χx y A * T.ThetaTranslateProduct B X := by
    unfold ThetaVarietyData.ThetaTranslateProduct
    have e : ∀ i, T.ϑ (X + y + B i) = T.cx y * T.χx y X * T.χx y (B i) * T.ϑ (X + B i) := by
      intro i
      rw [show X + y + B i = (X + B i) + y by abel, theta_shift T hT _ y hy, thetaCharacter_add_right T y hy]
      ring
    rw [Finset.prod_congr rfl (fun i _ => e i)]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [chi_sum T y hy Finset.univ B, hsum]
  have hc := thetaMultiplier_ne_zero₃ T y
  have hx := chi_ne T y X
  have hxA := chi_ne T y A
  simp only at hinv
  rw [hDy] at hinv
  field_simp at hinv
  linear_combination hinv

end PadicSections.G.ThetaQuasiPeriodicity
