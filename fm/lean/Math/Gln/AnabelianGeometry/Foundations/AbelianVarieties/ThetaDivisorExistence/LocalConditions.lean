import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LocalConditionProduct

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem eq_zero_of_zpow_eq_one_of_lt_one₃ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Γ) (h1 : v < 1) (n : ℤ)
    (h : v ^ n = 1) : n = 0 := by
  rcases n with k | k
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · exfalso
      rw [Int.ofNat_eq_natCast, zpow_natCast] at h
      exact (pow_lt_one' h1 hk.ne').ne h
  · exfalso
    rw [zpow_negSucc, inv_eq_one] at h
    exact (pow_lt_one' h1 (Nat.succ_ne_zero k)).ne h

theorem divisor_apply_eq_zero_of_placeValue_ne_zero (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) {V : C.CurvePlace₂} {φ : C.F} {Dφ : C.Dv} (hm : φ ∈ V.1)
    (hv : C.vl V φ ≠ 0) (hD : B.IsDivOf Ω C.F φ Dφ) : Dφ V = 0 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hu : B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF V
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) hu
  have h1 : V.1.valuation φ ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hm
  have h2 : C.cf V (un C V) 0 φ ≠ 0 := by rw [← hcf.2.2.2 φ hm]; exact hv
  have h3 := valuation_eq_of_coeff_ne_zero C hu hcf.2.2.1 hdiv h1 h2
  rw [neg_zero, zpow_zero, hD V (un C V) hu] at h3
  exact eq_zero_of_zpow_eq_one_of_lt_one₃ _ hu.1 _ h3

theorem localConditions_mul (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω) (V : C.CurvePlace₂) (y a b β : T.M) (E : C.Dv) (ψ φ' : C.F)
    (hψ : V.1.valuation ψ = V.1.valuation (un C V) ^ (-E V))
    (hb : T.ϑ (y + b) ≠ 0) (h2 : T.ϑ (y + (a + β)) ≠ 0) (hφ : φ' ∈ V.1)
    (hv : C.vl V φ' = T.ϑ (y + (a + b)) * T.ϑ (y + β) / (T.ϑ (y + b) * T.ϑ (y + (a + β)))) :
    ThetaLocalCondition C T V y a b E
      (C.cf V (un C V) (E V) ψ * (T.ϑ (y + β) / T.ϑ (y + (a + β)))) (ψ * φ') := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hu : B.IsUnif V (un C V) := isUnif_chosenUniformizer C hC.1 V
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) hu
  have hφv : V.1.valuation φ' ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hφ
  have m3 := LeadingCoefficientMul₂.mul_lead C hu hcf.1 hcf.2.1 hcf.2.2.1 hψ.le hφv
  rw [add_zero] at m3
  refine ⟨?_, ?_⟩
  · rw [map_mul, hψ]
    calc V.1.valuation (un C V) ^ (-E V) * V.1.valuation φ'
        ≤ V.1.valuation (un C V) ^ (-E V) * 1 :=
          mul_le_mul' le_rfl ((V.1.valuation_le_one_iff _).2 hφ)
      _ = _ := mul_one _
  · rw [m3, ← hcf.2.2.2 φ' hφ, hv]
    have e1 : y + (a + b) = y + a + b := by abel
    rw [e1]
    field_simp

end PadicSections.G.Mv
