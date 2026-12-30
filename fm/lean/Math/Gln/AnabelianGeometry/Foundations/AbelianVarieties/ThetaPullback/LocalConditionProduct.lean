import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.UnitsAreConstants
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ZeroFinitenessStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ThetaLocalCondition {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (T : ThetaVarietyData K Ω)
    (V : C.CurvePlace₂) (y s b : T.M) (E : C.Dv) (u : Ω) (f : C.F) : Prop :=
  V.1.valuation f ≤ V.1.valuation (un C V) ^ (-E V) ∧
    C.cf V (un C V) (E V) f = u * (T.ϑ (y + s + b) / T.ϑ (y + b))

theorem thetaLocalCondition_mul (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a a' : T.M) (D D' : C.Dv)
    (e e' : T.M → C.F) (c c' : C.CurvePlace₂ → T.M → Ωˣ) (hc : Kvc C T π a D e c)
    (hc' : Kvc C T π a' D' e' c') (V : C.CurvePlace₂) (y b β : T.M) (φ : C.F) (hV : π V = ZarhinThetaJacobians.cl T y)
    (hb : T.ϑ (y + b) ≠ 0) (h1 : T.ϑ (y + β) ≠ 0) (h2 : T.ϑ (y + (a + β)) ≠ 0)
    (h3 : T.ϑ (y + (a' + β)) ≠ 0) (hφ : φ ∈ V.1)
    (hv : C.vl V φ = T.ϑ (y + (a + a' + b)) * T.ϑ (y + β) * T.ϑ (y + β) /
      (T.ϑ (y + b) * T.ϑ (y + (a + β)) * T.ϑ (y + (a' + β)))) :
    ThetaLocalCondition C T V y (a + a') b (D + D') ((c V y : Ω) * (c' V y : Ω)) (e β * e' β * φ) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hu : B.IsUnif V (un C V) := isUnif_chosenUniformizer C hC.1 V
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) hu
  obtain ⟨v1, f1⟩ := hc V y β _ hV rfl h1
  obtain ⟨v2, f2⟩ := hc' V y β _ hV rfl h1
  have hφv : V.1.valuation φ ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hφ
  have hv0 : V.1.valuation (un C V) ≠ 0 := B.Voc_unif_ne_zero V hu
  have v12 : V.1.valuation (e β * e' β) ≤ V.1.valuation (un C V) ^ (-(D V + D' V)) := by
    rw [map_mul, neg_add, zpow_add₀ hv0]
    exact mul_le_mul' v1 v2
  have m12 := LeadingCoefficientMul₂.mul_lead C hu hcf.1 hcf.2.1 hcf.2.2.1 v1 v2
  have m3 := LeadingCoefficientMul₂.mul_lead C hu hcf.1 hcf.2.1 hcf.2.2.1 v12 hφv
  rw [add_zero] at m3
  refine ⟨?_, ?_⟩
  · rw [map_mul, Finsupp.add_apply]
    calc V.1.valuation (e β * e' β) * V.1.valuation φ
        ≤ V.1.valuation (un C V) ^ (-(D V + D' V)) * 1 :=
          mul_le_mul' v12 ((V.1.valuation_le_one_iff _).2 hφ)
      _ = _ := mul_one _
  · rw [Finsupp.add_apply, m3, m12, f1, f2, ← hcf.2.2.2 φ hφ, hv]
    have e1 : y + (a + β) = y + a + β := by abel
    have e2 : y + (a' + β) = y + a' + β := by abel
    have e3 : y + (a + a' + b) = y + (a + a') + b := by abel
    rw [e1] at h2 ⊢
    rw [e2] at h3 ⊢
    rw [e3]
    field_simp

end PadicSections.G.Mv
