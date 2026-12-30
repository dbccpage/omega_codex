import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.RatioFunction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientProduct
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ProductFunctionExistence
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaCubeLocal

open ThetaCubeIdentity

theorem loc (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (T : ThetaVarietyData K Ω) (π π' : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D D' : C.Dv) (e e' : T.M → C.F)
    (c c' : C.CurvePlace₂ → T.M → Ωˣ) (hc : Kvc C T π a D e c) (hc' : Kvc C T π' a D' e' c') (V : C.CurvePlace₂)
    (y y' b β : T.M) (φ : C.F) (hV : π V = ZarhinThetaJacobians.cl T y) (hV' : π' V = ZarhinThetaJacobians.cl T y')
    (h1 : T.ϑ (y + β) ≠ 0) (h2 : T.ϑ (y' + β) ≠ 0) (hd : dn T a b β y y' ≠ 0) (hm : φ ∈ V.1)
    (hv : C.vl V φ = nm T a b β y y' / dn T a b β y y') :
    V.1.valuation (e β * e' β * φ) ≤ V.1.valuation (un C V) ^ (-(D V + D' V)) ∧
      C.cf V (un C V) (D V + D' V) (e β * e' β * φ) =
        (c V y : Ω) * c' V y' * (T.ϑ (y + y' + a + b) / T.ϑ (y + y' + b)) := by
  have hJ : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hu : B.IsUnif V (un C V) := isUnif_chosen_uniformizer hC.1 V
  obtain ⟨v1, c1⟩ := hc V y β (un C V) hV rfl h1
  obtain ⟨v2, c2⟩ := hc' V y' β (un C V) hV' rfl h2
  have v12 := LeadingCoefficientMul.vle_mul hu v1 v2
  have vφ : V.1.valuation φ ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff φ).2 hm
  have v3 := LeadingCoefficientMul.vle_mul hu v12 vφ
  rw [add_zero] at v3
  refine ⟨v3, ?_⟩
  have m1 := LeadingCoefficientMul.laurentCoeff_mul hJ hu (D V + D' V) 0 (e β * e' β) φ v12 vφ
  rw [add_zero] at m1
  rw [m1, LeadingCoefficientMul.laurentCoeff_mul hJ hu (D V) (D' V) (e β) (e' β) v1 v2, c1, c2,
    ← (hJ V (un C V) hu).2.2.2 φ hm, hv]
  unfold nm dn at *
  have d1 : T.ϑ (y + y' + b) ≠ 0 := fun h0 => hd (by rw [h0]; ring)
  have d2 : T.ϑ (y + a + β) ≠ 0 := fun h0 => hd (by rw [h0]; ring)
  have d3 : T.ϑ (y' + a + β) ≠ 0 := fun h0 => hd (by rw [h0]; ring)
  field_simp

end ThetaCubeLocal

end PadicSections.G.Mv
