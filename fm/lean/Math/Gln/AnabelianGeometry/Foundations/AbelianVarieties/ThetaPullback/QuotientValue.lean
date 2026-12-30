import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.PushforwardFibre
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ExactOrderValuation

theorem ord_exact (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C.Dv) (e : T.M → C.F) (c : C.CurvePlace₂ → T.M → Ωˣ)
    (hc : Kvc C T π a D e c) (V : C.CurvePlace₂) (y b : T.M) (hV : π V = ZarhinThetaJacobians.cl T y)
    (h1 : T.ϑ (y + b) ≠ 0) (h2 : T.ϑ (y + a + b) ≠ 0) :
    e b ≠ 0 ∧ V.1.valuation (e b) = V.1.valuation (un C V) ^ (-D V) ∧
      ∀ X : C.Dv, B.IsDivOf Ω C.F (e b) X → X V = -D V := by
  have hJ : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hu : B.IsUnif V (un C V) := isUnif_chosen_uniformizer hC.1 V
  obtain ⟨v1, c1⟩ := hc V y b (un C V) hV rfl h1
  have hne : C.cf V (un C V) (D V) (e b) ≠ 0 := by
    rw [c1]; exact mul_ne_zero (Units.ne_zero _) (div_ne_zero h2 h1)
  have hex := LaurentCoefficientDivision.exact hJ hu v1 hne
  have h0 : e b ≠ 0 := by
    intro hz; apply hne; rw [hz]; exact LaurentCoefficientShift.laurentCoeff_zero₂ hJ hu _
  refine ⟨h0, hex, fun X hX => ?_⟩
  exact DivisorUniquenessFibre.place_valuation_zpow_inj hu ((hX V _ hu).symm.trans hex)

theorem val (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C.Dv) (e : T.M → C.F) (c : C.CurvePlace₂ → T.M → Ωˣ)
    (hc : Kvc C T π a D e c) (V : C.CurvePlace₂) (y b b₁ : T.M) (hV : π V = ZarhinThetaJacobians.cl T y)
    (h1 : T.ϑ (y + b) ≠ 0) (h2 : T.ϑ (y + a + b) ≠ 0) (h3 : T.ϑ (y + b₁) ≠ 0)
    (h4 : T.ϑ (y + a + b₁) ≠ 0) :
    e b / e b₁ ∈ V.1 ∧ C.vl V (e b / e b₁) =
      T.ϑ (y + a + b) * T.ϑ (y + b₁) / (T.ϑ (y + b) * T.ϑ (y + a + b₁)) := by
  have hJ : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hu : B.IsUnif V (un C V) := isUnif_chosen_uniformizer hC.1 V
  obtain ⟨v1, c1⟩ := hc V y b (un C V) hV rfl h1
  obtain ⟨v0, c0⟩ := hc V y b₁ (un C V) hV rfl h3
  have hne : C.cf V (un C V) (D V) (e b₁) ≠ 0 := by
    rw [c0]; exact mul_ne_zero (Units.ne_zero _) (div_ne_zero h4 h3)
  obtain ⟨k1, k2⟩ := LaurentCoefficientDivision.valuation_div_le_and_laurentCoeff_div hJ hu v0 hne v1
  rw [sub_self, neg_zero, zpow_zero] at k1
  rw [sub_self] at k2
  have hm : e b / e b₁ ∈ V.1 := (V.1.valuation_le_one_iff _).1 k1
  refine ⟨hm, ?_⟩
  rw [(hJ V (un C V) hu).2.2.2 _ hm, k2, c1, c0]
  have := Units.ne_zero (c V y)
  field_simp

end ExactOrderValuation

end PadicSections.G.Mv
