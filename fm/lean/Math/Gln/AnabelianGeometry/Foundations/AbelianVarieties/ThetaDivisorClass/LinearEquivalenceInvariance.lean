import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.LeadingCoefficient

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem hasThetaPullbackDatum_of_sub_mem_prin (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D D' : C.Dv)
    (hK : HasThetaPullbackDatum C T π a D) (hP : D - D' ∈ B.Prin Ω C.F) : HasThetaPullbackDatum C T π a D' := by
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨e, c, hc⟩ := hK
  obtain ⟨g, hg0, hg⟩ := hP
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hC.1
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  have hgv : ∀ V : C.CurvePlace₂, V.1.valuation g =
      V.1.valuation (un C V) ^ (-(D' V - D V)) := by
    intro V
    rw [hg V _ (hu V), Finsupp.sub_apply]
    congr 1; ring
  have hne : ∀ V : C.CurvePlace₂, C.cf V (un C V) (D' V - D V) g ≠ 0 :=
    fun V => leadingCoeff_ne_zero_of_valuation_eq C (hu V) (hcf V).2.2.1 (hgv V)
  refine ⟨fun b => e b * g, fun V y => c V y * Units.mk0 _ (hne V), ?_⟩
  intro V y b τ hV hτ hθ
  subst hτ
  obtain ⟨h1, h2⟩ := hc V y b _ hV rfl hθ
  have hv0 : V.1.valuation (un C V) ≠ 0 := B.Voc_unif_ne_zero V (hu V)
  refine ⟨?_, ?_⟩
  · rw [map_mul, hgv V]
    calc V.1.valuation (e b) * V.1.valuation (un C V) ^ (-(D' V - D V))
        ≤ V.1.valuation (un C V) ^ (-D V) * V.1.valuation (un C V) ^ (-(D' V - D V)) :=
          by gcongr
      _ = V.1.valuation (un C V) ^ (-D' V) := by
          rw [← zpow_add₀ hv0]; congr 1; ring
  · have hm := LeadingCoefficientMul₂.mul_lead C (hu V) (hcf V).1 (hcf V).2.1 (hcf V).2.2.1 h1 (le_of_eq (hgv V))
    rw [show D V + (D' V - D V) = D' V by ring] at hm
    rw [hm, h2, Units.val_mul, Units.val_mk0]
    ring

end PadicSections.G.Mv
