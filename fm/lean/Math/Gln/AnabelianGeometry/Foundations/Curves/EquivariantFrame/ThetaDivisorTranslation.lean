import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.StabilityOfEquivariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.SumOfMorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem hasThetaPullbackDatum_of_sub_const (hKtd : Ktd) (hKtf : Ktf) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h)
    {π₁ π₂ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (h₁ : Mor k C T π₁) (h₂ : Mor k C T π₂)
    (hc : ∀ V V' : C.CurvePlace₂, π₁ V - π₂ V = π₁ V' - π₂ V') (a : T.M) (D : C.Dv) (hK : HasThetaPullbackDatum C T π₁ a D) :
    HasThetaPullbackDatum C T π₂ a D := by
  have hn : Mor k C T (-π₁) := by
    have := IntegerMultipleMorphism.morphism_zsmul hT (-1) h₁
    convert this using 1
    funext V; simp
  have h₃ : Mor k C T (π₂ + -π₁) := MorphismAddition.mor_add hT h₂ hn
  have hK₃ : HasThetaPullbackDatum C T (π₂ + -π₁) a 0 := hKtf p k k Ω hp hU C hC h T hT _ h₃ a
    (Or.inr ⟨π₂ C.inf - π₁ C.inf, fun V => by
      have := hc V C.inf
      simp only [Pi.add_apply, Pi.neg_apply]
      rw [← sub_eq_add_neg]
      rw [← neg_sub, this, neg_sub]⟩)
  obtain ⟨e, c, hv⟩ := hK
  obtain ⟨e', c', hv'⟩ := hK₃
  obtain ⟨e'', c'', hv'', -⟩ := hKtd p k k Ω hp hU C hC h T hT π₁ h₁ _ h₃ a D 0 e e' c c' hv hv'
  have hπ : π₁ + (π₂ + -π₁) = π₂ := by funext V; simp
  rw [hπ, add_zero] at hv''
  exact ⟨e'', c'', hv''⟩

end PadicSections.G.Mv
