import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.MonomialIntegralShift
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.MonomialIntegralShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

def FamMix : Prop := Order fun B _ Y n₀ r _ _ e₄ W => W.EventuallyWithUniformConstant fun i _ => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∃ L : ℝ, 1 ≤ L ∧ ∀ (u : ℂ) (κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → L < len (κ + μ₁ + μ₂) →
    ∫ t, CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ * mono (CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ *
      mono (CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂ = 0
def FlatAsm2 : Prop := FamMix → SelectionFamilyTruncation.TotalWeightIntegralIdentity → MonomialIntegralLineShift → Low → CoefficientwiseIntegralClaims.FlatRepN
end ArtinGalois.MonomialIntegralShift
