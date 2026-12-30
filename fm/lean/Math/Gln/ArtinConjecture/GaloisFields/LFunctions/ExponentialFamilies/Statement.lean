import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.MixedMonomialBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.MonomialIntegralShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

def DiscardedTupleIntegralZero : Prop := Order fun B c Y n₀ r _ _ e₄ W => W.EventuallyWithUniformConstant fun i _ => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (y' : ℝ) (u : ℂ) (ν κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → 0 ≤ y' → y' ≤ c.y →
    (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) → ¬ Kept W c i ν →
    ∫ t, CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (φp W i y' u t) ν * mono (CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ *
      mono (CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂ = 0
def FlatAsm3 : Prop := FamMix → SelectionFamilyTruncation.TotalWeightIntegralIdentity → MonomialIntegralLineShift → Low → DiscardedTupleIntegralZero → CoefficientwiseIntegralClaims.FlatRepN
end ArtinGalois.MonomialIntegralShift
