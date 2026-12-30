import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FactorizationPieces
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.MonomialIntegralShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section lines
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)
def φp (y' : ℝ) (u : ℂ) {h : ℕ} (t : LineParameters h) : B.P → ℂ := sh W.φ (u + CoefficientwiseIntegralClaims.lυ W i y' u t)
def Kept (ν : B.P →₀ ℕ) : Prop :=
  (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p ∧ (nm p : ℝ) ≤ W.X i ^ c.A) ∧ (ν.sum fun _ k => k) ≤ 2 * c.A
end lines

def MonomialIntegralLineShift : Prop := Order fun B c Y n₀ r _ _ e₄ W => W.EventuallyWithUniformConstant fun i _ => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (y' : ℝ) (u : ℂ) (ν κ μ₁ μ₂ : B.P →₀ ℕ), u.re = σ W → 0 ≤ y' → y' ≤ c.y →
    (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) →
    ∫ t, CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t * mono (CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) ν * mono (CoefficientwiseIntegralClaims.Θ W i ψ 0 u t) κ *
        mono (CoefficientwiseIntegralClaims.Θφ W i 0 u t) μ₁ * mono (CoefficientwiseIntegralClaims.Θψ W i ψ 0 u t) μ₂ =
      if Kept W c i ν then ∫ t, CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (φp W i y' u t) ν * mono (CoefficientwiseIntegralClaims.Θ W i ψ y' u t) κ *
        mono (CoefficientwiseIntegralClaims.Θφ W i y' u t) μ₁ * mono (CoefficientwiseIntegralClaims.Θψ W i ψ y' u t) μ₂ else 0

def Low : Prop := Order fun B c Y n₀ r _ _ e₄ W => W.EventuallyWithUniformConstant fun i _ => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ (y' : ℝ) (u : ℂ) (ν : B.P →₀ ℕ), u.re = σ W → 0 ≤ y' → y' ≤ c.y → ν ≠ 0 →
    (∀ p ∈ ν.support, W.X i ^ (1 / 2 : ℝ) < nm p) →
    ∫ t, CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t * mono (φp W i y' u t) ν = 0
end ArtinGalois.MonomialIntegralShift
