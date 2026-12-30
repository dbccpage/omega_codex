import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGalois.N6b
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation
def KernelFactorization : Prop := Order fun B c Y n₀ r e₂ _ e₄ W => ∃ C' : ℝ, W.EventuallyWithUniformConstant fun i K => ∀ vdm ψ η j, Adm W i Y n₀ r vdm ψ η j →
  ∀ z : W.Pt i, ∃ (s : Finset ℝ) (R : ℝ → ℂ),
    (∀ ρ ∈ s, -(2 * aa B + 5 / 2) * lX W i ≤ ρ ∧ ρ ≤ -(aa B + 1 / 2) * lX W i) ∧ ∑ ρ ∈ s, ‖R ρ‖ ≤ K * W.X i ^ C' ∧
    ∀ ζ : ℝ → ℂ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → ∀ u : ℂ, u.re = σ W →
      CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z + ζ 0 * ss W.S vdm _ ψ η j =
        ∑ ρ ∈ s, R ρ * exp (-(ρ * u)) * act W i (fun ν => ζ (ν + ρ)) (V0 W c i e₂) u z
def QRn : Prop := MeanValueTheory.BasicEstimatesConjunction → KernelFactorization
def FirstEquationOfFactorization : Prop := KernelFactorization → MeanValueTheory.GoodMemberKernelReduction
end ArtinGalois.N6b
