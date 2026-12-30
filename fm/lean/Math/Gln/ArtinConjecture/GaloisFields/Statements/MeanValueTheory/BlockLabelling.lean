import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Expansion
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.GroupPermutationAssembly
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

section defs
variable {r n : ℕ} (e₂ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ)
def blk (s : Finset (Fin r)) (j : Fin (s.card + 1)) : Option (Fin r) :=
  if h : (j : ℕ) = 0 then none else some ((s.sort)[(j : ℕ) - 1]'(by simp [Finset.length_sort]; omega))
def canon (s : Finset (Fin r)) (ms : Fin (s.card + 1) → ℕ) : Fin (∑ j, ms j) → Option (Fin r) :=
  fun a => blk s (finSigmaFinEquiv.symm a).1
def Mid (s : Finset (Fin r)) : ℂ :=
  ∑ ms ∈ Fintype.piFinset (fun _ : Fin (s.card + 1) => Finset.range (c.R + 1)),
    (∏ j, ((ms j).factorial : ℂ))⁻¹ * U W c i e₂ M a₀ med lg s (canon s ms)
end defs

def UnnestingExpansion : Prop := MeanValueTheory.BasicEstimatesConjunction → A6.ContourWeightEstimate → A6.FactorApproximationEstimate →
  LabelledConfigurationBounds.Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i _ => AllLegs c e₁ W nB i fun M a₀ n r med lg => ∀ s : Finset (Fin r),
    ReplacedLegsSummand W c i e₂ M a₀ med lg s = Mid W c i e₂ M a₀ med lg s
def Perm : Prop := MeanValueTheory.BasicEstimatesConjunction → A6.ContourWeightEstimate → A6.FactorApproximationEstimate →
  LabelledConfigurationBounds.Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i _ => AllLegs c e₁ W nB i fun M a₀ n r med lg => ∀ (s : Finset (Fin r)) (m : ℕ)
    (g : Fin m → Option (Fin r)) (σ : Equiv.Perm (Fin m)), IsAdmissibleGroupMap s g → U W c i e₂ M a₀ med lg s (g ∘ σ) = U W c i e₂ M a₀ med lg s g
def GroupOfUnnestingPerm : Prop := UnnestingExpansion → Perm → ArtinGalois.ExpansionCollapseAssembly.Group
end ArtinGalois.GroupPermutationAssembly
