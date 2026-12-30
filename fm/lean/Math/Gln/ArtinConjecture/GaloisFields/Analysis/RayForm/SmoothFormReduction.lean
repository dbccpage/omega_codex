import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.RayIntegral
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z

def RayFormIsSmoothForm : Prop := DifferentialFormLemmas → T1a → ThetaDecayAtZero → T2 → PullbackHasSum →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b φ (z' : X.SimplexChains X.q), X.IsTest φ → X.Cycle true z' →
    ∃ β : X.ValuedDifferentialForm X.q', (∀ a, ContDiffOn ℝ ∞ (β · a) X.cone) ∧
      ∀ x' ∈ X.cone, ∀ a' u v, β x' a' u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v

def RayFormEquivariantBasic : Prop := T1a → ThetaDecayAtZero → T2 → PullbackHasSum →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b φ (z' : X.SimplexChains X.q) (β : X.ValuedDifferentialForm X.q'), X.IsTest φ →
    X.Cycle true z' → (∀ a, ContDiffOn ℝ ∞ (β · a) X.cone) →
    (∀ x' ∈ X.cone, ∀ a' u v, β x' a' u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v) → X.Eqv true β

def RayFormClosed : Prop := DifferentialFormLemmas → T1a → ThetaDecayAtZero → T2 → PullbackHasSum →
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) b φ (z' : X.SimplexChains X.q) (β : X.ValuedDifferentialForm X.q'), X.IsTest φ →
    X.Cycle true z' → (∀ a, ContDiffOn ℝ ∞ (β · a) X.cone) →
    (∀ x' ∈ X.cone, ∀ a' u v, β x' a' u ⬝ᵥ v = rayForm₂ X b φ z' x' a' u v) →
    ∀ a, ∀ x ∈ X.cone, extDeriv (β · a) x = 0

theorem rayFormIsClosedForm_of_split (hF : RayFormIsSmoothForm) (hE : RayFormEquivariantBasic) (hC : RayFormClosed) : RayFormIsClosedForm := by
  intro hT h1a h1b h2 hP K _ _ N X b φ z' hφ hz'
  obtain ⟨β, hs, hv⟩ := hF hT h1a h1b h2 hP K N X b φ z' hφ hz'
  have he := hE h1a h1b h2 hP K N X b φ z' β hφ hz' hs hv
  exact ⟨β, ⟨he.smooth, he.eqv, he.lev, he.scale, he.basic, hC hT h1a h1b h2 hP K N X b φ z' β hφ hz' hs hv⟩, hv⟩

theorem beN_of_smooth_equivariant_closed_wedge (hF : RayFormIsSmoothForm) (hE : RayFormEquivariantBasic) (hC : RayFormClosed) (hO : OmegaIntegralEqRayFormWedge) : ArtinGalois.Z.BeN :=
  beN_of_closedForm_cellSum_wedge (rayFormIsClosedForm_of_split hF hE hC) beCell hO

end ArtinGalois.RayForm
