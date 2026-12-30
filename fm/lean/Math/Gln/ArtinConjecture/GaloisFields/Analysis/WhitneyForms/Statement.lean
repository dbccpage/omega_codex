import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
set_option autoImplicit false
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit

def Good {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) (φ : ι → E → ℝ) : Prop :=
  (∀ g, ContDiffOn ℝ ∞ (φ g) s) ∧ (∀ x ∈ s, ∃ V ∈ nhds x, {g | ∃ y ∈ V, φ g y ≠ 0}.Finite) ∧
    ∀ x ∈ s, ∑ᶠ g, φ g x = 1

def WhF : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ι : Type),
  ∃ Wh : (ι → E → ℝ) → ∀ n : ℕ, (Fin (n + 1) → ι) → E → E [⋀^Fin n]→L[ℝ] ℝ,
    (∀ s : Set E, IsOpen s → ∀ φ : ι → E → ℝ, Good s φ →
      (∀ n t, ContDiffOn ℝ ∞ (Wh φ n t) s) ∧
      (∀ n t, ∀ x ∈ s, Wh φ n t x ≠ 0 → ∀ i, ∀ V ∈ nhds x, ∃ y ∈ V, φ (t i) y ≠ 0) ∧
      (∀ t, ∀ x ∈ s, ∀ v, Wh φ 0 t x v = φ (t 0) x) ∧
      (∀ n t, ∀ x ∈ s, ∀ v, extDeriv (Wh φ n t) x v =
        ∑ᶠ g, ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val * Wh φ (n + 1) (Fin.insertNth k g t) x v) ∧
      ((∀ g, ∀ x ∈ s, fderiv ℝ (φ g) x x = 0) → ∀ n t, ∀ x ∈ s, ∀ v i, v i = x → Wh φ n t x v = 0)) ∧
    ∀ s : Set E, IsOpen s → ∀ φ φ' : ι → E → ℝ, Good s φ → Good s φ' → ∀ (A : E →L[ℝ] E) (π : ι → ι),
      (∀ x ∈ s, A x ∈ s) → (∀ g, ∀ x ∈ s, φ' (π g) (A x) = φ g x) →
      ∀ n t, ∀ x ∈ s, ∀ v, Wh φ' n (π ∘ t) (A x) (fun i => A (v i)) = Wh φ n t x v

def LocallyFiniteFormSums : Prop := ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (τ : Type) (s : Set E) (n : ℕ), IsOpen s →
  ∀ (G : τ → E → E [⋀^Fin n]→L[ℝ] ℝ) (c : τ → V), (∀ i, ContDiffOn ℝ ∞ (G i) s) →
    (∀ x ∈ s, ∃ U ∈ nhds x, {i | ∃ y ∈ U, G i y ≠ 0}.Finite) →
    ContDiffOn ℝ ∞ (fun x => ∑ᶠ i, (G i x).smulRight (c i)) s ∧
      ∀ x ∈ s, ∀ v, extDeriv (fun x => ∑ᶠ i, (G i x).smulRight (c i)) x v = ∑ᶠ i, extDeriv (G i) x v • c i

end ArtinGaloisProofs.WhitneyFormSplit
