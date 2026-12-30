import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.MonomialExpansion
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Complex MvPolynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics

def ga {J : Type} [Fintype J] (d : J →₀ ℕ) (H : J → J → ℂ) (r : ℝ) (l : J → ℂ) : ℂ :=
  mo d (star l) * cexp (-ArtinSoluble.Z.K.herm (Matrix.of (r • H)) l l)

def MonoSum : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (Λ : Submodule ℤ (J → ℂ)) [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] (x : J → ℂ) (d : J →₀ ℕ), ∀ H ∈ ArtinGalois.Z.Dom J, ∀ r : ℝ, 0 < r →
  Summable fun y : Λ => ga d H r (x + y)

def MonoDec : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (Λ : Submodule ℤ (J → ℂ)) [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] (x : J → ℂ) (d : J →₀ ℕ), d ≠ 0 → ∀ C ⊆ ArtinGalois.Z.Dom J, IsCompact C → ∀ M : ℕ, ∃ c : ℝ,
  ∀ H ∈ C, ∀ r : ℝ, 0 < r → r ≤ 1 → ‖∑' y : Λ, ga d H r (x + y)‖ ≤ c * r ^ M

lemma coset {J : Type} (Λ : Submodule ℤ (J → ℂ)) (x : J → ℂ) (g : (J → ℂ) → ℂ)
    (hs : Summable fun y : Λ => g (x + y)) :
    Summable (fun l => if l - x ∈ Λ then g l else 0) ∧
      ∑' l, (if l - x ∈ Λ then g l else 0) = ∑' y : Λ, g (x + y) := by
  have hi : Function.Injective fun y : Λ => x + (y : J → ℂ) := fun a b h =>
    Subtype.ext (add_left_cancel h)
  have hc : (fun l => if l - x ∈ Λ then g l else 0) ∘ (fun y : Λ => x + (y : J → ℂ)) =
      fun y : Λ => g (x + y) := by
    funext y; simp
  have hz : ∀ l ∉ Set.range (fun y : Λ => x + (y : J → ℂ)), (if l - x ∈ Λ then g l else 0) = 0 := by
    intro l hl
    rw [if_neg]
    intro h
    exact hl ⟨⟨l - x, h⟩, by simp⟩
  refine ⟨(hi.summable_iff hz).1 (hc ▸ hs), ?_⟩
  rw [← hc]
  exact (hi.tsum_eq (Function.support_subset_iff'.2 hz)).symm

end ArtinGaloisProofs.ThetaPoissonAsymptotics
