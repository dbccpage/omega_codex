import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw ProP.Count

def SpecialisationsExist : Prop :=
  ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l →
    ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (z : Fin n → ℂ) (x : Fin n → ℂ_[p])
      (A : Bound.Approximation x), z ∈ Φ.T → FiniteDimensional ℚ (Φ.fld z) → Φ.Good ι.toRingHom z →
      Φ.Near ι.toRingHom z x → (∀ i, IsAlgebraic ℚ_[p] (x i)) →
      ∃ (Ψ : Specialisations ι (Set.range (ι.symm ∘ x))) (G : Finset ℂ), Ψ.filter = A.filter ∧
        Ψ.scale = A.scale ∧ ↑G ⊆ algebraicOver (Set.range (ι.symm ∘ x)) ∧ ∀ᶠ j in A.filter,
        ∀ σ ∈ decompositionSet G (Ψ.map j), ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K →
          (∀ c ∈ K, σ c = c) → ∀ γ : Mx g ℤ_[l],
          Φ.Sends (fun F => ι (σ (ι.symm (Φ.val ι.toRingHom z x F)))) (Φ.val ι.toRingHom z x) γ →
          γ ∈ Φ.Gal ι.toRingHom K z (A.point j)

end MainClauses.AnabelianReciprocity.ProP.Index
