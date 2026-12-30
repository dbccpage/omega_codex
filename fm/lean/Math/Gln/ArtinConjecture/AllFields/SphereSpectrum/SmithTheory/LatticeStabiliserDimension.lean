import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticeSpaceDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.InducedSpace.CohomologicalDimension
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch ArtinAllFields.Cx Function

theorem exists_hDim (N s D r : ℕ) : ∃ b, ∀ (p : ℕ) [Fact p.Prime] (K Λ Γ : Type) [Field K] [NumberField K] [Group Λ] [Group Γ] [Countable Γ]
    (X : Side p K) (S : Set (Pl K)), IsLev p S → S.ncard ≤ s → deg K ≤ D → (∃ e : Λ →* Multiplicative (Fin r → ℤ), Injective e) →
    ∀ f : GeneralLinearOver K N × Λ →* Γ, Injective f → f.range.FiniteIndex → ∀ (x : Lat p N S) (H : Subgroup Γ), (∀ z, f z ∈ H → X.emb z.1 • x = x) → HasHomologicalDimensionLE H b := by
  obtain ⟨b, hb⟩ := InducedSpace₂.hDim_compact N s D r
  refine ⟨b, fun p _ K Λ Γ _ _ _ _ _ X S lev hs hD e f inj idx x H h => ?_⟩
  obtain ⟨U, c, hU⟩ := InducedSpace₂.exists_compact X lev x
  exact hb K Λ Γ S lev.finite hs hD e f inj idx U H c fun z m => hU _ (h z m)

end ArtinAllFields.SphereSpectrum.SmithTheory
