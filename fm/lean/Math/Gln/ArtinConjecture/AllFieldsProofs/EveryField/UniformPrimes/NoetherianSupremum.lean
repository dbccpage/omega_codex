import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.Defs
set_option autoImplicit false
namespace ArtinAllFieldsProofs.UniformLevel

theorem FoxCalculusForcing.exists_finset_iSup {R V ι : Type} [CommRing R] [AddCommGroup V] [Module R V] [IsNoetherian R V]
    (X : ι → Submodule R V) : ∃ s : Finset ι, ⨆ i, X i ≤ ⨆ i : s, X i := by
  have hc := (Submodule.fg_iff_compact _).1 (IsNoetherian.noetherian (⨆ i, X i))
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc X le_rfl
  exact ⟨s, hs.trans (iSup₂_le fun i hi => le_iSup_of_le (⟨i, hi⟩ : s) le_rfl)⟩

end ArtinAllFieldsProofs.UniformLevel
