import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.Conductors
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
open ArtinGalois.Fam
noncomputable section
namespace ArtinGalois.Fam

theorem cyclicTowerPrimeRefinement_holds : ToralBaseChangeOfLocalCorrespondence := by
  intro hL _ hI hJ hs hB hC hV B D K' _ hK hT
  have : IsTotallyComplex D.K := by
    let _ : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra B.E D.K
  refine ⟨fun n χ φ φ' hf ht hb => (ArtinGaloisProofs.CyclicTowerPrimeRefinement.clause_one hL hI hJ hs hB hC B D K' hK hT n χ φ φ' hf ht hb).2, ?_, fun n => ?_⟩
  · obtain ⟨V, hVo, hfix⟩ := ArtinGaloisProofs.CyclicTowerPrimeRefinement.levels hL hI hJ hs hB hC hV B D K' hK hT ∅ (by simp)
    refine ⟨V, hVo, fun n χ φ φ' hf ht hb => ?_⟩
    obtain ⟨ψ, h1, h2, h3⟩ := hfix n χ φ φ' (by simp) hf ht hb
    exact ⟨ψ, h1, h2, fun w ⟨v, hv, ho⟩ => h3 w ⟨v, Or.inl hv, ho⟩⟩
  · let R : Finset (RamanujanSelberg.Pl D.F) := if n = 0 then ∅ else Finset.univ.image fun i => D.q i n
    have hR : ∀ v ∈ R, v ∉ D.S0 := by
      intro v hv
      simp only [R] at hv
      split_ifs at hv with h
      · simp at hv
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        exact D.qS i n
    have hRn : (↑R : Set (RamanujanSelberg.Pl D.F)) = D.AuxiliaryPlaceSet₂ n := by
      simp only [R, Datum.AuxiliaryPlaceSet₂]
      split_ifs <;> simp
    obtain ⟨V, hVo, hfix⟩ := ArtinGaloisProofs.CyclicTowerPrimeRefinement.levels hL hI hJ hs hB hC hV B D K' hK hT R hR
    refine ⟨V, hVo, fun χ φ φ' hf ht hb => ?_⟩
    obtain ⟨ψ, h1, h2, h3⟩ := hfix n χ φ φ' hRn.le hf ht hb
    exact ⟨ψ, h1, h2, fun w ⟨v, hv, ho⟩ => h3 w ⟨v, Or.inr (hRn.symm ▸ hv), ho⟩⟩

theorem toralBaseChangeOfLocalCorrespondence_holds : ToralBaseChangeOfLocalCorrespondence := cyclicTowerPrimeRefinement_holds

end ArtinGalois.Fam
