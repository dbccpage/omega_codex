import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.ConjugateUnitMap
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
open scoped Pointwise
noncomputable section

theorem ArtinGalois.Fam.GaloisReciprocityTransfer.locNu_holds : ArtinGalois.Fam.GaloisReciprocityTransfer.LocNu := by
  unfold ArtinGalois.Fam.GaloisReciprocityTransfer.LocNu
  intro F k _ _ hFk
  refine ⟨fun v w P hP hv hw hD => ⟨⟨ArtinGaloisProofs.LocalUnitMap.nu hFk v w,
      ArtinGaloisProofs.LocalUnitMap.carriesReciprocity_nu hFk v w (ArtinGaloisProofs.LocalUnitMap.mem_over hFk hv hw)⟩, fun g hF =>
      ⟨ArtinGaloisProofs.LocalUnitMap.mem_weil_of_decomposition_le hFk hP hv hw (fun _ h1 h2 => hD (Subgroup.mem_inf.2 ⟨h1, h2⟩)) hF,
        fun h => ArtinGaloisProofs.LocalUnitMap.val_one hFk hP hv hw hF _ h⟩⟩,
    fun v w w' P σ hP hv hw _ hσ hs hw' ν ν' hν hν' u u' hu =>
      ArtinGaloisProofs.LocalUnitMap.sig_rel hFk v w w' P σ hP hv hw hσ hs hw' ν ν' hν hν' u u' hu⟩
