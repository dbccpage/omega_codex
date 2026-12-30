import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.LocalConditions

set_option autoImplicit false
open scoped Classical
open ArtinGalois.Data DworkFamily.St

theorem ArtinGalois.BNodes2.auxiliaryDataOfLocalClasses_holds : ArtinGalois.BNodes2.AuxiliaryDataOfLocalClasses := by
  intro hB hA p _ T T' Fs hT hFs F0 hF0 hTR Z hZ hZd
  exact ⟨fun l hl χ hχ => ArtinGaloisProofs.b1_b21.exists_additive_character_ker_eq_gal_local hB p T T' Fs hT hFs F0 hF0 hTR Z hZ hZd l hl χ hχ,
    fun H hH => ArtinGaloisProofs.b1_b21.exists_tower_decomposition_conj_mem hB hA p T T' Fs hT hFs F0 hF0 hTR Z hZ H hH⟩
