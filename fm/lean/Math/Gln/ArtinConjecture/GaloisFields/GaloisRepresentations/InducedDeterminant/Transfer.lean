import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.CompatibilityTransfer
set_option autoImplicit false
open NumberField
noncomputable section
open ArtinGalois.Fam

theorem ArtinGalois.Fam.InducedDetHeckeCharacter.pTr_holds : ArtinGalois.Fam.InducedDetHeckeCharacter.PTr := by
  unfold ArtinGalois.Fam.InducedDetHeckeCharacter.PTr
  intro hIns p _ ι K0 K _ _ _ hK ρ χ0 hχ hBel
  have hCu0 : IsAlmostSphericalCuspForm χ0 := ⟨hχ, hBel.1⟩
  obtain ⟨χ, hBC, -, hloc⟩ := hIns.hecke.2.1 K0 K hK χ0 hCu0
  have hCu : IsAlmostSphericalCuspForm χ := ⟨hBC.2.1, hBC.2.2.2.1⟩
  exact ⟨χ, hCu, ArtinGaloisProofs.RankOneHeckeRestriction.loc_tr ι hK ρ χ0 hχ χ hIns.llc hIns.smo hBel hCu0 hCu hloc⟩
