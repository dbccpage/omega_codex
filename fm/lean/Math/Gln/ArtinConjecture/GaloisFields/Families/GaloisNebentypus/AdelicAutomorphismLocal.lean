import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.DoubleCosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.AutomorphismOnCompletions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.adLoc_holds : ArtinGalois.Fam.AdLoc := by
  unfold ArtinGalois.Fam.AdLoc
  intro B D γ hγ a ha w
  obtain ⟨w', e, hec, hex, hz⟩ := ArtinGaloisProofs.GaloisAdelicLocalComponents.adLoc_gen (ArtinGalois.Fam.gRes D γ hγ) a ha.1 ha.2 w
  exact ⟨w', e, hec, hex, fun z => hz z⟩
