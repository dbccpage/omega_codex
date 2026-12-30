import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.Statements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.UnramifiedCharacterVanishes
set_option autoImplicit false

theorem ArtinGalois.Fam.InertiaFiniteIndex.noUnramifiedZpReduction_holds : ArtinGalois.Fam.InertiaFiniteIndex.NoUnramifiedZpReduction := by
  unfold ArtinGalois.Fam.InertiaFiniteIndex.NoUnramifiedZpReduction ArtinGalois.Fam.InertiaFiniteIndex.NoUnramifiedZpCharacter
  intro _ _ _ p _ K _ _ lam hadd hc hi
  exact ArtinGaloisProofs.UnramifiedZpCharacter.unr p K lam hadd hc hi
