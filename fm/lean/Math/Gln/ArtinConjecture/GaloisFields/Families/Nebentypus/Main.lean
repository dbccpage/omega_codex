import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.LevelHypotheses
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.CongruenceSubgroup
set_option autoImplicit false

theorem ArtinGalois.ZZ.nebentypusSmallAndFree_holds : ArtinGalois.ZZ.NebentypusSmallAndFree := by
  unfold ArtinGalois.ZZ.NebentypusSmallAndFree
  intro hO hS
  exact ⟨ArtinGaloisProofs.NebentypusInvariants.nebentypusSmallLevel' hS, ArtinGaloisProofs.NebentypusInvariants.quotient_freeIdeal_free_and_finite hO hS⟩
