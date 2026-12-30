import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalClassFieldTheory
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
set_option autoImplicit false

theorem ArtinGalois.LocalClassFieldConductor.artinReciprocityCommutesWithNorm_holds : ArtinGalois.LocalClassFieldConductor.ArtinReciprocityCommutesWithNorm := by
  unfold ArtinGalois.LocalClassFieldConductor.ArtinReciprocityCommutesWithNorm
  intro a ε r hL x y j w' w hw
  exact (((LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.2.2.2.2 a ε r hL).2 x y j).1 w' w hw
