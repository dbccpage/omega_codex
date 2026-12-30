import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Lattice
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.ConjugateSequences

set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton

theorem ArtinGalois.JetResidueLattice.fields_holds : ArtinGalois.JetResidueLattice.Fields :=
  fun U _ hs => ArtinGaloisProofs.GermPolarization.ofSeq_mem_kF_of_mem_GU U hs
