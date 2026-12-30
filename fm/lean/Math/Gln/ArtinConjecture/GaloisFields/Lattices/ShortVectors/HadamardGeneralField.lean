import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.GeneralNumberField
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.LatticeVectorAnnihilator
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section

theorem ArtinGalois.HomologousChainsHadamardShortVectors.hadamardShortLatticeVectorsAtPoint_holds : ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint := by
  unfold ArtinGalois.HomologousChainsHadamardShortVectors.HadamardShortLatticeVectorsAtPoint
  intro K _ _ N X z d v _ hz hl hn
  exact ArtinGaloisProofs.HadamardShortVectorsDependent.exists_kill X hz v hl hn
