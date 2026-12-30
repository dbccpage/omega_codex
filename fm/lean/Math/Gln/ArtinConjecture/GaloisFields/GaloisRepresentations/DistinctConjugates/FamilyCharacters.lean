import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.Inertia
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.InertiaImageRestriction

set_option autoImplicit false

theorem ArtinGalois.BNodes23.conjugatesDistinctOfInertia_holds : ArtinGalois.BNodes23.ConjugatesDistinctOfInertia := by
  unfold ArtinGalois.BNodes23.ConjugatesDistinctOfInertia
  exact fun h => ArtinGaloisProofs.InertiaImageInvariantHom.of_inertiaG h
