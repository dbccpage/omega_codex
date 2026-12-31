import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertEigenvalues
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.UnramifiedNorm
namespace ArtinSoluble.X.A12.Unr

theorem linkU_of (H : ArtinGalois.AutomorphicHeckeAnalysis.InertEigenvalueMatching.LinkU2) : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.InertComponentUnramifiedSatake := by
  intro a b c d e f s t k _ _ k' L K _ _ hS T gc hB g n O hn
  exact (H a b c d e f s t k k' L K hS T gc hB g n O hn).imp fun _ H κ hκ Tw hN S hY v hv h i τ π m φ σ mf lo W sp =>
    (H κ hκ Tw hN S hY v hv h i τ π m φ σ mf lo W sp).imp fun _ => .imp_left .inl

theorem unramifiedKirillovNormOfPieces_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertEigenvalueMatching.UnramifiedKirillovNormOfPieces := fun h => ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.unramifiedKirillovNorm_holds (linkU_of h)

end ArtinSoluble.X.A12.Unr
