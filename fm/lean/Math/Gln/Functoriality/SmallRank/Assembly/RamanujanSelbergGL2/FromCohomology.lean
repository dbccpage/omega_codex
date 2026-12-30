import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.LocalVector
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Main
namespace GT
open AutomorphicTensorProduct.TensorProductFromCohomology
theorem schCoh (h : UnitarySimilitudeShimura.HasCoh) : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.supercuspidalCorrespondence_of_galois (core_of_hasCoh h) BaseChangeAndInduction.Main.archimedeanBaseChange_holds (galois_representation_property_of h)
theorem smfCoh (h : UnitarySimilitudeShimura.HasCoh) : TotallyRealFunctoriality.SmallExponentRigidity := TotallyRealFunctoriality.smf (tensorProduct_hypotheses_of h)
theorem mainCoh (h : UnitarySimilitudeShimura.HasCoh) : Main := bridge (smfCoh h) (schCoh h) (H.c3twoCoh h)
end GT
