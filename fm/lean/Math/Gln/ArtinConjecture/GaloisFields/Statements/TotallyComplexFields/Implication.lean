import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.CompleteHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.TopAssembly
set_option autoImplicit false
namespace ArtinGalois.ArchimedeanStandardDatum
def CohomologyConclusionsOfHighestWeight : Prop := ArtinGalois.RCt.HighestWeightDataExist → ArtinGalois.CuspidalCohomologyInputs.SphEx' → ArtinGalois.RCt.Step → ArtinGalois.RCt.TopOf → ArtinGalois.RCt.A2o ∧ ArtinGalois.RCt.FrN
end ArtinGalois.ArchimedeanStandardDatum
