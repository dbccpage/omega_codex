import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.FiniteWeight
import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.TruncatedTestFunction
set_option autoImplicit false
namespace ArtinGaloisProofs.a12_l4n
theorem weighted_variation_of_level_conductor_count (h1 : ArtinGalois.AutomorphicHeckeAnalysis.L4.RefLev) (h2 : ArtinGalois.AutomorphicHeckeAnalysis.L4.CondCar) (h3 : ArtinGalois.AutomorphicHeckeAnalysis.L4.ConfCnt) (h4 : ArtinGalois.AutomorphicHeckeAnalysis.L4.ArchW) :
    ArtinGalois.BaseChangeLemmaOfInputs.LevelConductorOfSlices :=
  assemble trans_holds (core_of (perSlice_of vanish_holds (finiteWeightBound_of h1 h2 h3) h4) sumOverSlices_holds)
end ArtinGaloisProofs.a12_l4n
