import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.TraceBoundStatement
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.Reduction
import Gln.AnabelianGeometry.Foundations.LFunctions.ReciprocalRoots.WittVectorIntegrality

namespace PadicSections
namespace G
namespace WittIntegralReciprocalRoots

open KummerReductionSourceData DigitBackgroundSet

theorem coreM_of_parts (hD : ∀ {K : Type} [Field K], D6b (K := K)) (hR : RootsLeaf) (hF : FixedWordsExistence) :
    CoreM :=
  coreM_of_wittVectorsIntegral_of_roots wittVectorsIntegral_holds hR (traceBound_of_hypotheses (fun {K} _ => d6c_of (K := K) hD) hF)

end WittIntegralReciprocalRoots
end G
end PadicSections
