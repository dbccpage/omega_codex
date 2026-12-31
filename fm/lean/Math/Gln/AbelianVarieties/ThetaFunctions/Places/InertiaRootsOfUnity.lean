import Gln.AbelianVarieties.ThetaFunctions.Places.FrobeniusRootsOfUnity
import Gln.AbelianVarieties.ThetaFunctions.Places.DecompositionGroup

namespace ThetaGeometricPoints.FrobeniusRootsOfUnity

open NumberField Five
variable {K : Fld} [NumberField K] {w : FinitePrime₄ K}

theorem inertia_fixes_roots_of_unity (E : Emb w) {N : ℕ} (hw : ¬ PlaceDivides₂ w N) {g : Gal K} (hg : E.Ine g) {z : Qb}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using frob_mu E hw hg hz

end ThetaGeometricPoints.FrobeniusRootsOfUnity
