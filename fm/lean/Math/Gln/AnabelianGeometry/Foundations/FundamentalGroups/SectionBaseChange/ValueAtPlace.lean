import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Values
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.RationalFamilyPoints

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace CoordinateValueAtPlace

open B PuncturedLineFrobeniusOrbits

variable {k : Type} [Field k] (l : ℕ) {n : ℕ} (b : Fin n → Option k)

theorem alg : Algebra.IsAlgebraic (RatFunc k) (MarkedLineTower l b) := inferInstance

theorem overPt_iff_hasValueAtValuationRing (W : ValuationSubring (MarkedLineTower l b)) (V : HPlace k (RatFunc k))
    (h : W.comap (algebraMap (RatFunc k) (MarkedLineTower l b)) = V.1) (x : Option k) :
    OverPt x V ↔ hasValueAtValuationRing l b (tM l b) W x := by
  rw [hasValueAtValuationRing_iff, overPt_iff_hasValueAt]
  have key := hasValueAtVia_map (algebraMap (RatFunc k) (MarkedLineTower l b)) h (algebraMap k (RatFunc k)) RatFunc.X x
  exact key.symm

end CoordinateValueAtPlace
end HR
end G
end PadicSections
