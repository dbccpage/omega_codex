import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.OpenStabilisers
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.RankOneValuationRing

noncomputable section

namespace PadicSections
namespace K

open V

theorem closureValuationRankOne_holds : V.AlgClosureValuationOverPrimeRankOne := by
  intro L _ _ p hp O hvp
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure L) :=
    Algebra.IsAlgebraic.trans ℚ L (AlgebraicClosure L)
  have halg : ∀ z : AlgebraicClosure L, IsAlgebraic ℤ z := fun z =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ (AlgebraicClosure L)).2 (Algebra.IsAlgebraic.isAlgebraic z)
  exact (V.rankOne_and_residueField_isAlgClosed O halg hp hvp).2.2.2.2

theorem VTowBaseRk_base (hCh : V.PartsDef38) : V.FixedDiscBaseExists₂ :=
  V.TowBase_base hCh closureValuationRankOne_holds

end K
end PadicSections
