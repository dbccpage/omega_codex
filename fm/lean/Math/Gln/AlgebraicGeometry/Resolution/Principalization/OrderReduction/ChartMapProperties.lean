import Mathlib
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace MaxContactStep

theorem surjective_coverMap (T : MarkedTriple.{u}) (hv : T.Valid)
    (h : ∃ D : MaxContactBody.CoverData T,
      MaxContactBody.IsGoodCover T D hv.locallyOfFiniteType (tunedIdeal T hv) (tuneMult T)) :
    Surjective (coverMap T hv) := by
  have hc := (isGoodCover_coverData T hv h).covers
  rw [coverMap_eq]
  exact surjective_opensCoprodDesc T.scheme (coverData T hv).opens hc

end MaxContactStep

end Hironaka
