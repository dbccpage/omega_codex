import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.FieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Descent.FlatTopology
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.PrincipalizationSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MarkedTriple

theorem valid_baseChange (T : MarkedTriple.{u}) (hV : T.Valid) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.baseChange L f).Valid := by
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have := hV.quasiCompact
  have hflat : AlgebraicGeometry.Flat (specMapField T.base L f) :=
    specMapField_flat T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.structMap (specMapField T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      locallyOfFiniteType := ?_
      nonzeroOnComponents := ?_
      one_le_mult := hV.one_le_mult
      quasiCompact := ?_
      smooth := ?_
      snc := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.structMap (specMapField T.base L f)))
  · exact hV.nonzeroOnComponents.comap_of_flat
      (pullback.fst T.structMap (specMapField T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.structMap (specMapField T.base L f)))
  · exact smooth_specMapPullback_snd T.structMap (CommRingCat.ofHom f)
  · exact coordinates_lemma27 T.structMap (CommRingCat.ofHom f) T.boundary hV.snc

end MarkedTriple

end Hironaka
