import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem coSupport_withBoundary_baseChangeField (T : MarkedTriple.{u}) (hV : T.Valid)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData) (m : ℕ) :
    coSupport ((T.baseChange K f).withBoundary E').ideal m =
      (baseChangeFieldProj T K f) ⁻¹' coSupport T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.structMap := hV.smooth
  exact coSupport_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal m

end Hironaka
