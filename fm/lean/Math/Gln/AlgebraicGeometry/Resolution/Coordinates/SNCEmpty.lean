import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.EtaleCoords
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

theorem coordinates_lemma20 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    CoordinatesDef3 p ([] : List X.IdealSheafData) x := by
  obtain ⟨U, m, hxU, _, hc⟩ := exists_etaleChart p x
  obtain ⟨c⟩ := hc
  refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

theorem coordinates_lemma29 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    CoordinatesDef2 p ([] : List X.IdealSheafData) := by
  rw [coordinates_lemma28]
  refine ⟨?_, fun x => coordinates_lemma20 p x⟩
  intro D hD
  simp at hD

end Hironaka
