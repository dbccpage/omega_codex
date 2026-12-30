import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.DegreeGenusStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.GenusFormula

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

theorem dicksonCurveGenusTen_holds : DicksonCurveGenusTen := by
  intro K _ _ _ a Y _ _ z y hz hrel hgen
  have : CharP Y 2 := (RingHom.charP_iff (algebraMap K Y) (algebraMap K Y).injective 2).1 inferInstance
  have hd : (DicksonPolyRec a 21).natDegree = 21 := (dicksonPolyRec_monic_natDegree a 21 (by norm_num)).2
  have hy : y ^ 2 - y = aeval z (DicksonPolyRec a 21) := by
    rw [← eval_dicksonPolyRec_algebraMap, ← hrel, CharTwo.sub_eq_add]
  obtain ⟨h1, -, h3⟩ := artinSchreier_finrank_and_isGenus Nat.prime_two (DicksonPolyRec a 21) (by rw [hd]; norm_num)
    (by rw [hd]; norm_num) z y hz hy hgen
  refine ⟨h1, ?_⟩
  rw [hd] at h3
  exact h3

end G
end PadicSections
