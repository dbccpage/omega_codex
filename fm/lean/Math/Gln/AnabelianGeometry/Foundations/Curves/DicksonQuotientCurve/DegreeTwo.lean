import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.NotRational

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

theorem dicksonCurveDegreeTwo_holds : DicksonCurveDegreeTwo := by
  intro K _ _ a Y _ _ z y hz hrel hgen
  rw [eval_dicksonPolyRec_algebraMap] at hrel
  set E := IntermediateField.adjoin K ({z} : Set Y) with hE
  have hzE : z ∈ E := IntermediateField.mem_adjoin_simple_self K z
  have hbE : aeval z (DicksonPolyRec a 21) ∈ E := aeval_mem_intermediateField₅ E hzE _
  set b : E := ⟨_, hbE⟩ with hb
  obtain ⟨hqm, hqd⟩ := X_sq_add_X_sub_C_monic_natDegree b
  have hqy : aeval y (X ^ 2 + X - Polynomial.C b : E[X]) = 0 := by
    simp only [map_sub, map_add, map_pow, aeval_X, aeval_C]
    rw [hrel]; exact sub_self _
  have hint : IsIntegral E y := ⟨_, hqm, by rwa [aeval_def] at hqy⟩
  have htop : IntermediateField.adjoin E ({y} : Set Y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : IntermediateField.adjoin K ({z, y} : Set Y) ≤
        (IntermediateField.adjoin E ({y} : Set Y)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro u hu
      rcases hu with rfl | rfl
      · exact (IntermediateField.adjoin E ({y} : Set Y)).algebraMap_mem ⟨u, hzE⟩
      · exact IntermediateField.mem_adjoin_simple_self E u
    exact hle (hgen x)
  have hfr : Module.finrank E Y = (minpoly E y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  rw [hfr]
  have h2 : (minpoly E y).natDegree ≤ 2 := by
    rw [← hqd]
    exact natDegree_le_of_dvd (minpoly.dvd E y hqy) hqm.ne_zero
  have h0 : 0 < (minpoly E y).natDegree := minpoly.natDegree_pos hint
  have h1 : (minpoly E y).natDegree ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := (minpoly.natDegree_eq_one_iff).1 h
    apply dicksonCurve_notMem_adjoin a hz hrel
    rw [← hu]; exact u.2
  omega

end G
end PadicSections
