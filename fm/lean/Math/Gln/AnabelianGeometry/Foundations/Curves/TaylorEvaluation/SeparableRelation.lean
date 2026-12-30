import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.SeparatingElement
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.TaylorLift

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem vEvSep_rel (x f : F) [Algebra.IsSeparable (IntermediateField.adjoin k {x}) F] :
    ∃ M : Polynomial k[X], vEvTayL_E (algebraMap k F) x f M = 0 ∧
      vEvTayL_E (algebraMap k F) x f (derivative M) ≠ 0 := by
  classical
  set K := IntermediateField.adjoin k {x} with hK
  set mp := minpoly K f with hmp
  set N := mp.natDegree
  set c : ℕ → F := fun i => ((mp.coeff i : K) : F) with hc
  have hrep : ∀ i, ∃ rs : k[X] × k[X], aeval x rs.2 ≠ 0 ∧ c i * aeval x rs.2 = aeval x rs.1 := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (c i)).1 (mp.coeff i).2
    by_cases hs : aeval x s = 0
    · refine ⟨(0, 1), by simp, ?_⟩
      rw [hrs, hs, div_zero]; simp
    · exact ⟨(r, s), hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩
  choose rs hs0 hrs using hrep
  set d : k[X] := ∏ i ∈ Finset.range (N + 1), (rs i).2 with hd
  have hdx : aeval x d ≠ 0 := by
    rw [hd, map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hs0 i
  set P : ℕ → k[X] := fun i => (rs i).1 * ∏ j ∈ (Finset.range (N + 1)).erase i, (rs j).2 with hP
  have hPx : ∀ i ∈ Finset.range (N + 1), aeval x (P i) = c i * aeval x d := by
    intro i hi
    rw [hP, hd, map_mul, ← hrs i, ← Finset.mul_prod_erase _ _ hi, map_mul]
    ring
  set M : Polynomial k[X] := ∑ i ∈ Finset.range (N + 1), Polynomial.C (P i) * X ^ i with hM
  have hmap : M.map (eval₂RingHom (algebraMap k F) x) =
      Polynomial.C (aeval x d) * mp.map (algebraMap K F) := by
    ext i
    rw [coeff_map, hM, finsetSum_coeff, coeff_C_mul, coeff_map]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (N + 1)) i]
    split_ifs with hi
    · rw [coe_eval₂RingHom, ← aeval_def, hPx i hi]
      simp [hc, mul_comm]
    · have : mp.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by
        simp only [Finset.mem_range, not_lt] at hi; omega)
      simp [this]
  have hsep : mp.Separable := Algebra.IsSeparable.isSeparable K f
  have hroot : aeval f mp = 0 := minpoly.aeval K f
  refine ⟨M, ?_, ?_⟩
  · unfold vEvTayL_E
    rw [hmap, eval_mul, eval_C, eval_map_algebraMap, hroot, mul_zero]
  · unfold vEvTayL_E
    rw [← derivative_map, hmap, derivative_C_mul, eval_mul, eval_C, derivative_map,
      eval_map_algebraMap]
    exact mul_ne_zero hdx (hsep.aeval_derivative_ne_zero hroot)

end G
end PadicSections

end
