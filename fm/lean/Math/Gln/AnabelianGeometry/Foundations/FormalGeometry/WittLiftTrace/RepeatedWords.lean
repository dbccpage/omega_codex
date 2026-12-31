import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrG3

open KummerReductionSourceData

variable {I : Type} {q : ℕ}

theorem wordDigitValue_nil (i : I) : ModelConstruction.xw ([] : List (I → Fin q)) i = 0 := by
  simp [ModelConstruction.xw]

theorem wordDigitValue_cons (a : I → Fin q) (u : List (I → Fin q)) (i : I) :
    ModelConstruction.xw (a :: u) i = (a i).val + q * ModelConstruction.xw u i := by
  unfold ModelConstruction.xw
  refine (Fin.sum_univ_succ (n := u.length)
    (f := fun pos : Fin (u.length + 1) => ((a :: u).get pos i).val * q ^ (pos : ℕ))).trans ?_
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg : (a :: u).get j.succ = u.get j := rfl
  rw [hg, pow_succ]
  ring

theorem digitWordValue_append (u v : List (I → Fin q)) (i : I) :
    ModelConstruction.xw (u ++ v) i = ModelConstruction.xw u i + q ^ u.length * ModelConstruction.xw v i := by
  induction u with
  | nil => simp [wordDigitValue_nil]
  | cons a u ih =>
    rw [List.cons_append, wordDigitValue_cons, ih, wordDigitValue_cons, List.length_cons, pow_succ]
    ring

theorem xw_replicate_flatten (u : List (I → Fin q)) (m : ℕ) (i : I) :
    ModelConstruction.xw (List.replicate m u).flatten i =
      (∑ j ∈ Finset.range m, (q ^ u.length) ^ j) * ModelConstruction.xw u i := by
  induction m with
  | zero => simp [wordDigitValue_nil]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, digitWordValue_append, ih, Finset.sum_range_succ', pow_zero]
    rw [add_mul, one_mul, add_comm]
    congr 1
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']

theorem len_rep (u : List (I → Fin q)) (m : ℕ) :
    ((List.replicate m u).flatten).length = m * u.length := by
  simp

end GeoOfTrG3
end G
end PadicSections
