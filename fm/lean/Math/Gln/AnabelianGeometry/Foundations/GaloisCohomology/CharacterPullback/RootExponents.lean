import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open KummerReductionSourceData

theorem prod_generator_pow_eq_ba_mul_pow {K : Type} [Field K] (X : Src K) (n : ℕ) (a : Fin 3 → ZMod (qq X ^ n - 1))
    (hN : 1 ≤ qq X ^ n - 1) (hh : ∀ i, X.h i ≠ 0) :
    ∃ T : K, T ≠ 0 ∧ ∏ w, (algebraMap X.k K (X.cw w) *
        (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj n).val)) *
        ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w n).val) ^ (a w).val =
      ba X n a * T ^ (qq X ^ n - 1) := by
  haveI : NeZero (qq X ^ n - 1) := ⟨by omega⟩
  let E : Idx X.J X.t → ℕ := fun i => match i with
    | Sum.inl (j, w) => qq X ^ (X.la j n).val * (a w).val
    | Sum.inr i => ∑ w, (X.s i w n).val * (a w).val
  have hE : ∀ i, (xa X n a i).val = E i % (qq X ^ n - 1) := by
    rintro (⟨j, w⟩ | i)
    · show ((qq X : ZMod (qq X ^ n - 1)) ^ (X.la j n).val * a w).val =
        (qq X ^ (X.la j n).val * (a w).val) % (qq X ^ n - 1)
      rw [← ZMod.val_natCast]
      push_cast
      rw [ZMod.natCast_zmod_val]
    · show (∑ w, X.s i w n * a w).val = (∑ w, (X.s i w n).val * (a w).val) % (qq X ^ n - 1)
      rw [← ZMod.val_natCast]
      push_cast
      simp only [ZMod.natCast_zmod_val]
  refine ⟨∏ i, X.h i ^ (E i / (qq X ^ n - 1)), Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hh i), ?_⟩
  have h2 : ∀ i, X.h i ^ E i = X.h i ^ (xa X n a i).val * (X.h i ^ (E i / (qq X ^ n - 1))) ^ (qq X ^ n - 1) := by
    intro i
    rw [hE, ← pow_mul, ← pow_add, mul_comm (E i / (qq X ^ n - 1)) (qq X ^ n - 1), Nat.mod_add_div]
  have hprod : ∏ i, X.h i ^ E i =
      (∏ i, X.h i ^ (xa X n a i).val) * (∏ i, X.h i ^ (E i / (qq X ^ n - 1))) ^ (qq X ^ n - 1) := by
    rw [Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_mul_distrib, Finset.prod_pow]
  unfold ba
  rw [mul_assoc, ← hprod, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  congr 1
  have hA : ∏ w, (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj n).val)) ^ (a w).val =
      ∏ jj : Fin X.J, ∏ w, X.h (Sum.inl (jj, w)) ^ E (Sum.inl (jj, w)) := by
    rw [Finset.prod_comm]
    simp only [← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
  have hB : ∏ w, (∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w n).val) ^ (a w).val =
      ∏ i : Fin X.t, X.h (Sum.inr i) ^ E (Sum.inr i) := by
    simp only [← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hA, hB]

end LFunctionModPrime
end G
end PadicSections
