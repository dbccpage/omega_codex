import Mathlib

open Matrix Fintype Classical
noncomputable section
namespace TranscendenceDegreeOne.E.Nw
section
open Polynomial
variable {K V : Type} [Field K] [Fintype V]
theorem jet_one {N p s : ℕ} (e : N = p * s) (h : ∀ a < s, ∀ b < s, (a : K) = b → a = b) :
    IsUnit (Matrix.of fun y z : Fin N => (((z : ℕ).choose (y % p) * (y / p) ^ (z - y % p) : ℕ) : K)) := by
  refine mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 fun u z => ?_)
  let f : K[X] := ∑ i, monomial i.1 (u i)
  have d : ∏ a ∈ Finset.range s, (X - C (a : K)) ^ p ∣ f := Finset.prod_dvd_of_coprime
    (fun a m b m' n => (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun q => n (h a (by simpa using m) b (by simpa using m') q)).isUnit).pow) fun a m => by
      refine X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun r l => ?_)
      have m := Finset.mem_range.1 m
      have := congrFun z ⟨r + p * a, by nlinarith⟩
      simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt l),
        Nat.div_eq_of_lt l, zero_add] at this
      rw [← taylor_apply, taylor_coeff]
      simp only [f, map_sum, hasseDeriv_monomial, eval_finset_sum, eval_monomial]
      exact (Finset.sum_congr rfl fun i _ => by push_cast; ring).trans this
  have z : f = 0 := eq_zero_of_dvd_of_degree_lt d (by
    rw [degree_prod, Finset.sum_congr rfl fun a _ => show _ = (p : WithBot ℕ) by rw [degree_pow, degree_X_sub_C, nsmul_one]]
    simp only [f, ← C_mul_X_pow_eq_monomial]
    exact (degree_sum_fin_lt u).trans_eq (by simp [e, mul_comm]))
  ext i
  simpa [f, finset_sum_coeff, coeff_monomial, Fin.val_inj] using congrArg (coeff · i.1) z
theorem unit_pi {N : V → ℕ} [DecidableEq (∀ v, Fin (N v))] {t : ∀ v, Matrix (Fin (N v)) (Fin (N v)) K} (h : ∀ v, IsUnit (t v)) : IsUnit (Matrix.of fun y z : ∀ v, Fin (N v) => ∏ v, t v (y v) (z v)) :=
  .of_mul_eq_one (Matrix.of fun y z => ∏ v, (t v)⁻¹ (y v) (z v)) (by
    ext y z
    simp only [mul_apply, of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun v u => t v (y v) u * (t v)⁻¹ u (z v)]
    simp only [← mul_apply, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (h _)), one_apply, Finset.prod_boole, funext_iff]
    simp)
end

end TranscendenceDegreeOne.E.Nw
