import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Statement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open Polynomial

variable (U : Ultrafilter ℕ)

theorem ultraproduct_mk_eq_zero_iff₂ {k : ℕ → Type} [∀ i, Field (k i)] (f : ∀ i, k i) :
    mk U f = 0 ↔ ∀ᶠ i in (U : Filter ℕ), f i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem ultraproductAlgClosed_U1c : U1c U := by
  intro k _ p hp
  refine ⟨fun n => ?_⟩
  have h1 : ((n : ℕ) : UP U k) = mk U (fun i => ((n : ℕ) : k i)) := by
    rw [← map_natCast (Ideal.Quotient.mk (eventuallyZeroIdeal U k)) n]
    rfl
  rw [h1, ultraproduct_mk_eq_zero_iff₂]
  simp only [CharP.cast_eq_zero_iff (k _) p]
  exact Filter.eventually_const

theorem ultraproductAlgClosed_U1 : U1 U := by
  intro k _ hk
  refine IsAlgClosed.of_exists_root _ fun P hP hirr => ?_
  set n := P.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h
    have : P.degree ≤ 0 := by rw [Polynomial.degree_le_iff_coeff_zero]; intro m hm; exact
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← hn, h]; exact_mod_cast hm)
    exact hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (le_antisymm this (zero_le_degree_iff.mpr hirr.ne_zero)))
  choose f hf using fun j : Fin n => Ideal.Quotient.mk_surjective (I := eventuallyZeroIdeal U k) (P.coeff j)
  let q : ∀ i, (k i)[X] := fun i => X ^ n + ∑ j : Fin n, C (f j i) * X ^ (j : ℕ)
  have hdeg : ∀ i, (q i).degree ≠ 0 := by
    intro i
    have hlt := degree_sum_fin_lt (fun j : Fin n => f j i)
    have : (q i).degree = n := by
      show (X ^ n + ∑ j : Fin n, C (f j i) * X ^ (j : ℕ)).degree = n
      rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hlt), degree_X_pow]
    rw [this]; exact_mod_cast hn0
  choose r hr using fun i => IsAlgClosed.exists_root (q i) (hdeg i)
  refine ⟨mk U r, ?_⟩
  have hP : P = X ^ n + ∑ j : Fin n, C (P.coeff j) * X ^ (j : ℕ) := by
    conv_lhs => rw [hP.as_sum]
    rw [← hn, Fin.sum_univ_eq_sum_range (fun j => C (P.coeff j) * X ^ j) n]
  rw [hP]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  have hval : (mk U r) ^ n + ∑ j : Fin n, P.coeff j * (mk U r) ^ (j : ℕ) =
      mk U ((r ^ n + ∑ j : Fin n, f j * r ^ (j : ℕ))) := by
    simp only [map_add, map_pow, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hf j]
  rw [hval, ultraproduct_mk_eq_zero_iff₂]
  refine Filter.Eventually.of_forall fun i => ?_
  have := hr i
  simp only [q, IsRoot, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
  simpa [Finset.sum_apply] using this

end UltralimitFunctionField
end G
end PadicSections
