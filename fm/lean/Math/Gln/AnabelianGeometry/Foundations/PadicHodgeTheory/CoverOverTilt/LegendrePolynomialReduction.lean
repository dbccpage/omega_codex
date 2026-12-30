import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverOverTilt.UltrametricSums
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
section U
variable {S : Type} [NormedField S]

def HasCoeffsInSubring (T : Subring S) (A : Polynomial S) : Prop := ∀ n, A.coeff n ∈ T

variable {T : Subring S}

theorem hasCoeffsInSubring_add {A B : Polynomial S} (hA : HasCoeffsInSubring T A) (hB : HasCoeffsInSubring T B) :
    HasCoeffsInSubring T (A + B) := fun n => by rw [coeff_add]; exact add_mem (hA n) (hB n)

theorem hasCoeffsInSubring_mul {A B : Polynomial S} (hA : HasCoeffsInSubring T A) (hB : HasCoeffsInSubring T B) :
    HasCoeffsInSubring T (A * B) := fun n => by
  rw [coeff_mul]; exact Subring.sum_mem _ fun p _ => mul_mem (hA _) (hB _)

theorem hasCoeffsInSubring_C {c : S} (hc : c ∈ T) : HasCoeffsInSubring T (C c) := fun n => by
  rw [coeff_C]; split_ifs; exacts [hc, zero_mem _]

theorem hasCoeffsInSubring_X : HasCoeffsInSubring T (X : Polynomial S) := fun n => by
  rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _]

theorem hasCoeffsInSubring_pow {A : Polynomial S} (hA : HasCoeffsInSubring T A) (m : ℕ) : HasCoeffsInSubring T (A ^ m) := by
  induction m with
  | zero => rw [pow_zero, ← C_1]; exact hasCoeffsInSubring_C (one_mem _)
  | succ m ih => rw [pow_succ]; exact hasCoeffsInSubring_mul ih hA

theorem hasCoeffsInSubring_sum {ι : Type} (s : Finset ι) (A : ι → Polynomial S) (h : ∀ i ∈ s, HasCoeffsInSubring T (A i)) :
    HasCoeffsInSubring T (∑ i ∈ s, A i) := fun n => by
  rw [finsetSum_coeff]; exact Subring.sum_mem _ fun i hi => h i hi n

theorem hasCoeffsInSubring_zero : HasCoeffsInSubring T (0 : Polynomial S) := fun n => by simp

variable [IsUltrametricDist S]

theorem norm_eval_eq_pow_natDegree_of_one_lt (hT : ∀ c ∈ T, c ≠ 0 → ‖c‖ = 1) {A : Polynomial S} (hA : HasCoeffsInSubring T A) (hA0 : A ≠ 0)
    {x : S} (hx : 1 < ‖x‖) :
    ‖A.leadingCoeff‖ = 1 ∧ ‖A.eval x - A.leadingCoeff * x ^ A.natDegree‖ < ‖x‖ ^ A.natDegree ∧
      ‖A.eval x‖ = ‖x‖ ^ A.natDegree := by
  have hc : ∀ n, ‖A.coeff n‖ ≤ 1 := fun n => by
    by_cases h : A.coeff n = 0
    · rw [h, norm_zero]; exact zero_le_one
    · exact (hT _ (hA n) h).le
  have hL : ‖A.leadingCoeff‖ = 1 := hT _ (hA _) (leadingCoeff_ne_zero.2 hA0)
  have hrest : ‖A.eval x - A.leadingCoeff * x ^ A.natDegree‖ < ‖x‖ ^ A.natDegree := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff, add_sub_cancel_right]
    apply norm_sum_lt_of_forall_norm_lt _ _ (pow_pos (lt_trans zero_lt_one hx) _)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow]
    calc ‖A.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i := mul_le_mul_of_nonneg_right (hc i) (pow_nonneg (norm_nonneg _) _)
      _ < ‖x‖ ^ A.natDegree := by rw [one_mul]; exact pow_lt_pow_right₀ hx hi
  refine ⟨hL, hrest, ?_⟩
  have e : A.eval x = A.leadingCoeff * x ^ A.natDegree + (A.eval x - A.leadingCoeff * x ^ A.natDegree) := by ring
  rw [e, norm_add_eq_left_of_norm_lt₃, norm_mul, hL, one_mul, norm_pow]
  rw [norm_mul, hL, one_mul, norm_pow]; exact hrest

theorem exists_eval_eq_add_mul_on_legendre (P : MvPolynomial (Fin 2) S) (hP : ∀ d, P.coeff d ∈ T) {t : S} (ht : t ∈ T) :
    ∃ A B : Polynomial S, HasCoeffsInSubring T A ∧ HasCoeffsInSubring T B ∧ ∀ x y : S, y ^ 2 = x * (x - 1) * (x - t) →
      MvPolynomial.eval ![x, y] P = A.eval x + y * B.eval x := by
  set f : Polynomial S := X * (X - 1) * (X - C t) with hf
  have hfc : HasCoeffsInSubring T f := by
    have e : f = X * (X + C (-1)) * (X + C (-t)) := by rw [hf]; simp [sub_eq_add_neg]
    rw [e]
    exact hasCoeffsInSubring_mul (hasCoeffsInSubring_mul hasCoeffsInSubring_X (hasCoeffsInSubring_add hasCoeffsInSubring_X
      (hasCoeffsInSubring_C (neg_mem (one_mem _))))) (hasCoeffsInSubring_add hasCoeffsInSubring_X (hasCoeffsInSubring_C (neg_mem ht)))
  let term : (Fin 2 →₀ ℕ) → Polynomial S := fun d => C (P.coeff d) * X ^ (d 0) * f ^ (d 1 / 2)
  have hterm : ∀ d, HasCoeffsInSubring T (term d) := fun d =>
    hasCoeffsInSubring_mul (hasCoeffsInSubring_mul (hasCoeffsInSubring_C (hP d)) (hasCoeffsInSubring_pow hasCoeffsInSubring_X _))
      (hasCoeffsInSubring_pow hfc _)
  refine ⟨∑ d ∈ P.support, if Even (d 1) then term d else 0, ∑ d ∈ P.support, if Even (d 1) then 0 else term d,
    hasCoeffsInSubring_sum _ _ fun d _ => ?_, hasCoeffsInSubring_sum _ _ fun d _ => ?_, ?_⟩
  · split_ifs; exacts [hterm d, hasCoeffsInSubring_zero]
  · split_ifs; exacts [hasCoeffsInSubring_zero, hterm d]
  intro x y hy
  have hfx : f.eval x = y ^ 2 := by rw [hf, hy]; simp
  rw [MvPolynomial.eval_eq', eval_finset_sum, eval_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hd := Nat.div_add_mod (d 1) 2
  rcases Nat.even_or_odd (d 1) with he | ho
  · have hm : d 1 % 2 = 0 := Nat.even_iff.1 he
    rw [if_pos he, if_pos he, eval_zero, mul_zero, add_zero]
    simp only [term, eval_mul, eval_C, eval_pow, eval_X, hfx]
    rw [← pow_mul]
    conv_lhs => rw [← hd, hm, add_zero]
    ring
  · have hm : d 1 % 2 = 1 := Nat.odd_iff.1 ho
    have hne : ¬ Even (d 1) := Nat.not_even_iff_odd.2 ho
    rw [if_neg hne, if_neg hne, eval_zero, zero_add]
    simp only [term, eval_mul, eval_C, eval_pow, eval_X, hfx]
    rw [← pow_mul]
    conv_lhs => rw [← hd, hm, pow_succ]
    ring

end U
end PadicSections.G.LocalCurveModels
