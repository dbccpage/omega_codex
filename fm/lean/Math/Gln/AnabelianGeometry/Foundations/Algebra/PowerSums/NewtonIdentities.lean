import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
open Finset Polynomial
namespace PadicSections.G.FunctionFieldLanglands
private theorem newton_identity_esymm (A : Multiset ℂ) (k : ℕ) : k * A.esymm k = (-1) ^ (k + 1) *
    ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * A.esymm a.1 * (A.map (· ^ a.2)).sum := by
  classical
  have h := congrArg (MvPolynomial.aeval (R := ℂ) (fun x : A.ToType => (x : ℂ))) (MvPolynomial.mul_esymm_eq_sum A.ToType ℂ k)
  have e : ∀ n, MvPolynomial.aeval (R := ℂ) (fun x : A.ToType => (x : ℂ)) (MvPolynomial.psum A.ToType ℂ n) = (A.map (· ^ n)).sum := by
    intro n
    rw [← Multiset.map_univ A (· ^ n)]
    simp [MvPolynomial.psum]
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm, e,
    Multiset.map_univ_coe] using h
private theorem exists_norm_esymm_le_of_powerSum_le (C : ℝ) (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ A : Multiset ℂ, (∀ i, 1 ≤ i → i ≤ m → ‖(A.map (· ^ i)).sum‖ ≤ C) →
    ∀ j ≤ m, ‖A.esymm j‖ ≤ B := by
  induction m with
  | zero => exact ⟨1, zero_le_one, fun A _ j hj => by obtain rfl : j = 0 := by omega
                                                      simp [Multiset.esymm]⟩
  | succ m ih =>
    obtain ⟨B, hB, H⟩ := ih
    refine ⟨max B (∑ a ∈ antidiagonal (m + 1) with a.1 < m + 1, B * C), le_max_of_le_left hB, fun A hA j hj => ?_⟩
    have H' := H A fun i a b => hA i a (by omega)
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact le_max_of_le_left (H' j (by omega))
    refine le_max_of_le_right ?_
    have h1 := congrArg norm (newton_identity_esymm A (m + 1))
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast] at h1
    have h2 : ‖A.esymm (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) * ‖A.esymm (m + 1)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos m)
    refine h2.trans (h1.le.trans (norm_sum_le_of_le _ fun a ha => ?_))
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (H' _ (by omega)) (hA _ (by omega) (by omega)) (norm_nonneg _) hB
theorem newtonPowerSumsBoundRoots_holds : NewtonPowerSumsBoundRoots := by
  intro k C
  obtain ⟨B, hB, H⟩ := exists_norm_esymm_le_of_powerSum_le C k
  lift B to NNReal using hB
  refine ⟨B + 1, fun A hk hA a ha => ?_⟩
  have hm := monic_multisetProd_X_sub_C A
  have hr : (A.map fun t => X - Polynomial.C t).prod.IsRoot a :=
    isRoot_of_mem_roots (by rwa [roots_multiset_prod_X_sub_C])
  have h1 := (hr.norm_lt_cauchyBound hm.ne_zero).le
  rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, natDegree_multiset_prod_X_sub_C_eq_card] at h1
  have h2 : ‖a‖₊ ≤ B + 1 := h1.trans (add_le_add_left (Finset.sup_le fun i hi => by
    rw [Multiset.prod_X_sub_C_coeff A (mem_range.1 hi).le, nnnorm_mul, nnnorm_pow, nnnorm_neg, nnnorm_one, one_pow, one_mul]
    exact_mod_cast H A hA _ (by omega)) _)
  exact_mod_cast h2
end PadicSections.G.FunctionFieldLanglands
