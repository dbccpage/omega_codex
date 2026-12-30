import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.LogarithmicDerivative

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open PowerSeries
noncomputable section
variable {K : Type} [Field K]

def linearFactorProduct (s : Multiset K) : Polynomial K := (s.map fun b => 1 - Polynomial.C b * Polynomial.X).prod

theorem linearFactorProduct_cons (b : K) (s : Multiset K) : linearFactorProduct (b ::ₘ s) = (1 - Polynomial.C b * Polynomial.X) * linearFactorProduct s := by
  rw [linearFactorProduct, Multiset.map_cons, Multiset.prod_cons, linearFactorProduct]

theorem P_coe (s : Multiset K) : (linearFactorProduct s : PowerSeries K) = (s.map fun b => 1 - C b * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [linearFactorProduct]
  | cons b s ih => rw [linearFactorProduct_cons, Multiset.map_cons, Multiset.prod_cons, ← ih]; simp

theorem natDegree_linearFactorProduct_le (s : Multiset K) : (linearFactorProduct s).natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [linearFactorProduct]
  | cons b s ih =>
    rw [linearFactorProduct_cons, Multiset.card_cons]
    have : (1 - Polynomial.C b * Polynomial.X : Polynomial K).natDegree ≤ 1 := by compute_degree
    have := Polynomial.natDegree_mul_le (p := 1 - Polynomial.C b * Polynomial.X) (q := linearFactorProduct s)
    omega

theorem P_eval (s : Multiset K) (x : K) : (linearFactorProduct s).eval x = (s.map fun b => 1 - b * x).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [linearFactorProduct]
  | cons b s ih => rw [linearFactorProduct_cons, Multiset.map_cons, Multiset.prod_cons, ← ih]; simp

theorem prod_X_sub_C_eq_mul_linearFactorProduct (s : Multiset K) (hs : ∀ r ∈ s, r ≠ 0) :
    (s.map fun r => Polynomial.X - Polynomial.C r).prod = Polynomial.C (s.map fun r => -r).prod * linearFactorProduct (s.map fun r => r⁻¹) := by
  induction s using Multiset.induction_on with
  | empty => simp [linearFactorProduct]
  | cons b s ih =>
    have hb : Polynomial.C b * Polynomial.C b⁻¹ = (1 : Polynomial K) := by
      rw [← map_mul, mul_inv_cancel₀ (hs b (Multiset.mem_cons_self b s)), map_one]
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, linearFactorProduct_cons,
      ih fun r hr => hs r (Multiset.mem_cons_of_mem hr), map_mul, map_neg]
    linear_combination (-Polynomial.X * Polynomial.C (s.map fun r => -r).prod * linearFactorProduct (s.map fun r => r⁻¹)) * hb

theorem exists_eq_linearFactorProduct [IsAlgClosed K] (P : Polynomial K) (h : P.eval 0 = 1) :
    ∃ s : Multiset K, s.card = P.natDegree ∧ P = linearFactorProduct s := by
  have hc : P.roots.card = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  rw [prod_X_sub_C_eq_mul_linearFactorProduct _ fun r hr e => by
    have := (Polynomial.mem_roots'.1 hr).2
    rw [e, Polynomial.IsRoot.def, h] at this
    exact one_ne_zero this, ← mul_assoc, ← map_mul] at h1
  have h2 := congrArg (Polynomial.eval 0) h1
  rw [h, Polynomial.eval_mul, Polynomial.eval_C, P_eval] at h2
  simp only [mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one] at h2
  rw [h2, map_one, one_mul] at h1
  exact ⟨_, by rw [Multiset.card_map, hc], h1.symm⟩

theorem exists_mk_eq_prod_one_sub_C_mul_X [IsAlgClosed K] (c : ℕ → K) (d : ℕ) (h0 : c 0 = 1) (hd : ∀ n : ℕ, d < n → c n = 0) :
    ∃ s : Multiset K, s.card ≤ d ∧ mk c = (s.map fun b => 1 - C b * X).prod := by
  have hco : ∀ n : ℕ, (trunc (d + 1) (mk c)).coeff n = c n := fun n => by
    rw [coeff_trunc, coeff_mk]
    split_ifs with h
    · rfl
    · exact (hd n (by omega)).symm
  obtain ⟨s, h1, h2⟩ := exists_eq_linearFactorProduct (trunc (d + 1) (mk c)) (by rw [← Polynomial.coeff_zero_eq_eval_zero, hco, h0])
  refine ⟨s, ?_, ?_⟩
  · rw [h1, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn; rw [hco, hd n hn]
  · rw [← P_coe, ← h2]
    ext n; rw [coeff_mk, Polynomial.coeff_coe, hco]

theorem coeff_prod_one_sub_C_mul_X_eq_zero (s : Multiset K) (n : ℕ) (hn : s.card < n) :
    coeff n (s.map fun b => 1 - C b * X).prod = 0 := by
  rw [← P_coe, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_linearFactorProduct_le s).trans_lt hn)

theorem sum_coeff_prod_one_sub_C_mul_X (s : Multiset K) (M : ℕ) (hM : s.card ≤ M) :
    ∑ n ∈ Finset.range (M + 1), coeff n (s.map fun b => 1 - C b * X).prod = (s.map fun b => 1 - b).prod := by
  have h := P_eval s 1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_linearFactorProduct_le s).trans hM))] at h
  simp only [one_pow, mul_one] at h
  rw [← h, ← P_coe]
  simp only [Polynomial.coeff_coe]

end
end AbsoluteGrothendieck.ClassGroupPTorsion
