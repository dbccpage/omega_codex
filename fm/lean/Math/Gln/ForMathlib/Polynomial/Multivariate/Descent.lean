import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

namespace MvPolynomial

theorem exists_map_eq_smul {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S] (N : Submonoid R)
    [IsLocalization N S] (P : MvPolynomial σ S) :
    ∃ n ∈ N, ∃ Q : MvPolynomial σ R, Q.map (algebraMap R S) = n • P := by
  let := algebraMvPolynomial (σ := σ) (R := R) (S := S)
  obtain ⟨⟨Q, _, n, hn, rfl⟩, eq⟩ := IsLocalization.surj (N.map (C (σ := σ))) P
  exact ⟨n, hn, Q, by simpa [mul_comm, Algebra.smul_def] using eq.symm⟩

variable (k : Type*) {L σ : Type*} [Field k] [CommRing L] [Algebra k L] (f : MvPolynomial σ L)

theorem exists_linearIndependent_eq_sum_smul_map :
    ∃ (n : ℕ) (e : Fin n → L) (g : Fin n → MvPolynomial σ k), LinearIndependent k e ∧
      (∀ i, (g i).support ⊆ f.support) ∧ f = ∑ i, e i • map (algebraMap k L) (g i) := by
  classical
  obtain ⟨e, -, span_eq, independent⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq k (f.coeffs : Set L)
  have expand (m) (hm : m ∈ f.support) : ∃ c : _ → k, ∑ i, c i • e i = f.coeff m := by
    rw [← Submodule.mem_span_range_iff_exists_fun, span_eq]
    exact Submodule.subset_span (coeff_mem_coeffs m (mem_support_iff.1 hm))
  choose! c hc using expand
  refine ⟨_, e, fun i => ∑ m ∈ f.support, monomial m (c m i), independent, fun i m => ?_, ?_⟩
  · simp +contextual [coeff_monomial]
  · ext m
    by_cases hm : f.coeff m = 0
    · simp [coeff_monomial, hm]
    · simpa [coeff_sum, coeff_monomial, hm, Algebra.smul_def, mul_comm] using
        (hc m (mem_support_iff.2 hm)).symm

variable {f}

theorem exists_aeval_ne_zero_imp_eval_ne_zero {x : σ → L} (ne : eval x f ≠ 0) :
    ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧ aeval x g ≠ 0 ∧
      ∀ y : σ → k, aeval y g ≠ 0 → eval (algebraMap k L ∘ y) f ≠ 0 := by
  obtain ⟨n, e, g, independent, support, expand⟩ := f.exists_linearIndependent_eq_sum_smul_map k
  have value (x : σ → L) : eval x f = ∑ i, aeval x (g i) * e i := by
    simp only [expand, map_sum, smul_eval, eval_map, aeval_def, mul_comm]
  obtain ⟨i, -, term_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((value x).symm.trans_ne ne)
  refine ⟨g i, support i, left_ne_zero_of_mul term_ne, fun y ↦ mt fun zero ↦ ?_⟩
  have relation : ∑ i, aeval y (g i) • e i = 0 := by
    simpa only [value, aeval_algebraMap_apply, Algebra.smul_def] using zero
  exact Fintype.linearIndependent_iff.1 independent _ relation i

theorem exists_eval_eq_dual (π : Module.Dual k L) : ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧
    ∀ y : σ → k, eval y g = π (eval (algebraMap k L ∘ y) f) := by
  classical
  refine ⟨∑ m ∈ f.support, monomial m (π (f.coeff m)), fun m => ?_, fun y => ?_⟩
  · simp +contextual [coeff_monomial]
  · simp [eval_eq _ f, eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, mul_comm,
      ← Algebra.smul_def]
    all_goals
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [mul_comm (f.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end MvPolynomial
