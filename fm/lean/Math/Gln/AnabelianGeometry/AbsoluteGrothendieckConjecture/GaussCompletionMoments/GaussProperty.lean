import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.ClosedSubfields
import Gln.ForMathlib.Compatibility.MemLp

open MvPolynomial

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

def omitVarsQuotientSubfield (J : Set (Fin (d + 1))) : Subfield (MvRationalFunctionField K d) where
  carrier := {f | ∃ p q : MvPolynomial (Fin (d + 1)) K, p ∈ supported K Jᶜ ∧
    q ∈ supported K Jᶜ ∧ q ≠ 0 ∧ f = algebraMap _ _ p / algebraMap _ _ q}
  mul_mem' := by
    rintro x y ⟨p, q, hp, hq, hq0, rfl⟩ ⟨p', q', hp', hq', hq0', rfl⟩
    exact ⟨p * p', q * q', mul_mem hp hp', mul_mem hq hq', mul_ne_zero hq0 hq0',
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, one_mem _, one_mem _, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨p, q, hp, hq, hq0, rfl⟩ ⟨p', q', hp', hq', hq0', rfl⟩
    refine ⟨p * q' + q * p', q * q', add_mem (mul_mem hp hq') (mul_mem hq hp'), mul_mem hq hq',
      mul_ne_zero hq0 hq0', ?_⟩
    rw [div_add_div _ _ (algebraMap_fractionRing_mvPolynomial_ne_zero hq0) (algebraMap_fractionRing_mvPolynomial_ne_zero hq0'), map_add, map_mul, map_mul,
      map_mul]
  zero_mem' := ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨p, q, hp, hq, hq0, rfl⟩
    exact ⟨-p, q, neg_mem hp, hq, hq0, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro x ⟨p, q, hp, hq, hq0, rfl⟩
    by_cases hp0 : p = 0
    · exact ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, by simp [hp0]⟩
    · exact ⟨q, p, hq, hp, hp0, by rw [inv_div]⟩

theorem mem_omittedVarsSubfield_iff_exists_div (J : Set (Fin (d + 1))) (f : MvRationalFunctionField K d) : f ∈ omitVarsQuotientSubfield J ↔
    ∃ p q : MvPolynomial (Fin (d + 1)) K, p ∈ supported K Jᶜ ∧
      q ∈ supported K Jᶜ ∧ q ≠ 0 ∧ f = algebraMap _ _ p / algebraMap _ _ q := Iff.rfl

theorem sub_le_fr (J : Set (Fin (d + 1))) : omitVarsSubfield K d J ≤ omitVarsQuotientSubfield J := by
  refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
  · rintro _ ⟨c, rfl⟩
    refine ⟨algebraMap K _ c, 1, Subalgebra.algebraMap_mem _ c, one_mem _, one_ne_zero, ?_⟩
    rw [map_one, div_one, ← IsScalarTower.algebraMap_apply]
  · rintro _ ⟨l, hl, rfl⟩
    exact ⟨X l, 1, X_mem_supported.mpr hl, one_mem _, one_ne_zero, by rw [map_one, div_one]⟩

theorem coeff_eq_zero_of_mem_supported_compl {J : Set (Fin (d + 1))} {p : MvPolynomial (Fin (d + 1)) K}
    (hp : p ∈ supported K Jᶜ) {j : Fin (d + 1)} (hj : j ∈ J) {m : Fin (d + 1) →₀ ℕ}
    (hm : m j ≠ 0) : p.coeff m = 0 := by
  by_contra h
  have hv : j ∈ p.vars :=
    (mem_vars_iff_mem_support j).2 ⟨m, mem_support_iff.2 h, Finsupp.mem_support_iff.2 hm⟩
  exact (mem_supported.1 hp hv) hj

theorem mvPolyGaussNorm_coeff_le_sum_mul_X_pow {J : Set (Fin (d + 1))} {j : Fin (d + 1)} (hj : j ∈ J) (N : ℕ)
    (a : ℕ → MvPolynomial (Fin (d + 1)) K) (ha : ∀ k, a k ∈ supported K Jᶜ) (i : ℕ)
    (hi : i < N) :
    mvPolyGaussNorm K (a i) ≤ mvPolyGaussNorm K (∑ k ∈ Finset.range N, a k * X j ^ k) := by
  show mvGaussNorm (a i) ≤ mvGaussNorm _
  refine mvGaussNorm_le (mvGaussNorm_nonneg _) fun m => ?_
  by_cases hm : m j = 0
  · have h : (∑ k ∈ Finset.range N, a k * X j ^ k).coeff (m + Finsupp.single j i) =
        (a i).coeff m := by
      rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single i]
      · rw [X_pow_eq_monomial, CompatibilityTheory.MvPolynomial.coeff_mul_monomial', if_pos le_add_self, add_tsub_cancel_right,
          mul_one]
      · intro k _ hki
        rw [X_pow_eq_monomial, CompatibilityTheory.MvPolynomial.coeff_mul_monomial']
        split_ifs with hle
        · have hk := Finsupp.single_le_iff.1 hle
          rw [coeff_eq_zero_of_mem_supported_compl (ha k) hj (m := m + Finsupp.single j i - Finsupp.single j k) ?_,
            zero_mul]
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_eq_same, hm, zero_add] at hk ⊢
          omega
        · rfl
      · intro h; exact absurd (Finset.mem_range.2 hi) h
    (first | (unfold MvPolynomial.coeff at *; (rw [← h])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [← h])) | ((first | rewrite [← h] | (unfold MvPolynomial.coeff; rewrite [← h]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [← h]) | (have hh_ := h; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | (have hh_ := @h; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [← hh_]; clear hh_) | erw [← h] | simp only [← h] | skip); (try with_reducible rfl))); exact norm_coeff_le_mvGaussNorm _ _
  · (first | (unfold MvPolynomial.coeff at *; (rw [coeff_eq_zero_of_mem_supported_compl (ha i) hj hm, norm_zero])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_eq_zero_of_mem_supported_compl (ha i) hj hm, norm_zero])) | ((first | rewrite [coeff_eq_zero_of_mem_supported_compl (ha i) hj hm] | (unfold MvPolynomial.coeff; rewrite [coeff_eq_zero_of_mem_supported_compl (ha i) hj hm]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_eq_zero_of_mem_supported_compl (ha i) hj hm]) | (have hh_ := coeff_eq_zero_of_mem_supported_compl (ha i) hj hm; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_eq_zero_of_mem_supported_compl (ha i) hj hm; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_eq_zero_of_mem_supported_compl (ha i) hj hm] | simp only [coeff_eq_zero_of_mem_supported_compl (ha i) hj hm] | skip); (first | rewrite [norm_zero] | (unfold MvPolynomial.coeff; rewrite [norm_zero]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [norm_zero]) | (have hh_ := norm_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @norm_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [norm_zero] | simp only [norm_zero] | skip); (try with_reducible rfl))); exact mvGaussNorm_nonneg _

theorem gauss_ι (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J)
    (P : Polynomial (GaussCompletion K d))
    (hP : ∀ i, P.coeff i ∈ toGaussCompletion K d '' (omitVarsQuotientSubfield (K := K) J : Set (MvRationalFunctionField K d))) (i : ℕ) :
    ‖P.coeff i‖ ≤ ‖P.eval (gaussCompletionVar K d j)‖ := by
  by_cases hi : i < P.natDegree + 1
  swap
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact norm_nonneg _
  set N := P.natDegree + 1 with hN
  choose f hf hfP using hP
  have hf' := fun k => (mem_omittedVarsSubfield_iff_exists_div J (f k)).1 (hf k)
  choose p q hp hq hq0 hpq using hf'
  set Q := ∏ k ∈ Finset.range N, q k with hQ
  set a : ℕ → MvPolynomial (Fin (d + 1)) K :=
    fun k => p k * ∏ m ∈ (Finset.range N).erase k, q m with ha_def
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hq0 k
  have ha : ∀ k, a k ∈ supported K Jᶜ := fun k => mul_mem (hp k) (prod_mem fun m _ => hq m)
  have hfa : ∀ k < N, f k = algebraMap _ (MvRationalFunctionField K d) (a k) / algebraMap _ _ Q := by
    intro k hk
    have hE : algebraMap _ (MvRationalFunctionField K d) (∏ m ∈ (Finset.range N).erase k, q m) ≠ 0 :=
      algebraMap_fractionRing_mvPolynomial_ne_zero (Finset.prod_ne_zero_iff.2 fun m _ => hq0 m)
    rw [hpq k, hQ, ← Finset.mul_prod_erase (Finset.range N) q (Finset.mem_range.2 hk), ha_def]
    simp only [map_mul]
    rw [mul_div_mul_right _ _ hE]
  set F := ∑ k ∈ Finset.range N, a k * X j ^ k with hF
  have hsum : ∑ k ∈ Finset.range N, f k * (algebraMap _ (MvRationalFunctionField K d)
      (X j : MvPolynomial (Fin (d + 1)) K)) ^ k = algebraMap _ _ F / algebraMap _ _ Q := by
    rw [hF, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hfa k (Finset.mem_range.1 hk)]
    simp only [map_mul, map_pow, ha_def]
    ring
  have heval : P.eval (gaussCompletionVar K d j) = toGaussCompletion K d (algebraMap _ _ F / algebraMap _ _ Q) := by
    rw [Polynomial.eval_eq_sum_range, ← hsum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hfP k]
    rfl
  rw [← hfP i, hfa i hi, norm_ι_div _ _ hQ0, heval, norm_ι_div _ _ hQ0]
  exact div_le_div_of_nonneg_right (mvPolyGaussNorm_coeff_le_sum_mul_X_pow hj N a ha i hi) (mvGaussNorm_nonneg Q)

theorem gauss_E (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J)
    (P : Polynomial (GaussCompletion K d)) (hP : ∀ i, P.coeff i ∈ omitVarsClosure K d J) (i : ℕ) :
    ‖P.coeff i‖ ≤ ‖P.eval (gaussCompletionVar K d j)‖ := by
  by_cases hi : i < P.natDegree + 1
  swap
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact norm_nonneg _
  set N := P.natDegree + 1 with hN
  set θ := gaussCompletionVar K d j with hθ
  have key : ∀ ε > 0, ‖P.coeff i‖ ≤ max ‖P.eval θ‖ ε := by
    intro ε hε
    have happ : ∀ k, ∃ g ∈ toGaussCompletion K d '' (omitVarsQuotientSubfield (K := K) J : Set (MvRationalFunctionField K d)),
        dist (P.coeff k) g < ε := by
      intro k
      obtain ⟨g, ⟨f, hf, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 (hP k) ε hε
      exact ⟨_, ⟨f, sub_le_fr J hf, rfl⟩, hg⟩
    choose g hg hgd using happ
    set P' : Polynomial (GaussCompletion K d) :=
      ∑ k ∈ Finset.range N, Polynomial.C (g k) * Polynomial.X ^ k with hP'
    have hc' : ∀ k, P'.coeff k = if k < N then g k else 0 := by
      intro k
      simp only [hP', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Finset.sum_ite_eq, Finset.mem_range]
    have hP'c : ∀ k, P'.coeff k ∈ toGaussCompletion K d '' (omitVarsQuotientSubfield (K := K) J : Set (MvRationalFunctionField K d)) := by
      intro k
      rw [hc']
      split_ifs
      · exact hg k
      · exact ⟨0, zero_mem _, map_zero _⟩
    have hG := gauss_ι J j hj P' hP'c i
    have hd : ‖P'.eval θ - P.eval θ‖ ≤ ε := by
      have e1 : P.eval θ = ∑ k ∈ Finset.range N, P.coeff k * θ ^ k :=
        Polynomial.eval_eq_sum_range _
      have e2 : P'.eval θ = ∑ k ∈ Finset.range N, g k * θ ^ k := by
        simp only [hP', Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
      rw [e1, e2, ← Finset.sum_sub_distrib]
      obtain ⟨k, -, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.range N)
        (fun k => g k * θ ^ k - P.coeff k * θ ^ k)
      refine hle.trans ?_
      rw [← sub_mul, norm_mul, norm_pow, hθ, norm_gaussCompletionVar, one_pow, mul_one, norm_sub_rev,
        ← dist_eq_norm]
      exact (hgd k).le
    have h1 : ‖P.coeff i‖ ≤ max ‖P'.coeff i‖ ‖P.coeff i - P'.coeff i‖ := by
      have := IsUltrametricDist.norm_add_le_max (P'.coeff i) (P.coeff i - P'.coeff i)
      rwa [add_sub_cancel] at this
    have h2 : ‖P.coeff i - P'.coeff i‖ < ε := by
      rw [hc', if_pos hi, ← dist_eq_norm]; exact hgd i
    have h3 : ‖P'.eval θ‖ ≤ max ‖P.eval θ‖ ‖P'.eval θ - P.eval θ‖ := by
      have := IsUltrametricDist.norm_add_le_max (P.eval θ) (P'.eval θ - P.eval θ)
      rwa [add_sub_cancel] at this
    refine h1.trans (max_le ?_ ?_)
    · exact hG.trans (h3.trans (max_le (le_max_left _ _) (hd.trans (le_max_right _ _))))
    · exact h2.le.trans (le_max_right _ _)
  by_contra hlt
  rw [not_le] at hlt
  have hpos := norm_nonneg (P.eval θ)
  have := key ((‖P.eval θ‖ + ‖P.coeff i‖) / 2) (by linarith)
  exact absurd this (not_le.2 (max_lt (by linarith) (by linarith)))

theorem dense_E (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (hj : j ∈ J)
    (x : GaussCompletion K d) (hx : x ∈ omitVarsClosure K d (J \ {j})) (ε : ℝ) (hε : 0 < ε) :
    ∃ P Q : Polynomial (GaussCompletion K d), (∀ i, P.coeff i ∈ omitVarsClosure K d J) ∧
      (∀ i, Q.coeff i ∈ omitVarsClosure K d J) ∧ Q.eval (gaussCompletionVar K d j) ≠ 0 ∧
      ‖x - P.eval (gaussCompletionVar K d j) / Q.eval (gaussCompletionVar K d j)‖ < ε := by
  obtain ⟨_, ⟨f, hf, rfl⟩, hfd⟩ := Metric.mem_closure_iff.1 hx ε hε
  have hle : omitVarsSubfield K d (J \ {j}) ≤
      (polyQuotientSubfield (omitVarsClosureSubfield (K := K) J) (gaussCompletionVar K d j)).comap (toGaussCompletion K d) := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact le_fs _ _ ((mem_ESub J _).2 (gaussCompletionConst_mem_E J c))
    · rintro _ ⟨l, hl, rfl⟩
      by_cases hlj : l = j
      · subst hlj; exact th_mem_fs _ _
      · have hlJ : l ∉ J := fun h => hl ⟨h, hlj⟩
        exact le_fs _ _ ((mem_ESub J _).2 (gaussCompletionVar_mem_E J l hlJ))
  obtain ⟨P, Q, hP, hQ, hQ0, h⟩ := (mem_polyQuotientSubfield_iff _ _ _).1 (hle hf)
  refine ⟨P, Q, fun i => (mem_ESub J _).1 (hP i), fun i => (mem_ESub J _).1 (hQ i),
    hQ0, ?_⟩
  rw [← eq_div_of_mul_eq hQ0 h, ← dist_eq_norm]
  exact hfd

end
