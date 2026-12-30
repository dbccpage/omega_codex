import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

theorem exists_fin_prod_eq_multiset_prod {F T : Type} [CommMonoid F] [Zero T] (g : T → F) (hg : g 0 = 1) (s : Multiset T) :
    ∀ M, Multiset.card s ≤ M → ∃ y : Fin M → T, (∀ i, y i = 0 ∨ y i ∈ s) ∧ ∏ i, g (y i) = (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => intro M _; exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simp [hg]⟩
  | cons a s ih =>
    intro M hM
    rw [Multiset.card_cons] at hM
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    obtain ⟨y', hy', hp⟩ := ih M' (by omega)
    refine ⟨Fin.cons a y', fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact Or.inr (Multiset.mem_cons_self _ _)
      · simp only [Fin.cons_succ]
        rcases hy' i with h | h
        · exact Or.inl h
        · exact Or.inr (Multiset.mem_cons_of_mem h)
    · rw [Fin.prod_univ_succ, Multiset.map_cons, Multiset.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, hp]

theorem exists_eq_prod_one_sub_C_mul_X {F : Type} [Field F] [IsAlgClosed F] (M : ℕ) (a : ℕ → F) :
    ∃ y : Fin M → F, (∀ i, y i = 0 ∨ (y i ≠ 0 ∧ 1 + ∑ k ∈ Finset.range M, a k * (y i)⁻¹ ^ (k + 1) = 0)) ∧
      (1 + ∑ k ∈ Finset.range M, C (a k) * X ^ (k + 1) : F[X]) = ∏ i, (1 - C (y i) * X) := by
  set P : F[X] := 1 + ∑ k ∈ Finset.range M, C (a k) * X ^ (k + 1) with hP
  have ev : ∀ x, P.eval x = 1 + ∑ k ∈ Finset.range M, a k * x ^ (k + 1) := by
    intro x; simp [hP, eval_finsetSum]
  have h0 : P.eval 0 = 1 := by rw [ev]; simp
  have hdeg : P.natDegree ≤ M := by
    rw [hP]
    exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.1 hk)))
  have hP0 : P ≠ 0 := fun e => by rw [e, eval_zero] at h0; exact zero_ne_one h0
  have hr0 : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr e
    subst e
    have := (mem_roots hP0).1 hr
    rw [IsRoot, h0] at this; exact one_ne_zero this
  have hprod : (P.roots.map fun r => X - C r) = P.roots.map fun r => C (-r) * (1 - C r⁻¹ * X) := by
    refine Multiset.map_congr rfl fun r hr => ?_
    have := hr0 r hr
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ this, C_neg, map_neg, C_1]; ring
  have hP' := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  rw [hprod, Multiset.prod_map_mul] at hP'
  set Q := (P.roots.map fun r => (1 : F[X]) - C r⁻¹ * X).prod with hQ
  have hQ0 : Q.eval 0 = 1 := by
    rw [hQ, eval_multiset_prod, Multiset.map_map]
    simp
  have hc : (P.roots.map fun r => C (-r)).prod = C ((P.roots.map fun r => -r).prod) := by
    rw [map_multiset_prod, Multiset.map_map]; rfl
  rw [hc, ← mul_assoc, ← C_mul] at hP'
  have hu : P.leadingCoeff * (P.roots.map fun r => -r).prod = 1 := by
    have := congrArg (eval 0) hP'
    rw [eval_mul, eval_C, hQ0, mul_one, h0] at this; exact this
  rw [hu, C_1, one_mul] at hP'
  obtain ⟨y, hy, hyp⟩ := exists_fin_prod_eq_multiset_prod (fun y : F => (1 : F[X]) - C y * X) (by simp) (P.roots.map fun r => r⁻¹) M
    ((Multiset.card_map _ _).trans_le ((card_roots' P).trans hdeg))
  refine ⟨y, fun i => ?_, ?_⟩
  · rcases hy i with h | h
    · exact Or.inl h
    · right
      obtain ⟨r, hr, e⟩ := Multiset.mem_map.1 h
      rw [← e, inv_inv]
      refine ⟨inv_ne_zero (hr0 r hr), ?_⟩
      rw [← ev]; exact (mem_roots hP0).1 hr
  · rw [hyp, Multiset.map_map]
    exact hP'.symm

theorem norm_pow_le_of_reciprocal_root {S : Type} [NormedField S] [IsUltrametricDist S] (M : ℕ) (a : ℕ → S) (t : ℝ) (ht : t < 1)
    (ha : ∀ k, ‖a k‖ ≤ t) (y : S) (hy : y ≠ 0) (h : 1 + ∑ k ∈ Finset.range M, a k * y⁻¹ ^ (k + 1) = 0) :
    ‖y‖ ^ M ≤ t := by
  by_contra hc
  push Not at hc
  have e : y ^ M + ∑ k ∈ Finset.range M, a k * y ^ (M - (k + 1)) = 0 := by
    have := congrArg (· * y ^ M) h
    simp only [add_mul, Finset.sum_mul, one_mul, zero_mul] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [show y ^ M = y ^ (M - (k + 1)) * y ^ (k + 1) by rw [← pow_add]; congr 1; omega]
    have hw : y⁻¹ ^ (k + 1) * y ^ (k + 1) = 1 := by rw [← mul_pow, inv_mul_cancel₀ hy, one_pow]
    linear_combination (-(a k * y ^ (M - (k + 1)))) * hw
  have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hlt : ∀ k ∈ Finset.range M, ‖a k * y ^ (M - (k + 1))‖ < ‖y ^ M‖ := by
    intro k hk
    rw [norm_mul, norm_pow, norm_pow]
    rcases le_or_gt ‖y‖ 1 with h1 | h1
    · calc ‖a k‖ * ‖y‖ ^ (M - (k + 1)) ≤ ‖a k‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) h1) (norm_nonneg _)
        _ ≤ t := by rw [mul_one]; exact ha k
        _ < ‖y‖ ^ M := hc
    · calc ‖a k‖ * ‖y‖ ^ (M - (k + 1)) ≤ t * ‖y‖ ^ (M - (k + 1)) :=
            mul_le_mul_of_nonneg_right (ha k) (by positivity)
        _ < 1 * ‖y‖ ^ (M - (k + 1)) := mul_lt_mul_of_pos_right ht (by positivity)
        _ ≤ ‖y‖ ^ M := by rw [one_mul]; exact pow_le_pow_right₀ h1.le (by omega)
  have hs : ‖∑ k ∈ Finset.range M, a k * y ^ (M - (k + 1))‖ < ‖y ^ M‖ := by
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.range M)
      (fun k => a k * y ^ (M - (k + 1)))
    rcases (Finset.range M).eq_empty_or_nonempty with h0 | h0
    · rw [h0, Finset.sum_empty, norm_zero]; exact norm_pos_iff.2 (pow_ne_zero _ hy)
    · exact hle.trans_lt (hlt i (hi h0))
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hs.ne'
  rw [e, norm_zero, max_eq_left hs.le] at this
  exact (pow_ne_zero M hy) (norm_eq_zero.1 this.symm)
