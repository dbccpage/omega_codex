import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.BasePoints

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 Polynomial

noncomputable section

section Root
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_sub_le_max_norm₄ (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_coeff_prod_linear_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (A L : ι → K) (ρ : ι → ℝ) (C1 : ℝ)
    (hC : 0 ≤ C1) (hA : ∀ i ∈ s, ‖A i‖ ≤ ρ i) (hL : ∀ i ∈ s, ‖L i‖ ≤ C1 * ρ i) :
    ∀ k ≤ s.card, ‖(∏ i ∈ s, (X * C (A i) - C (L i))).coeff k‖ ≤ (∏ i ∈ s, ρ i) * C1 ^ (s.card - k) := by
  induction s using Finset.induction_on with
  | empty => intro k hk; simp at hk; subst hk; simp
  | insert a s ha ih =>
    have hA' : ∀ i ∈ s, ‖A i‖ ≤ ρ i := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hL' : ∀ i ∈ s, ‖L i‖ ≤ C1 * ρ i := fun i hi => hL i (Finset.mem_insert_of_mem hi)
    have ih' := ih hA' hL'
    have hAa := hA a (Finset.mem_insert_self a s)
    have hLa := hL a (Finset.mem_insert_self a s)
    have hρa : 0 ≤ ρ a := (norm_nonneg _).trans hAa
    have hρs : 0 ≤ ∏ i ∈ s, ρ i := Finset.prod_nonneg fun i hi => (norm_nonneg _).trans (hA' i hi)
    set Q := ∏ i ∈ s, (X * C (A i) - C (L i)) with hQ
    have hQd : Q.natDegree ≤ s.card := by
      refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans (by
        rw [natDegree_X, natDegree_C])) (by rw [natDegree_C]; exact zero_le_one))
    intro k hk
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha, ← hQ]
    rw [Finset.card_insert_of_notMem ha] at hk
    have he : (X * C (A a) - C (L a)) * Q = X * (C (A a) * Q) - C (L a) * Q := by ring
    rw [he, coeff_sub, coeff_C_mul]
    have hB0 : 0 ≤ ρ a * ∏ i ∈ s, ρ i := mul_nonneg hρa hρs
    rcases k with _ | j
    · rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      have h1 := ih' 0 (Nat.zero_le _)
      calc ‖L a‖ * ‖Q.coeff 0‖ ≤ (C1 * ρ a) * ((∏ i ∈ s, ρ i) * C1 ^ (s.card - 0)) :=
            mul_le_mul hLa h1 (norm_nonneg _) (mul_nonneg hC hρa)
        _ = ρ a * (∏ i ∈ s, ρ i) * C1 ^ (s.card + 1 - 0) := by
            rw [Nat.sub_zero, Nat.sub_zero, pow_succ]; ring
    · rw [coeff_X_mul, coeff_C_mul]
      refine (norm_sub_le_max_norm₄ _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        have h1 := ih' j (by omega)
        calc ‖A a‖ * ‖Q.coeff j‖ ≤ ρ a * ((∏ i ∈ s, ρ i) * C1 ^ (s.card - j)) :=
              mul_le_mul hAa h1 (norm_nonneg _) hρa
          _ = ρ a * (∏ i ∈ s, ρ i) * C1 ^ (s.card + 1 - (j + 1)) := by
              rw [show s.card + 1 - (j + 1) = s.card - j by omega]; ring
      · rw [norm_mul]
        by_cases hj : j + 1 ≤ s.card
        · have h1 := ih' (j + 1) hj
          calc ‖L a‖ * ‖Q.coeff (j + 1)‖ ≤ (C1 * ρ a) * ((∏ i ∈ s, ρ i) * C1 ^ (s.card - (j + 1))) :=
                mul_le_mul hLa h1 (norm_nonneg _) (mul_nonneg hC hρa)
            _ = ρ a * (∏ i ∈ s, ρ i) * C1 ^ (s.card + 1 - (j + 1)) := by
                rw [show s.card + 1 - (j + 1) = s.card - (j + 1) + 1 by omega, pow_succ]; ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, mul_zero]
          exact mul_nonneg hB0 (pow_nonneg hC _)

theorem coeff_prod_linear_card {ι : Type*} (s : Finset ι) (A L : ι → K) :
    (∏ i ∈ s, (X * C (A i) - C (L i))).coeff s.card = ∏ i ∈ s, A i ∧
      ∀ k, s.card < k → (∏ i ∈ s, (X * C (A i) - C (L i))).coeff k = 0 := by
  have hd : ∀ i ∈ s, (X * C (A i) - C (L i)).natDegree ≤ 1 := fun i _ =>
    (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans (by
      rw [natDegree_X, natDegree_C])) (by rw [natDegree_C]; exact zero_le_one))
  refine ⟨?_, fun k hk => coeff_eq_zero_of_natDegree_lt ?_⟩
  · have := coeff_prod_of_natDegree_le (s := s) (fun i => X * C (A i) - C (L i)) 1 hd
    rw [mul_one] at this
    rw [this]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [coeff_sub, coeff_X_mul, coeff_C_zero, coeff_C]; simp
  · refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans ?_) hk
    exact (Finset.sum_le_sum hd).trans (by simp)

theorem norm_root_le_of_leadingCoeff_dominates (P : K[X]) (d : ℕ) (hdeg : ∀ k, d < k → P.coeff k = 0) (M C1 : ℝ) (hM : 0 < M)
    (hC : 0 ≤ C1) (htop : ‖P.coeff d‖ = M) (hco : ∀ k < d, ‖P.coeff k‖ ≤ M * C1 ^ (d - k))
    (r : K) (hr : P.eval r = 0) : ‖r‖ ≤ C1 := by
  by_contra hlt
  push Not at hlt
  have hnd : P.natDegree < d + 1 := by
    by_contra h
    push Not at h
    have h1 : P.natDegree ≠ 0 := by omega
    have h2 := hdeg P.natDegree (by omega)
    have h3 : P ≠ 0 := by rintro rfl; simp at h1
    exact h3 (leadingCoeff_eq_zero.mp h2)
  rw [eval_eq_sum_range' hnd, Finset.sum_range_succ] at hr
  have hr0 : 0 < ‖r‖ := hC.trans_lt hlt
  have htopn : ‖P.coeff d * r ^ d‖ = M * ‖r‖ ^ d := by rw [norm_mul, norm_pow, htop]
  have hlt' : ‖∑ k ∈ Finset.range d, P.coeff k * r ^ k‖ < ‖P.coeff d * r ^ d‖ := by
    rw [htopn]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp; exact hM
    obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.range d)
      (fun k => ‖P.coeff k * r ^ k‖) (Finset.nonempty_range_iff.mpr hd.ne')
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun k hk => hmax k hk) ?_
    have hk0d : k0 < d := Finset.mem_range.mp hk0
    rw [norm_mul, norm_pow]
    calc ‖P.coeff k0‖ * ‖r‖ ^ k0 ≤ M * C1 ^ (d - k0) * ‖r‖ ^ k0 :=
          mul_le_mul_of_nonneg_right (hco k0 hk0d) (pow_nonneg (norm_nonneg _) _)
      _ < M * ‖r‖ ^ (d - k0) * ‖r‖ ^ k0 := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hM) (pow_pos hr0 _)
          exact pow_lt_pow_left₀ hlt hC (by omega)
      _ = M * ‖r‖ ^ d := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk0d.le]
  have hne : ‖∑ k ∈ Finset.range d, P.coeff k * r ^ k‖ ≠ ‖P.coeff d * r ^ d‖ := hlt'.ne
  have h4 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [hr, norm_zero, max_eq_right hlt'.le, htopn] at h4
  exact (mul_pos hM (pow_pos hr0 d)).ne' h4.symm

end Root

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
