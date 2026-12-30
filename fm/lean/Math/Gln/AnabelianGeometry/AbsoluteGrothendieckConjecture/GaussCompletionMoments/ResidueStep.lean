import Mathlib

noncomputable section

open Polynomial

section UltrametricPolynomialResidue

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem ultrametric_norm_sub_le_max₅ (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem norm_sub_lt_one_of_norm_lt_one {a b : F} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 :=
  lt_of_le_of_lt (ultrametric_norm_sub_le_max₅ a b) (max_lt ha hb)

theorem norm_add_lt_one_of_norm_lt_one₂ {a b : F} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

theorem norm_add_eq_one_of_eq_one_of_lt_one {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a + b‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [ha]; exact hb.ne'), ha]
  exact max_eq_left hb.le

theorem norm_coeff_mul_le_one₃ {A B : F[X]} (hA : ∀ i, ‖A.coeff i‖ ≤ 1) (hB : ∀ i, ‖B.coeff i‖ ≤ 1) :
    ∀ i, ‖(A * B).coeff i‖ ≤ 1 := by
  intro i
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro x _
  rw [norm_mul]
  exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _)

theorem norm_coeff_mul_lt_one {A B : F[X]} (hA : ∀ i, ‖A.coeff i‖ ≤ 1) (hB : ∀ i, ‖B.coeff i‖ < 1) :
    ∀ i, ‖(A * B).coeff i‖ < 1 := by
  intro i
  rw [coeff_mul]
  obtain ⟨x, -, hx⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, i), by simp⟩ : (Finset.HasAntidiagonal.antidiagonal i : Finset (ℕ × ℕ)).Nonempty) (fun x => A.coeff x.1 * B.coeff x.2)
  refine lt_of_le_of_lt hx ?_
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_right (hA _) (norm_nonneg _) (hB _)

theorem norm_coeff_sub_lt_one {A B : F[X]} (hA : ∀ i, ‖A.coeff i‖ < 1) (hB : ∀ i, ‖B.coeff i‖ < 1) :
    ∀ i, ‖(A - B).coeff i‖ < 1 := fun i => by
  rw [coeff_sub]; exact norm_sub_lt_one_of_norm_lt_one (hA i) (hB i)

theorem norm_coeff_add_lt_one {A B : F[X]} (hA : ∀ i, ‖A.coeff i‖ < 1) (hB : ∀ i, ‖B.coeff i‖ < 1) :
    ∀ i, ‖(A + B).coeff i‖ < 1 := fun i => by
  rw [coeff_add]; exact norm_add_lt_one_of_norm_lt_one₂ (hA i) (hB i)

theorem norm_coeff_C_lt_one {a : F} (ha : ‖a‖ < 1) : ∀ i, ‖(C a).coeff i‖ < 1 := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem hasse_top {A : F[X]} (n : ℕ)
    (htop : ∀ k, n < k → ‖A.coeff k‖ < 1) :
    ∀ i, ‖(hasseDeriv n A - C (A.coeff n)).coeff i‖ < 1 := by
  intro i
  rw [coeff_sub, hasseDeriv_coeff]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [coeff_C_of_ne_zero hi.ne', sub_zero, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one F _)) ?_
    exact htop _ (by omega)

theorem top_exists {A : F[X]} (hA : ∀ i, ‖A.coeff i‖ ≤ 1) (h1 : ∃ i, ‖A.coeff i‖ = 1) :
    ∃ M, ‖A.coeff M‖ = 1 ∧ ∀ k, M < k → ‖A.coeff k‖ < 1 := by
  classical
  obtain ⟨i, hi⟩ := h1
  have hmem : ∀ k, ‖A.coeff k‖ = 1 → k ∈ A.support.filter (fun k => ‖A.coeff k‖ = 1) := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨?_, hk⟩
    rw [mem_support_iff]
    intro h0
    rw [h0, norm_zero] at hk
    exact zero_ne_one hk
  have hs : (A.support.filter (fun k => ‖A.coeff k‖ = 1)).Nonempty := ⟨i, hmem i hi⟩
  refine ⟨_, (Finset.mem_filter.mp (Finset.max'_mem _ hs)).2, ?_⟩
  intro k hk
  refine lt_of_le_of_ne (hA k) ?_
  intro hk1
  exact absurd (Finset.le_max' _ k (hmem k hk1)) (not_le.mpr hk)

end UltrametricPolynomialResidue

theorem residue_exists_norm_coeff_sub_C_mul_lt_one_of_hasseDeriv {F : Type*} [NormedField F] [IsUltrametricDist F] (P Q : Polynomial F)
    (hP : ∀ i, ‖P.coeff i‖ ≤ 1) (hQ : ∀ i, ‖Q.coeff i‖ ≤ 1) (hQ1 : ∃ i, ‖Q.coeff i‖ = 1)
    (hW : ∀ n i, ‖(Q * Polynomial.hasseDeriv n P - P * Polynomial.hasseDeriv n Q).coeff i‖ < 1) :
    ∃ i, ‖Q.coeff i‖ = 1 ∧
      ∀ k, ‖(P - Polynomial.C (P.coeff i / Q.coeff i) * Q).coeff k‖ < 1 := by
  obtain ⟨N, hN1, hNtop⟩ := top_exists hQ hQ1
  refine ⟨N, hN1, ?_⟩
  have hQN : Q.coeff N ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hN1; exact zero_ne_one hN1
  set c := P.coeff N / Q.coeff N with hc_def
  have hc : ‖c‖ ≤ 1 := by rw [hc_def, norm_div, hN1, div_one]; exact hP N
  set R := P - C c * Q with hR_def
  have hR : ∀ k, ‖R.coeff k‖ ≤ 1 := by
    intro k
    rw [hR_def, coeff_sub, coeff_C_mul]
    refine le_trans (ultrametric_norm_sub_le_max₅ _ _) (max_le (hP k) ?_)
    rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (hQ k)
  have hRN : R.coeff N = 0 := by
    rw [hR_def, coeff_sub, coeff_C_mul, hc_def, div_mul_cancel₀ _ hQN, sub_self]
  have hWR : ∀ n, Q * hasseDeriv n R - R * hasseDeriv n Q =
      Q * hasseDeriv n P - P * hasseDeriv n Q := by
    intro n
    have hD : hasseDeriv n R = hasseDeriv n P - C c * hasseDeriv n Q := by
      rw [hR_def, ← smul_eq_C_mul, map_sub, map_smul, smul_eq_C_mul]
    rw [hD, hR_def]
    ring
  intro k
  by_contra hk
  have hk1 : ‖R.coeff k‖ = 1 := le_antisymm (hR k) (not_lt.mp hk)
  obtain ⟨M, hM1, hMtop⟩ := top_exists hR ⟨k, hk1⟩
  have hMN : M ≠ N := by
    rintro rfl; rw [hRN, norm_zero] at hM1; exact zero_ne_one hM1
  rcases lt_or_gt_of_ne hMN with h | h
  ·
    have h1 : ∀ i, ‖(hasseDeriv N R).coeff i‖ < 1 := by
      have := hasse_top N (fun k hk => hMtop k (lt_trans h hk))
      rwa [hRN, map_zero, sub_zero] at this
    have h2 := hasse_top N hNtop
    have hX := norm_coeff_sub_lt_one (norm_coeff_mul_lt_one hQ h1) (norm_coeff_mul_lt_one hR h2)
    have hEq : Q * hasseDeriv N R - R * hasseDeriv N Q =
        (Q * hasseDeriv N R - R * (hasseDeriv N Q - C (Q.coeff N))) - R * C (Q.coeff N) := by
      ring
    have hWM := hW N M
    rw [← hWR N, hEq, coeff_sub, coeff_mul_C, sub_eq_add_neg, add_comm] at hWM
    have : ‖-(R.coeff M * Q.coeff N)‖ = 1 := by rw [norm_neg, norm_mul, hM1, hN1, one_mul]
    rw [norm_add_eq_one_of_eq_one_of_lt_one this (hX M)] at hWM
    exact lt_irrefl _ hWM
  ·
    have h1 := hasse_top M hMtop
    have h2 : ∀ i, ‖(hasseDeriv M Q).coeff i‖ < 1 := by
      have h2' := hasse_top M (fun k hk => hNtop k (lt_trans h hk))
      have h3 := norm_coeff_add_lt_one h2' (norm_coeff_C_lt_one (hNtop M h))
      simpa using h3
    have hX := norm_coeff_sub_lt_one (norm_coeff_mul_lt_one hQ h1) (norm_coeff_mul_lt_one hR h2)
    have hEq : Q * hasseDeriv M R - R * hasseDeriv M Q =
        (Q * (hasseDeriv M R - C (R.coeff M)) - R * hasseDeriv M Q) + Q * C (R.coeff M) := by
      ring
    have hWN := hW M N
    rw [← hWR M, hEq, coeff_add, coeff_mul_C, add_comm] at hWN
    have : ‖Q.coeff N * R.coeff M‖ = 1 := by rw [norm_mul, hM1, hN1, one_mul]
    rw [norm_add_eq_one_of_eq_one_of_lt_one this (hX N)] at hWN
    exact lt_irrefl _ hWN

end
