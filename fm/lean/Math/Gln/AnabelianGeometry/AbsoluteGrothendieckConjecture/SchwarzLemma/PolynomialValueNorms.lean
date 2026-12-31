import Mathlib

open Polynomial

namespace AbsoluteGrothendieck

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem norm_sub_le_max_norm₅ (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max a (-b)

theorem exists_norm_btwn_of_isAlgClosed [IsAlgClosed K] {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ x : K, a < ‖x‖ ∧ ‖x‖ < b := by
  rcases ha.eq_or_lt with rfl | ha
  · exact NormedField.exists_norm_lt K hab
  · have hba : 1 < b / a := (one_lt_div ha).2 hab
    obtain ⟨x1, hx1⟩ := NormedField.exists_one_lt_norm K
    obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt ‖x1‖ hba
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · simp at hq; linarith
      · exact h
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq x1 hq0
    have hwq : ‖w‖ ^ q = ‖x1‖ := by rw [← norm_pow, hw]
    have hw1 : 1 < ‖w‖ := by
      by_contra h
      push Not at h
      have : ‖w‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) h
      linarith
    have hw2 : ‖w‖ < b / a := by
      by_contra h
      push Not at h
      have : (b / a) ^ q ≤ ‖w‖ ^ q := pow_le_pow_left₀ (by positivity) h q
      linarith
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow ha hw1
    refine ⟨w ^ (n + 1), ?_, ?_⟩
    · rw [norm_zpow]; exact hn2
    · have hw0 : ‖w‖ ≠ 0 := by positivity
      rw [norm_zpow, zpow_add_one₀ hw0]
      calc ‖w‖ ^ n * ‖w‖ ≤ a * ‖w‖ := by gcongr
        _ < a * (b / a) := by gcongr
        _ = b := by field_simp

theorem coeff_X_sub_mul {s M : ℝ} (hs : 0 ≤ s) (ρ : K) (p : K[X])
    (hp : ∀ m, ‖p.coeff m‖ * s ^ m ≤ M) (m : ℕ) :
    ‖((X - C ρ) * p).coeff m‖ * s ^ m ≤ max s ‖ρ‖ * M := by
  have hmax : 0 ≤ max s ‖ρ‖ := hs.trans (le_max_left _ _)
  rw [sub_mul, coeff_sub, coeff_C_mul]
  have h2 : ‖ρ * p.coeff m‖ * s ^ m ≤ max s ‖ρ‖ * M := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (le_max_right _ _) (hp m) (by positivity) hmax
  cases m with
  | zero => simpa using h2
  | succ m =>
    rw [coeff_X_mul]
    have h1 : ‖p.coeff m‖ * s ^ (m + 1) ≤ max s ‖ρ‖ * M := by
      calc ‖p.coeff m‖ * s ^ (m + 1) = s * (‖p.coeff m‖ * s ^ m) := by ring
        _ ≤ max s ‖ρ‖ * M := mul_le_mul (le_max_left _ _) (hp m) (by positivity) hmax
    calc ‖p.coeff m - ρ * p.coeff (m + 1)‖ * s ^ (m + 1)
        ≤ max ‖p.coeff m‖ ‖ρ * p.coeff (m + 1)‖ * s ^ (m + 1) := by
          gcongr; exact norm_sub_le_max_norm₅ _ _
      _ = max (‖p.coeff m‖ * s ^ (m + 1)) (‖ρ * p.coeff (m + 1)‖ * s ^ (m + 1)) :=
          max_mul_of_nonneg _ _ (by positivity)
      _ ≤ max s ‖ρ‖ * M := max_le h1 h2

theorem norm_coeff_C_mul_prod_X_sub_C_mul_pow_le {s : ℝ} (hs : 0 ≤ s) (c : K) (S : Multiset K) (m : ℕ) :
    ‖(C c * (S.map fun ρ => X - C ρ).prod).coeff m‖ * s ^ m ≤
      ‖c‖ * (S.map fun ρ => max s ‖ρ‖).prod := by
  induction S using Multiset.induction_on generalizing m with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  | cons ρ S ih =>
    have := coeff_X_sub_mul hs ρ _ ih m
    simp only [Multiset.map_cons, Multiset.prod_cons]
    calc ‖(C c * ((X - C ρ) * (S.map fun ρ => X - C ρ).prod)).coeff m‖ * s ^ m
        = ‖((X - C ρ) * (C c * (S.map fun ρ => X - C ρ).prod)).coeff m‖ * s ^ m := by
          rw [mul_left_comm]
      _ ≤ max s ‖ρ‖ * (‖c‖ * (S.map fun ρ => max s ‖ρ‖).prod) := this
      _ = ‖c‖ * (max s ‖ρ‖ * (S.map fun ρ => max s ‖ρ‖).prod) := by ring

theorem multiset_prod_le_pow_card_of_mem_Icc {s : ℝ} (T : Multiset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ s) :
    T.prod ≤ s ^ Multiset.card T := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons t T ih =>
    have ht := hT t (Multiset.mem_cons_self _ _)
    have ih' := ih (fun u hu => hT u (Multiset.mem_cons_of_mem hu))
    have h0 : 0 ≤ T.prod := Multiset.prod_nonneg (fun u hu => (hT u (Multiset.mem_cons_of_mem hu)).1)
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul ht.2 ih' h0 (ht.1.trans ht.2)

theorem eq_of_multiset_prod_eq_pow_card {s : ℝ} (hs : 0 < s) (T : Multiset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ s)
    (h : T.prod = s ^ Multiset.card T) : ∀ t ∈ T, t = s := by
  classical
  intro t ht
  by_contra hne
  have hlt : t < s := lt_of_le_of_ne (hT t ht).2 hne
  have hrest := multiset_prod_le_pow_card_of_mem_Icc (T.erase t) (fun u hu => hT u (Multiset.mem_of_mem_erase hu))
  have hcard : Multiset.card T = Multiset.card (T.erase t) + 1 := by
    rw [Multiset.card_erase_of_mem ht]
    exact (Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.2 ⟨t, ht⟩)).symm
  have hT' : T.prod = t * (T.erase t).prod := (Multiset.prod_erase ht).symm
  have hpos : 0 < s ^ Multiset.card (T.erase t) := pow_pos hs _
  have : T.prod < s ^ Multiset.card T := by
    rw [hT', hcard, pow_succ']
    calc t * (T.erase t).prod ≤ t * s ^ Multiset.card (T.erase t) :=
          mul_le_mul_of_nonneg_left hrest (hT t ht).1
      _ < s * s ^ Multiset.card (T.erase t) := mul_lt_mul_of_pos_right hlt hpos
  linarith

theorem norm_multiset_map_prod {ι : Type*} (S : Multiset ι) (g : ι → K) :
    ‖(S.map g).prod‖ = (S.map fun i => ‖g i‖).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons i S ih => simp [norm_mul, ih]

theorem norm_sub_of_lt {y ρ : K} (h : ‖y‖ < ‖ρ‖) : ‖y - ρ‖ = ‖ρ‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne),
    norm_neg]
  exact max_eq_right h.le

theorem exists_norm_eq_and_norm_coeff_mul_pow_le_norm_eval [IsAlgClosed K] (p : K[X]) (y0 : K) :
    ∃ y : K, ‖y‖ = ‖y0‖ ∧ ∀ m, ‖p.coeff m‖ * ‖y0‖ ^ m ≤ ‖p.eval y‖ := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ‖y0‖ = s := ⟨_, rfl⟩
  rw [hs]
  rcases (norm_nonneg y0).eq_or_lt with hs0 | hs0
  · rw [hs] at hs0
    refine ⟨0, by simp [← hs0], fun m => ?_⟩
    rw [← hs0]
    cases m with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ m => simp
  rw [hs] at hs0
  by_cases hp : p = 0
  · exact ⟨y0, hs, fun m => by simp [hp]⟩
  have hfac : C p.leadingCoeff * (p.roots.map fun ρ => X - C ρ).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  let S := p.roots.filter (fun ρ => ‖ρ‖ ≤ s)
  have hmonS : (S.map fun ρ => X - C ρ).prod.Monic :=
    monic_multiset_prod_of_monic _ _ (fun ρ _ => monic_X_sub_C ρ)
  have hmon : (X * (S.map fun ρ => X - C ρ).prod).Monic := monic_X.mul hmonS
  have hdeg : (X * (S.map fun ρ => X - C ρ).prod).natDegree = Multiset.card S + 1 := by
    rw [natDegree_mul X_ne_zero hmonS.ne_zero, natDegree_X,
      natDegree_multiset_prod_X_sub_C_eq_card]
    ring
  have h1 : 0 < (X * (S.map fun ρ => X - C ρ).prod).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast Nat.succ_pos _
  have hRdeg : (X * (S.map fun ρ => X - C ρ).prod - C (y0 ^ (Multiset.card S + 1))).degree ≠ 0 := by
    rw [degree_sub_C h1]; exact h1.ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hRdeg
  have hyeq : y * (S.map fun ρ => y - ρ).prod = y0 ^ (Multiset.card S + 1) := by
    have h := hy
    rw [IsRoot, eval_sub, eval_mul, eval_X, eval_C, eval_multiset_prod, Multiset.map_map,
      sub_eq_zero] at h
    simpa [Function.comp_def] using h
  have hnorm : ‖y‖ * (S.map fun ρ => ‖y - ρ‖).prod = s ^ (Multiset.card S + 1) := by
    have h := congrArg norm hyeq
    rw [norm_mul, norm_pow, hs, norm_multiset_map_prod] at h
    exact h
  have hyle : ‖y‖ ≤ s := by
    by_contra hlt
    push Not at hlt
    have heq : ∀ ρ ∈ S, ‖y - ρ‖ = ‖y‖ := by
      intro ρ hρ
      have hρs : ‖ρ‖ ≤ s := (Multiset.mem_filter.1 hρ).2
      rw [← norm_neg, neg_sub]
      exact norm_sub_of_lt (by linarith)
    rw [Multiset.map_congr rfl heq, Multiset.map_const', Multiset.prod_replicate, ← pow_succ'] at hnorm
    have : s ^ (Multiset.card S + 1) < ‖y‖ ^ (Multiset.card S + 1) :=
      pow_lt_pow_left₀ hlt hs0.le (by omega)
    linarith
  have hT : ∀ t ∈ (‖y‖ ::ₘ S.map fun ρ => ‖y - ρ‖), 0 ≤ t ∧ t ≤ s := by
    intro t ht
    rcases Multiset.mem_cons.1 ht with rfl | ht
    · exact ⟨norm_nonneg _, hyle⟩
    · obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 ht
      refine ⟨norm_nonneg _, (norm_sub_le_max_norm₅ _ _).trans (max_le hyle ?_)⟩
      exact (Multiset.mem_filter.1 hρ).2
  have hall := eq_of_multiset_prod_eq_pow_card hs0 _ hT (by
    rw [Multiset.prod_cons, Multiset.card_cons, Multiset.card_map]; exact hnorm)
  have hys : ‖y‖ = s := hall _ (Multiset.mem_cons_self _ _)
  have hroot : ∀ ρ ∈ p.roots, ‖y - ρ‖ = max s ‖ρ‖ := by
    intro ρ hρ
    by_cases hρs : ‖ρ‖ ≤ s
    · rw [max_eq_left hρs]
      exact hall _ (Multiset.mem_cons_of_mem (Multiset.mem_map.2 ⟨ρ, Multiset.mem_filter.2 ⟨hρ, hρs⟩, rfl⟩))
    · push Not at hρs
      rw [max_eq_right hρs.le]
      exact norm_sub_of_lt (by rw [hys]; exact hρs)
  refine ⟨y, hys, fun m => ?_⟩
  have hev : ‖p.eval y‖ = ‖p.leadingCoeff‖ * (p.roots.map fun ρ => max s ‖ρ‖).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, norm_mul, norm_multiset_map_prod]
    congr 1
    apply congrArg
    apply Multiset.map_congr rfl
    intro ρ hρ
    simpa using hroot ρ hρ
  rw [hev]
  have := norm_coeff_C_mul_prod_X_sub_C_mul_pow_le hs0.le p.leadingCoeff p.roots m
  rwa [hfac] at this

end AbsoluteGrothendieck
