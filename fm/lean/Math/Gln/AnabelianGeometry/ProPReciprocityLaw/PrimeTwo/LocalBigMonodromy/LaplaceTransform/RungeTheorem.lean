import Mathlib

set_option autoImplicit false

noncomputable section

open Polynomial Filter Topology

namespace MainClauses.AnabelianReciprocity.ProP.Two.Laplace

variable {K : Type} [NormedField K] {ε M : ℝ} {a : K} {Q R : K[X]}

def discGaussNorm₃ (ε : ℝ) (a : K) (Q : K[X]) : ℝ :=
  (taylor a Q).gaussNorm (NormedField.toAbsoluteValue K) ε

theorem discGaussNorm_nonneg₄ (hε : 0 < ε) (a : K) (Q : K[X]) : 0 ≤ discGaussNorm₃ ε a Q :=
  gaussNorm_nonneg _ _ hε.le

theorem le_discGaussNorm₂ (hε : 0 < ε) (a : K) (Q : K[X]) (n : ℕ) :
    ‖(taylor a Q).coeff n‖ * ε ^ n ≤ discGaussNorm₃ ε a Q :=
  le_gaussNorm (NormedField.toAbsoluteValue K) _ hε.le n

@[simp]
theorem discGaussNorm_C₂ (c : K) : discGaussNorm₃ ε a (C c) = ‖c‖ := by
  rw [discGaussNorm₃, taylor_C, gaussNorm_C]
  rfl

@[simp]
theorem discGaussNorm_zero₃ : discGaussNorm₃ ε a 0 = 0 := by simpa using discGaussNorm_C₂ (ε := ε) (a := a) 0

@[simp]
theorem discGaussNorm_one₂ : discGaussNorm₃ ε a 1 = 1 := by simpa using discGaussNorm_C₂ (ε := ε) (a := a) 1

variable [IsUltrametricDist K]

theorem discGaussNorm_mul₃ (hε : 0 < ε) : discGaussNorm₃ ε a (Q * R) = discGaussNorm₃ ε a Q * discGaussNorm₃ ε a R := by
  rw [discGaussNorm₃, taylor_mul]
  exact gaussNorm_mul (v := NormedField.toAbsoluteValue K) IsUltrametricDist.norm_add_le_max hε _ _

theorem discGaussNorm_pow₂ (hε : 0 < ε) (n : ℕ) : discGaussNorm₃ ε a (Q ^ n) = discGaussNorm₃ ε a Q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, discGaussNorm_mul₃ hε, ih, pow_succ]

theorem discGaussNorm_neg₃ (hε : 0 < ε) : discGaussNorm₃ ε a (-Q) = discGaussNorm₃ ε a Q := by
  rw [show -Q = C (-1) * Q by simp, discGaussNorm_mul₃ hε, discGaussNorm_C₂]
  simp

theorem discGaussNorm_add_le (hε : 0 < ε) (hQ : discGaussNorm₃ ε a Q ≤ M) (hR : discGaussNorm₃ ε a R ≤ M) :
    discGaussNorm₃ ε a (Q + R) ≤ M := by
  rw [discGaussNorm₃, map_add]
  exact (isNonarchimedean_gaussNorm (NormedField.toAbsoluteValue K)
    IsUltrametricDist.norm_add_le_max hε.le _ _).trans (max_le hQ hR)

theorem discGaussNorm_X_sub_C_le (hε : 0 < ε) (b : K) : discGaussNorm₃ ε a (X - C b) ≤ max ε ‖a - b‖ := by
  rw [show X - C b = (X - C a) + C (a - b) by simp]
  refine discGaussNorm_add_le hε (le_max_of_le_left ?_) (le_max_of_le_right (discGaussNorm_C₂ _).le)
  rw [discGaussNorm₃, show taylor a (X - C a) = monomial 1 1 by simp [monomial_one_one_eq_X],
    gaussNorm_monomial]
  simp

theorem discGaussNorm_le_one (hε : 0 < ε) (h : discGaussNorm₃ ε a (1 - Q) ≤ 1) : discGaussNorm₃ ε a Q ≤ 1 := by
  rw [show Q = 1 + -(1 - Q) by ring]
  exact discGaussNorm_add_le hε discGaussNorm_one₂.le (by rwa [discGaussNorm_neg₃ hε])

theorem discGaussNorm_one_sub_mul_le (hε : 0 < ε) (hM : M ≤ 1) (hQ : discGaussNorm₃ ε a (1 - Q) ≤ M)
    (hR : discGaussNorm₃ ε a (1 - R) ≤ M) : discGaussNorm₃ ε a (1 - Q * R) ≤ M := by
  rw [show 1 - Q * R = (1 - Q) + Q * (1 - R) by ring]
  refine discGaussNorm_add_le hε hQ ?_
  rw [discGaussNorm_mul₃ hε]
  exact (mul_le_of_le_one_left (discGaussNorm_nonneg₄ hε _ _) (discGaussNorm_le_one hε (hQ.trans hM))).trans hR

theorem discGaussNorm_one_sub_pow_le (hε : 0 < ε) (hQ : discGaussNorm₃ ε a (1 - Q) ≤ 1) (n : ℕ) :
    discGaussNorm₃ ε a (1 - Q ^ n) ≤ discGaussNorm₃ ε a (1 - Q) := by
  induction n with
  | zero => simpa using discGaussNorm_nonneg₄ hε a _
  | succ n ih => rw [pow_succ]; exact discGaussNorm_one_sub_mul_le hε hQ ih le_rfl

theorem exists_peak (hε : 0 < ε) (a : K) (S : Finset K) :
    ∃ Q : K[X], (∀ b, ‖b - a‖ ≤ ε → discGaussNorm₃ ε b (1 - Q) < 1) ∧
      ∀ b ∈ S, ε < ‖b - a‖ → discGaussNorm₃ ε b Q < 1 := by
  classical
  refine Finset.induction_on_max_value (fun b => ‖b - a‖) S ⟨1, by simp, by simp⟩ ?_
  rintro c S - hmax ⟨Q, hQ, hS⟩
  rcases le_or_gt ‖c - a‖ ε with hc | hc
  · exact ⟨Q, hQ, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun h => absurd hc h.not_ge, hS⟩⟩
  have hpos : 0 < ‖c - a‖ := hε.trans hc
  set L : K[X] := -(C (c - a)⁻¹ * (X - C c)) with hL
  have hone (b : K) : discGaussNorm₃ ε b (1 - L) ≤ max ε ‖b - a‖ / ‖c - a‖ := by
    have h : C (c - a)⁻¹ * (C c - C a) = 1 := by
      rw [← C_sub, ← C_mul, inv_mul_cancel₀ (norm_pos_iff.1 hpos), C_1]
    rw [show 1 - L = C (c - a)⁻¹ * (X - C a) by rw [hL]; linear_combination -h,
      discGaussNorm_mul₃ hε, discGaussNorm_C₂, norm_inv, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (discGaussNorm_X_sub_C_le hε a) hpos.le
  have hsmall : discGaussNorm₃ ε c L < 1 := by
    rw [hL, discGaussNorm_neg₃ hε, discGaussNorm_mul₃ hε, discGaussNorm_C₂, norm_inv, inv_mul_lt_one₀ hpos]
    exact (discGaussNorm_X_sub_C_le hε c).trans_lt (max_lt hc (by simpa using hpos))
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (discGaussNorm_nonneg₄ hε c L)
    hsmall).const_mul (discGaussNorm₃ ε c Q)).eventually_lt_const (u := 1) (by simp)).exists
  refine ⟨Q * L ^ n, fun b hb => ?_, fun b hb hba => ?_⟩
  · have h := (hone b).trans_lt ((div_lt_one hpos).2 (max_lt hc (hb.trans_lt hc)))
    exact (discGaussNorm_one_sub_mul_le hε (max_lt (hQ b hb) h).le (le_max_left _ _)
      (le_max_of_le_right (discGaussNorm_one_sub_pow_le hε h.le n))).trans_lt (max_lt (hQ b hb) h)
  rw [discGaussNorm_mul₃ hε, discGaussNorm_pow₂ hε]
  rcases Finset.mem_insert.1 hb with rfl | hb
  · exact hn
  · have h := discGaussNorm_le_one hε ((hone b).trans ((div_le_one hpos).2 (max_le hc.le (hmax b hb))))
    exact (mul_le_of_le_one_right (discGaussNorm_nonneg₄ hε _ _)
      (pow_le_one₀ (discGaussNorm_nonneg₄ hε _ _) h)).trans_lt (hS b hb hba)

theorem exists_tendsto_indicator (hε : 0 < ε) (a : K) (S : Finset K) :
    ∃ E : ℕ → K[X], ∀ b ∈ S,
      Tendsto (fun n => discGaussNorm₃ ε b (E n - if ‖b - a‖ ≤ ε then 1 else 0)) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, hS⟩ := exists_peak hε a S
  refine ⟨fun n => 1 - (1 - Q ^ n) ^ n, fun b hb => ?_⟩
  have h0 := discGaussNorm_nonneg₄ hε b
  split_ifs with h
  · refine squeeze_zero (fun _ => h0 _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (h0 _) (hQ b h))
    rw [sub_sub_cancel_left, discGaussNorm_neg₃ hε, discGaussNorm_pow₂ hε]
    exact pow_le_pow_left₀ (h0 _) (discGaussNorm_one_sub_pow_le hε (hQ b h).le n) n
  · have h1 := hS b hb (not_le.1 h)
    refine squeeze_zero (fun _ => h0 _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (h0 _) h1)
    have h2 := discGaussNorm_one_sub_pow_le (a := b) (Q := 1 - Q ^ n) hε
    rw [sub_sub_cancel, discGaussNorm_pow₂ hε] at h2
    rw [sub_zero]
    exact h2 (pow_le_one₀ (h0 _) h1.le) n

theorem norm_sub_le_trans {x y z : K} (h : ‖x - y‖ ≤ ε) (h' : ‖y - z‖ ≤ ε) : ‖x - z‖ ≤ ε := by
  rw [← sub_add_sub_cancel x y z]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')

omit [IsUltrametricDist K] in
theorem exists_centres {ι : Type*} (hε : 0 < ε) (a : ι → K) (S : Finset ι) :
    ∃ T ⊆ S, (∀ i ∈ S, ∃ t ∈ T, ‖a i - a t‖ ≤ ε) ∧
      ∀ t ∈ T, ∀ u ∈ T, ‖a t - a u‖ ≤ ε → t = u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert j S _ ih =>
    obtain ⟨T, hT, hcov, hsep⟩ := ih
    by_cases h : ∃ t ∈ T, ‖a j - a t‖ ≤ ε
    · exact ⟨T, hT.trans (Finset.subset_insert _ _),
        (Finset.forall_mem_insert _ _ _).2 ⟨h, hcov⟩, hsep⟩
    refine ⟨insert j T, Finset.insert_subset_insert _ hT, ?_, ?_⟩ <;>
      simp only [Finset.forall_mem_insert, Finset.exists_mem_insert]
    · exact ⟨.inl (by simpa using hε.le), fun i hi => .inr (hcov i hi)⟩
    · exact ⟨⟨by simp, fun u hu hj => (h ⟨u, hu, hj⟩).elim⟩,
        fun t ht => ⟨fun hj => (h ⟨t, ht, by rwa [norm_sub_rev]⟩).elim, hsep t ht⟩⟩

theorem runge_approximation_discs {ι : Type*} (hε : 0 < ε) (a : ι → K) (S : Finset ι) (R : ι → K[X])
    (hR : ∀ i ∈ S, ∀ j ∈ S, ‖a i - a j‖ ≤ ε → R i = R j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : K[X], ∀ i ∈ S, discGaussNorm₃ ε (a i) (Q - R i) ≤ δ := by
  classical
  obtain ⟨T, hT, hcov, hsep⟩ := exists_centres hε a S
  choose E hE using fun t => exists_tendsto_indicator hε (a t) (S.image a)
  have h : ∀ᶠ n in atTop, ∀ i ∈ S, ∀ t ∈ T,
      discGaussNorm₃ ε (a i) ((E t n - if ‖a i - a t‖ ≤ ε then 1 else 0) * R t) ≤ δ := by
    simp only [eventually_all_finset, discGaussNorm_mul₃ hε]
    exact fun i hi t _ => ((hE t _ (Finset.mem_image_of_mem a hi)).mul_const _).eventually_le_const
      (by simpa using hδ)
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨∑ t ∈ T, E t n * R t, fun i hi => ?_⟩
  have hsum : ∑ t ∈ T, (if ‖a i - a t‖ ≤ ε then 1 else 0) * R t = R i := by
    obtain ⟨t, ht, hit⟩ := hcov i hi
    rw [Finset.sum_eq_single_of_mem t ht, if_pos hit, one_mul, hR i hi t (hT ht) hit]
    intro u hu hut
    rw [if_neg, zero_mul]
    exact fun hiu => hut (hsep u hu t ht (norm_sub_le_trans (by rwa [norm_sub_rev]) hit))
  rw [← hsum, ← Finset.sum_sub_distrib]
  exact Finset.sum_induction _ (discGaussNorm₃ ε (a i) · ≤ δ) (fun _ _ => discGaussNorm_add_le hε)
    (by simpa using hδ.le) fun t ht => by rw [← sub_mul]; exact hn i hi t ht

end MainClauses.AnabelianReciprocity.ProP.Two.Laplace
